package com.harmonix.session;

import java.io.BufferedInputStream;
import java.io.BufferedOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.EOFException;
import java.io.IOException;
import java.net.Socket;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.security.SecureRandom;
import java.time.Instant;
import java.util.Objects;
import java.util.Set;
import java.util.UUID;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.concurrent.BlockingQueue;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.locks.ReentrantLock;

public class SessionChatCore {

    // --- 1. Protocol Framing (4-byte big-endian length + UTF-8 payload) ---

    enum FrameType {
        LOGIN,
        HELLO,
        MSG,
        ACK,
        ERROR,
        PING,
        PONG
    }

    record Frame(
        FrameType type,
        int sessionId,
        String sender,
        String target,
        long seq,
        long epochMillis,
        String payload
    ) {
        static String escape(String s) {
            return s == null ? "" : s.replace("\\", "\\\\").replace("|", "\\|").replace("\n", "\\n");
        }

        String encode() {
            return type.name() + "|"
                + sessionId + "|"
                + escape(sender) + "|"
                + escape(target) + "|"
                + seq + "|"
                + epochMillis + "|"
                + escape(payload);
        }

        static Frame decode(String wire) throws ProtocolException {
            if (wire == null || wire.isBlank()) {
                throw new ProtocolException("Empty frame");
            }
            String[] parts = wire.split("(?<!\\\\)\\|", -1);
            if (parts.length != 7) {
                throw new ProtocolException("Malformed frame field count: " + parts.length);
            }
            try {
                FrameType type = FrameType.valueOf(parts[0]);
                int sessionId = Integer.parseInt(parts[1]);
                String sender = unescape(parts[2]);
                String target = unescape(parts[3]);
                long seq = Long.parseLong(parts[4]);
                long ts = Long.parseLong(parts[5]);
                String payload = unescape(parts[6]);
                return new Frame(type, sessionId, sender, target, seq, ts, payload);
            } catch (IllegalArgumentException e) {
                throw new ProtocolException("Invalid frame header/values", e);
            }
        }

        private static String unescape(String s) {
            StringBuilder out = new StringBuilder(s.length());
            for (int i = 0; i < s.length(); i++) {
                char c = s.charAt(i);
                if (c == '\\' && i + 1 < s.length()) {
                    char next = s.charAt(++i);
                    switch (next) {
                        case '|' -> out.append('|');
                        case 'n' -> out.append('\n');
                        case '\\' -> out.append('\\');
                        default -> out.append(next);
                    }
                } else {
                    out.append(c);
                }
            }
            return out.toString();
        }
    }

    static final class ProtocolException extends Exception {
        ProtocolException(String message) { super(message); }
        ProtocolException(String message, Throwable cause) { super(message, cause); }
    }

    static final class FrameCodec {
        private static final int MAX_FRAME_BYTES = 64 * 1024;

        static Frame readFrame(DataInputStream in) throws IOException, ProtocolException {
            int length = in.readInt(); // throws EOFException on clean disconnect
            if (length <= 0 || length > MAX_FRAME_BYTES) {
                throw new ProtocolException("Invalid frame length: " + length);
            }
            byte[] buf = in.readNBytes(length);
            if (buf.length != length) {
                throw new ProtocolException("Truncated frame: expected " + length + ", got " + buf.length);
            }
            return Frame.decode(new String(buf, StandardCharsets.UTF_8));
        }

        static void writeFrame(DataOutputStream out, Frame frame) throws IOException {
            byte[] bytes = frame.encode().getBytes(StandardCharsets.UTF_8);
            if (bytes.length > MAX_FRAME_BYTES) {
                throw new IOException("Frame exceeds max size: " + bytes.length);
            }
            out.writeInt(bytes.length);
            out.write(bytes);
            out.flush();
        }
    }

    // --- 2. Session Validation & Generators ---

    static final class SessionValidationException extends Exception {
        SessionValidationException(String message) { super(message); }
    }

    record Session(int id, String username, String password, boolean isPublic) {
        Session {
            Objects.requireNonNull(username, "username");
            Objects.requireNonNull(password, "password");
        }
    }

    static final class SessionRegistry {
        private static final SecureRandom RANDOM = new SecureRandom();
        private final Set<String> activeUsernames = ConcurrentHashMap.newKeySet();
        private final Set<Integer> activeSessionIds = ConcurrentHashMap.newKeySet();
        private final ConcurrentHashMap<Integer, Session> sessionsById = new ConcurrentHashMap<>();

        Session createOrHydrate(
            int id,
            String username,
            String password,
            boolean allowPublicFallback
        ) throws SessionValidationException {
            boolean isIdPlaceholder = (id < 100_000 || id > 999_999);
            boolean isUsernamePlaceholder = username == null
                || username.isBlank()
                || "nousername".equalsIgnoreCase(username)
                || username.startsWith("nousername");
            boolean isPasswordPlaceholder = password == null
                || password.isBlank()
                || "test_run1".equals(password);

            if (isIdPlaceholder && isUsernamePlaceholder && isPasswordPlaceholder && !allowPublicFallback) {
                throw new SessionValidationException("Not all data is properly filled in !");
            }

            int resolvedId = isIdPlaceholder ? generateUniqueSessionId() : id;
            if (!isIdPlaceholder && !activeSessionIds.add(resolvedId)) {
                throw new SessionValidationException("Session ID " + resolvedId + " is already in use.");
            }

            String resolvedUsername;
            if (isUsernamePlaceholder) {
                resolvedUsername = generateUniqueUsername();
            } else {
                if (!activeUsernames.add(username)) {
                    activeSessionIds.remove(resolvedId);
                    throw new SessionValidationException(
                        "Pick a username, or generate one ! Usernames already in Session: " + String.join(", ", activeUsernames)
                    );
                }
                resolvedUsername = username;
            }

            boolean isPublic = false;
            String resolvedPassword = password;
            if (isPasswordPlaceholder) {
                if (!allowPublicFallback) {
                    activeUsernames.remove(resolvedUsername);
                    activeSessionIds.remove(resolvedId);
                    throw new SessionValidationException(
                        "Input Private Session ID or Start Session with NO ID (Anyone can join) !"
                    );
                }
                resolvedPassword = "";
                isPublic = true;
            }

            Session session = new Session(resolvedId, resolvedUsername, resolvedPassword, isPublic);
            sessionsById.put(resolvedId, session);
            return session;
        }

        void release(Session session) {
            if (session == null) return;
            sessionsById.remove(session.id(), session);
            activeSessionIds.remove(session.id());
            activeUsernames.remove(session.username());
        }

        private int generateUniqueSessionId() throws SessionValidationException {
            for (int i = 0; i < 10_000; i++) {
                int candidate = 100_000 + RANDOM.nextInt(900_000);
                if (activeSessionIds.add(candidate)) {
                    return candidate;
                }
            }
            throw new SessionValidationException("Unable to allocate a unique 6-digit session ID.");
        }

        private String generateUniqueUsername() throws SessionValidationException {
            for (int i = 0; i < 1_000; i++) {
                String candidate = "user_" + UUID.randomUUID().toString().replace("-", "").substring(0, 8);
                if (activeUsernames.add(candidate)) {
                    return candidate;
                }
            }
            throw new SessionValidationException("Unable to generate a unique username.");
        }
    }

    // --- 3. Thread-Safe Connection Abstraction ---

    static final class ClientEndpoint implements AutoCloseable {
        private final Socket socket;
        private final DataInputStream in;
        private final DataOutputStream out;
        private final ReentrantLock writeLock = new ReentrantLock();
        private final ReentrantLock auditLock = new ReentrantLock();
        private final AtomicLong lastActiveMillis = new AtomicLong(System.currentTimeMillis());
        private final AtomicLong outboundSeq = new AtomicLong(0);
        private final AtomicBoolean closed = new AtomicBoolean(false);

        private volatile Session session;
        private Path auditFile;

        ClientEndpoint(Socket socket) throws IOException {
            this.socket = Objects.requireNonNull(socket, "socket");
            this.in = new DataInputStream(new BufferedInputStream(socket.getInputStream()));
            this.out = new DataOutputStream(new BufferedOutputStream(socket.getOutputStream()));
        }

        DataInputStream input() { return in; }

        void bindSession(Session session) {
            this.session = session;
            this.auditFile = Path.of("logs", "session_" + session.id() + "_" + session.username() + ".log");
        }

        Session session() { return session; }
        long lastActiveMillis() { return lastActiveMillis.get(); }
        void touch() { lastActiveMillis.set(System.currentTimeMillis()); }
        long nextSeq() { return outboundSeq.incrementAndGet(); }

        boolean sendFrame(FrameType type, int sessionId, String sender, String target, String payload) {
            if (closed.get()) return false;
            Frame frame = new Frame(type, sessionId, sender, target, nextSeq(), Instant.now().toEpochMilli(), payload);
            writeLock.lock();
            try {
                if (closed.get()) return false;
                FrameCodec.writeFrame(out, frame);
                return true;
            } catch (IOException e) {
                close();
                return false;
            } finally {
                writeLock.unlock();
            }
        }

        void appendAudit(String line) {
            if (auditFile == null) return;
            auditLock.lock();
            try {
                Files.createDirectories(auditFile.getParent());
                Files.writeString(
                    auditFile,
                    Instant.now() + " " + line + System.lineSeparator(),
                    StandardCharsets.UTF_8,
                    StandardOpenOption.CREATE,
                    StandardOpenOption.WRITE,
                    StandardOpenOption.APPEND
                );
            } catch (IOException ignored) {
                // Keep chat routing alive if local disk audit fails
            } finally {
                auditLock.unlock();
            }
        }

        @Override
        public void close() {
            if (!closed.compareAndSet(false, true)) return;
            writeLock.lock();
            try {
                out.close();
            } catch (IOException ignored) {}
            finally {
                writeLock.unlock();
            }
            try { in.close(); } catch (IOException ignored) {}
            try { socket.close(); } catch (IOException ignored) {}
        }
    }

    // --- 4. Core Router ---

    static final class ChatRouter {
        private static final long IDLE_WARN_MS = TimeUnit.HOURS.toMillis(1) + TimeUnit.MINUTES.toMillis(1);
        private final ConcurrentHashMap<String, ClientEndpoint> endpointsByUser = new ConcurrentHashMap<>();
        private final SessionRegistry registry;

        ChatRouter(SessionRegistry registry) {
            this.registry = registry;
        }

        void register(String username, ClientEndpoint endpoint) {
            ClientEndpoint previous = endpointsByUser.put(username, endpoint);
            if (previous != null && previous != endpoint) {
                unregister(previous);
                previous.close();
            }
        }

        void unregister(ClientEndpoint endpoint) {
            if (endpoint == null) return;
            Session s = endpoint.session();
            if (s != null) {
                endpointsByUser.remove(s.username(), endpoint);
                registry.release(s);
            }
        }

        void handleFrame(ClientEndpoint senderEndpoint, Frame frame) {
            senderEndpoint.touch();
            Session senderSession = senderEndpoint.session();

            switch (frame.type()) {
                case LOGIN -> {
                    try {
                        Session created = registry.createOrHydrate(
                            frame.sessionId(),
                            frame.sender(),
                            frame.payload(),
                            true
                        );
                        senderEndpoint.bindSession(created);
                        register(created.username(), senderEndpoint);
                        senderEndpoint.appendAudit("LOGIN ok id=" + created.id() + " user=" + created.username());
                        senderEndpoint.sendFrame(FrameType.ACK, created.id(), "SERVER", created.username(), "LOGGED_IN");
                    } catch (SessionValidationException e) {
                        senderEndpoint.sendFrame(FrameType.ERROR, frame.sessionId(), "SERVER", frame.sender(), e.getMessage());
                    }
                }
                case HELLO -> {
                    if (senderSession == null) {
                        senderEndpoint.sendFrame(FrameType.ERROR, 0, "SERVER", frame.sender(), "LOGIN_REQUIRED");
                        return;
                    }
                    senderEndpoint.appendAudit("HELLO user=" + senderSession.username());
                    senderEndpoint.sendFrame(FrameType.ACK, senderSession.id(), "SERVER", senderSession.username(), "READY");
                }
                case PING -> senderEndpoint.sendFrame(
                    FrameType.PONG,
                    senderSession != null ? senderSession.id() : 0,
                    "SERVER",
                    frame.sender(),
                    "PONG"
                );
                case MSG -> {
                    if (senderSession == null) {
                        senderEndpoint.sendFrame(FrameType.ERROR, 0, "SERVER", frame.sender(), "LOGIN_REQUIRED");
                        return;
                    }
                    ClientEndpoint target = endpointsByUser.get(frame.target());
                    if (target == null) {
                        senderEndpoint.sendFrame(FrameType.ERROR, senderSession.id(), "SERVER", senderSession.username(), "TARGET_OFFLINE");
                        return;
                    }
                    if (System.currentTimeMillis() - target.lastActiveMillis() > IDLE_WARN_MS) {
                        senderEndpoint.sendFrame(FrameType.ACK, senderSession.id(), "SERVER", senderSession.username(), "TARGET_IDLE_WARNING");
                    }
                    boolean delivered = target.sendFrame(
                        FrameType.MSG,
                        senderSession.id(),
                        senderSession.username(),
                        frame.target(),
                        frame.payload()
                    );
                    if (!delivered) {
                        unregister(target);
                        senderEndpoint.sendFrame(FrameType.ERROR, senderSession.id(), "SERVER", senderSession.username(), "TARGET_UNREACHABLE");
                    } else {
                        senderEndpoint.appendAudit("MSG to=" + frame.target() + " seq=" + frame.seq());
                        target.appendAudit("MSG from=" + senderSession.username() + " seq=" + frame.seq());
                        senderEndpoint.sendFrame(FrameType.ACK, senderSession.id(), "SERVER", senderSession.username(), "DELIVERED:" + frame.seq());
                    }
                }
                default -> senderEndpoint.sendFrame(FrameType.ERROR, 0, "SERVER", frame.sender(), "UNSUPPORTED_FRAME");
            }
        }
    }

    // --- 5. Worker Pool & Replenisher ---

    static final class WorkerPool implements AutoCloseable {
        private final BlockingQueue<Socket> pendingSockets = new ArrayBlockingQueue<>(1024);
        private final ScheduledExecutorService replenisher = Executors.newSingleThreadScheduledExecutor(r -> {
            Thread t = new Thread(r, "worker-pool-replenisher");
            t.setDaemon(true);
            return t;
        });
        private final ChatRouter router;
        private final int targetWorkers;
        private final AtomicBoolean running = new AtomicBoolean(true);

        WorkerPool(ChatRouter router, int initialWorkers) {
            this.router = router;
            this.targetWorkers = Math.max(1, initialWorkers);
            spawnWorkers(this.targetWorkers);
            replenisher.scheduleAtFixedRate(this::ensureCapacity, 1, 1, TimeUnit.SECONDS);
        }

        private void spawnWorkers(int count) {
            for (int i = 0; i < count; i++) {
                Thread worker = new Thread(this::workerLoop, "chat-worker-" + i);
                worker.setDaemon(true);
                worker.start();
            }
        }

        private void ensureCapacity() {
            if (!running.get()) return;
            if (pendingSockets.remainingCapacity() < targetWorkers / 2) {
                spawnWorkers(16);
            }
        }

        boolean submit(Socket socket) {
            if (!running.get()) return false;
            return pendingSockets.offer(socket);
        }

        private void workerLoop() {
            while (running.get()) {
                Socket socket;
                try {
                    socket = pendingSockets.take();
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    break;
                }

                ClientEndpoint endpoint = null;
                try {
                    endpoint = new ClientEndpoint(socket);
                    DataInputStream in = endpoint.input();
                    while (running.get() && !socket.isClosed()) {
                        Frame frame = FrameCodec.readFrame(in);
                        router.handleFrame(endpoint, frame);
                    }
                } catch (EOFException ignored) {
                    // Clean client disconnect
                } catch (IOException | ProtocolException e) {
                    // Log error in production
                } finally {
                    router.unregister(endpoint);
                    if (endpoint != null) {
                        endpoint.close();
                    }
                }
            }
        }

        @Override
        public void close() {
            running.set(false);
            replenisher.shutdownNow();
            pendingSockets.clear();
        }
    }

    public static void main(String[] args) {
        SessionRegistry registry = new SessionRegistry();
        ChatRouter router = new ChatRouter(registry);
        try (WorkerPool pool = new WorkerPool(router, 32)) {
            System.out.println("com.harmonix.session SessionChatCore initialized.");
        }
    }
