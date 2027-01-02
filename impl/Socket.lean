module

public import Init.System.IO

/-! TCP sockets, each call waiting on the thread that makes it. `impl/socket.c` has them in C, since Lean's library passes every byte
through one thread for all connections. What it does is trusted, and is only what the comments here say. -/

public section

/-- A socket that is open. It has to be closed once, and not used after. -/
structure Socket where
  private fd : UInt32

namespace Socket

@[extern "rbe_socket_listen"] private opaque listenRaw (address : UInt32) (port : UInt16) : IO UInt32
@[extern "rbe_socket_port"] private opaque portRaw (fd : UInt32) : IO UInt16
@[extern "rbe_socket_accept"] private opaque acceptRaw (fd : UInt32) : IO UInt32
@[extern "rbe_socket_connect"] private opaque connectRaw (address : UInt32) (port : UInt16) (seconds : UInt32) : IO UInt32
@[extern "rbe_socket_recv"]
private opaque recvRaw (fd : UInt32) (buffer : ByteArray) (start max : USize) : IO ByteArray
@[extern "rbe_socket_send"] private opaque sendRaw (fd : UInt32) (data : @& ByteArray) : IO Unit
@[extern "rbe_socket_patience"] private opaque patienceRaw (fd seconds : UInt32) : IO Unit
@[extern "rbe_socket_end"] private opaque endRaw (fd : UInt32) : IO Unit
@[extern "rbe_socket_abort"] private opaque abortRaw (fd : UInt32) : IO Unit
@[extern "rbe_socket_close"] private opaque closeRaw (fd : UInt32) : IO Unit

@[extern "rbe_waker_new"] private opaque wakerNewRaw : IO UInt64
@[extern "rbe_waker_wake"] private opaque wakeRaw (fd : UInt32) : BaseIO Unit
@[extern "rbe_socket_wait"] private opaque waitRaw (fd wake seconds : UInt32) : IO Bool

/-- Listens on an IPv4 address, its first byte highest, and a port; 0 lets the system choose one. -/
def listen (address : UInt32) (port : UInt16) : IO Socket := return ⟨← listenRaw address port⟩

/-- The port of a socket that listens. -/
def port (s : Socket) : IO UInt16 := portRaw s.fd

/-- Connects to an address and port, as in `listen`. That, and `recv` and `send` from then on, fail when nothing moves for `patience`
seconds, or never for 0. -/
def connect (address : UInt32) (port : UInt16) (patience : UInt32 := 0) : IO Socket :=
  return ⟨← connectRaw address port patience⟩

/-- Waits for a client. If that is gone one day without a word, such as with its machine, `recv` and `wait` notice within about a minute. -/
def accept (s : Socket) : IO Socket := return ⟨← acceptRaw s.fd⟩

/-- The bytes of `buffer` from `start` on, followed by bytes the client sent: at least one, unless it will send no more, and at most `max`,
or 1 GB. -/
def recv (s : Socket) (buffer : ByteArray) (start max : USize) : IO ByteArray :=
  recvRaw s.fd buffer start max

/-- Sends all of `data`. -/
def send (s : Socket) (data : ByteArray) : IO Unit := sendRaw s.fd data

/-- From now on, `recv` and `send` fail when nothing moves for that many seconds, or never for 0. -/
def setPatience (s : Socket) (seconds : UInt32) : IO Unit := patienceRaw s.fd seconds

/-- Tells the client that nothing more will be sent. -/
def finish (s : Socket) : IO Unit := endRaw s.fd

/-- Ends the connection, also for a thread that is in `recv` or `send`. The socket still has to be closed. -/
def abort (s : Socket) : IO Unit := abortRaw s.fd

def close (s : Socket) : IO Unit := closeRaw s.fd

end Socket

/-- Lets other threads end a `Socket.wait`: a pipe. It has to be closed once, and not used after. -/
structure Waker where
  private read : UInt32
  private write : UInt32

def Waker.new : IO Waker := do
  let fds ← Socket.wakerNewRaw
  return ⟨(fds >>> 32).toUInt32, fds.toUInt32⟩

/-- Ends the `wait` that goes on, or else the next one. -/
def Waker.wake (w : Waker) : BaseIO Unit := Socket.wakeRaw w.write

def Waker.close (w : Waker) : IO Unit := do
  Socket.closeRaw w.read
  Socket.closeRaw w.write

namespace Socket

/-- Waits until `recv` would not wait, or until `w` is woken, or so many seconds have passed, at most 1000, or for ever for 0. Returns
whether `recv` would not. -/
def wait (s : Socket) (w : Waker) (seconds : UInt32 := 0) : IO Bool := waitRaw s.fd w.read seconds

end Socket
