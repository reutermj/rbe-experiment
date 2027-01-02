module

import impl.Pool

/-! What a client of `Execute` is told before the answer, with a client that the test plays on a connection, and workers that it
plays too: `spec/tested/Progress.md` has the statements. -/

open Grpc Hpack Execution Messages

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

def u32 (v : Nat) : ByteArray :=
  ⟨#[(v / 16777216).toUInt8, (v / 65536).toUInt8, (v / 256).toUInt8, v.toUInt8]⟩

def frame (type flags : UInt8) (id : Nat) (payload : ByteArray) : ByteArray :=
  (u32 payload.size).extract 1 4 ++ ⟨#[type, flags]⟩ ++ u32 id ++ payload

def executePath : String := "/build.bazel.remote.execution.v2.Execution/Execute"

/-- A call of `Execute` on a stream, with its one message. -/
def call (id : Nat) (request : ByteArray) : ByteArray :=
  frame 1 0x4 id (encode #[.ofStrings ":method" "POST", .ofStrings ":path" executePath,
    .ofStrings "content-type" "application/grpc"]) ++ frame 0 1 id (messageHeader request.size ++ request)

/-- What a client is told in one message: an `Operation`. -/
structure Told where
  name : String
  /-- REAPI's number of the stage: 2 is `QUEUED`, 3 `EXECUTING` and 4 `COMPLETED`. -/
  stage : UInt64
  done : Bool
  /-- Of the response, if there is one. -/
  status : UInt64 := 0
  cached : Bool := false
deriving Repr

def decodeTold (message : ByteArray) : IO Told := do
  let told : Option Told := do
    let fs ← fields message
    let metadata ← fields (← submessage (← fields (← submessage fs 2)) 2)
    let told : Told := { name := ← String.fromUTF8? (lastBytes fs 1), stage := lastVarint metadata 1, done := lastVarint fs 3 != 0 }
    match submessage fs 5 with
    | none => return told
    | some any =>
      let response ← fields (lastBytes (← fields any) 2)
      let status := match submessage response 3 with
        | none => 0
        | some status => ((fields status).map (lastVarint · 1)).getD 99
      return { told with status, cached := lastVarint response 2 != 0 }
  told.getDM (throw (.userError "a message that is no Operation with metadata"))

/-- What a client has of one call: how many blocks of headers, whether the response has ended, and its messages. -/
structure Seen where
  headers : Nat := 0
  /-- The names of the headers in the last block. -/
  last : List String := []
  ended : Bool := false
  told : List Told := []

/-- A client on a connection, and the thread of the connection, which are both the test's. -/
structure Client where
  conn : IO.Ref Grpc.Conn
  service : Service
  /-- All that the server sent. -/
  out : IO.Ref ByteArray
  /-- How often the connection's thread was woken. -/
  woken : IO.Ref Nat

def Client.new (service : Service) : IO Client := do
  let woken ← IO.mkRef 0
  let conn : Grpc.Conn := { abandoned := ← IO.mkRef ∅, room := ← Room.new 1000000, wake := woken.modify (· + 1) }
  let client : Client := { conn := ← IO.mkRef conn, service, out := ← IO.mkRef .empty, woken }
  let (_, conn) ← conn.receive service ("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8 ++ frame 4 0 0 .empty)
  client.conn.set conn
  return client

def Client.send (c : Client) (bytes : ByteArray) : IO Unit := do
  let (_, conn) ← (← c.conn.get).receive c.service bytes
  c.conn.set conn

/-- What the connection's thread does when it is woken. -/
def Client.turn (c : Client) : IO Unit := do
  let mut conn ← (← c.conn.get).collect
  repeat
    let (output, next) := conn.takeOutput
    conn := next
    if output.isEmpty then break
    c.out.modify (· ++ output)
  c.conn.set (← conn.settle)

def Client.seen (c : Client) (id : Nat) : IO Seen := do
  let out ← c.out.get
  let mut pos := 0
  let mut seen : Seen := {}
  let mut data := ByteArray.empty
  while pos + 9 ≤ out.size do
    let length := out[pos]!.toNat * 65536 + out[pos + 1]!.toNat * 256 + out[pos + 2]!.toNat
    let stream := out[pos + 5]!.toNat * 16777216 + out[pos + 6]!.toNat * 65536 + out[pos + 7]!.toNat * 256 + out[pos + 8]!.toNat
    if stream == id then
      if out[pos + 3]! == 0 then data := data ++ out.extract (pos + 9) (pos + 9 + length)
      if out[pos + 3]! == 1 then
        let some (headers, _) := ({} : Hpack.Decoder).decode (out.extract (pos + 9) (pos + 9 + length))
          | throw (.userError "headers that do not decode")
        seen := { seen with headers := seen.headers + 1, last := headers.toList.map fun h => (String.fromUTF8? h.name).getD "" }
      if out[pos + 3]! ≤ 1 && out[pos + 4]! &&& 1 != 0 then seen := { seen with ended := true }
    pos := pos + 9 + length
  let mut start := 0
  let mut told := #[]
  while start + 5 ≤ data.size do
    let length := data[start + 1]!.toNat * 16777216 + data[start + 2]!.toNat * 65536 + data[start + 3]!.toNat * 256 + data[start + 4]!.toNat
    told := told.push (← decodeTold (data.extract (start + 5) (start + 5 + length)))
    start := start + 5 + length
  return { seen with told := told.toList }

/-- What the client has of a call once it has so many messages, which have ten seconds to come. -/
def Client.wait (c : Client) (what : String) (id count : Nat) : IO Seen := do
  for _ in [0:1000] do
    c.turn
    let seen ← c.seen id
    if seen.told.length ≥ count then
      check (seen.told.length == count) s!"{what}: {seen.told.length} messages and not {count}: {repr seen.told}"
      return seen
    IO.sleep 10
  throw (.userError s!"{what}: there are not {count} messages: {repr (← c.seen id).told}")

/-- The connection's thread is woken once more than `before`, which has ten seconds to happen. Nobody looks meanwhile. -/
def Client.wakes (c : Client) (what : String) (before : Nat) : IO Unit := do
  for _ in [0:1000] do
    if (← c.woken.get) > before then return
    IO.sleep 10
  throw (.userError s!"{what}: the connection's thread is not woken")

/-- Nothing more comes for a call in a tenth of a second. -/
def Client.still (c : Client) (what : String) (id count : Nat) : IO Unit := do
  for _ in [0:10] do
    IO.sleep 10
    c.turn
  let seen ← c.seen id
  check (seen.told.length == count) s!"{what}: {seen.told.length} messages and not {count}: {repr seen.told}"

def stages (seen : Seen) : List UInt64 := seen.told.map (·.stage)

/-- The last message is done and the only one that is, all have one name, and the response has ended after it, with the headers
before the first message and after the last. -/
def answered (what : String) (seen : Seen) : IO Told := do
  let some last := seen.told.getLast? | throw (.userError s!"{what}: no message")
  check (last.done && last.stage == 4) s!"{what}: the last message is not done: {repr seen.told}"
  check (seen.told.dropLast.all (!·.done)) s!"{what}: a message before the last is done: {repr seen.told}"
  check (!last.name.isEmpty && seen.told.all (·.name == last.name)) s!"{what}: the messages do not have one name: {repr seen.told}"
  check (seen.ended && seen.headers == 2) s!"{what}: the response has {seen.headers} blocks of headers, or has not ended"
  return last

/-- An action with these platform properties, unlike those of another number. It does not get run here. -/
def action (number : Nat) (properties : List (String × String)) : ByteArray :=
  let digest := putDigest .empty { hash := Sha256.hash .empty, size_bytes := 0 }
  let platform := properties.foldl (init := ByteArray.empty) fun out (name, value) =>
    putBytes out 1 (putBytes (putBytes .empty 1 name.toUTF8) 2 value.toUTF8)
  let timed := putBytes (putBytes (putBytes .empty 1 digest) 2 digest) 6 (putNumber .empty 1 (number + 1).toUInt64)
  putBytes timed 10 platform

def succeeded : Performed := { executed := { status := RPC_OK, result := putBytes .empty 5 "out".toUTF8 }, succeeded := true }

/-- What a line gets, which has ten seconds to come. -/
def take (what : String) (l : Pool.Line) : IO Pool.Work := do
  let tries ← IO.mkRef 0
  try
    l.take (pure ()) do
      IO.sleep 10
      tries.modify (· + 1)
      return (← tries.get) ≥ 1000
  catch e => throw (.userError s!"no action: {what} ({e})")

def machine (p : Pool) (name : String) : IO Pool.Line :=
  p.join name.toUTF8 "" s!"2 cpu, 1 {Platform.nodeKind name}" (some { name, address := s!"{name}.example", location := "" })

def test : IO Unit := do
  let cache ← Cache.new 1073741824
  let group ← cache.group
  -- The request for an action, which is stored.
  let request (number : Nat) (properties : List (String × String) := []) : IO ByteArray := do
    let data := action number properties
    check (← (Blobs.ofCache cache group).put (digestOf data) data) "no room"
    return putBytes .empty 6 (putDigest .empty (digestOf data))
  let pool ← Pool.new
  let line ← pool.join "first".toUTF8 "" "1 cpu"
  let executor ← Executor.new cache pool.run
  let client ← Client.new (executor.service (← Room.new 1000000))

  -- An action that waits and then runs: the client is told that it waits, that it runs once a line has it and not before, and
  -- then the answer.
  client.send (call 1 (← request 0))
  let seen ← client.wait "an action that waits" 1 1
  check (stages seen == [2] && seen.told.all (!·.done) && seen.headers == 1 && !seen.ended) s!"it does not wait: {repr seen.told}"
  client.still "an action that waits" 1 1
  -- The connection's thread is woken when the action runs: it does not find out by looking now and then.
  let woken ← client.woken.get
  discard <| take "the action that waits" line
  client.wakes "an action that a line has" woken
  let seen ← client.wait "an action that a line has" 1 2
  check (stages seen == [2, 3] && seen.told.all (!·.done) && !seen.ended) s!"it does not run: {repr seen.told}"
  client.still "an action that runs" 1 2
  line.finish succeeded
  let seen ← client.wait "an action that is done" 1 3
  let last ← answered "an action that is done" seen
  check (stages seen == [2, 3, 4] && last.status == 0 && !last.cached) s!"not as expected: {repr seen.told}"
  client.still "an action that is done" 1 3

  -- An answer from the cache is the one message, as it was.
  client.send (call 3 (← request 0))
  let seen ← client.wait "a cached action" 3 1
  check (seen.told.all fun t => t.done && t.stage == 4 && t.cached && t.status == 0) s!"not from the cache: {repr seen.told}"
  check (seen.ended && seen.headers == 2) "the response from the cache has not ended"
  client.still "a cached action" 3 1

  -- So is a refusal: of the queue, for devices that no worker has, and before that, for an action that is not there.
  client.send (call 5 (← request 1 [("devices", "1 gpu")]))
  let seen ← client.wait "an action for a device that nobody has" 5 1
  check (seen.told.all fun t => t.done && t.stage == 4 && t.status == RPC_INVALID_ARGUMENT.toInt64.toUInt64)
    s!"not refused: {repr seen.told}"
  client.still "an action that is refused" 5 1
  client.send (call 7 (putBytes .empty 6 (putDigest .empty (digestOf "nothing".toUTF8))))
  let seen ← client.wait "an action that is not there" 7 1
  check (seen.told.all fun t => t.done && t.status == RPC_FAILED_PRECONDITION.toInt64.toUInt64) s!"not refused: {repr seen.told}"

  -- A client that was sent nothing while the action waited is told that it runs, and not that it waited. When the worker goes
  -- and the next one has the action, it is not told again.
  let second ← pool.join "second".toUTF8 "" "1 cpu"
  client.send (call 9 (← request 2))
  let onFirst ← (take "the action of a slow client" line).toBaseIO
  let onSecond ← if onFirst.toOption.isSome then pure none else some <$> take "the action of a slow client" second
  IO.sleep 50
  let seen ← client.wait "a client that looks late" 9 1
  check (stages seen == [3] && seen.told.all (!·.done)) s!"it is not told that it runs, and that alone: {repr seen.told}"
  let other := if onSecond.isSome then line else second
  (if onSecond.isSome then second else line).fail true
  discard <| take "the action whose worker went" other
  client.still "an action that runs again" 9 1
  other.finish succeeded
  let seen ← client.wait "an action that ran twice" 9 2
  discard <| answered "an action that ran twice" seen

  -- A client that gives the call up is sent nothing more, though a line takes the action after that.
  client.send (call 11 (← request 3))
  discard <| client.wait "a call that is given up" 11 1
  client.send (frame 3 0 11 (u32 8))
  discard <| take "the action that nobody waits for" other
  client.still "a call that was given up" 11 1
  check (!(← client.seen 11).ended) "a call that was given up has an end"
  other.finish succeeded

  -- The same of the call itself, without a connection: once whoever asked has left, there is nothing to send, whatever the
  -- queue says then. And once the answer is there, there is nothing but the answer.
  let some make := executor.service (← Room.new 1000000) executePath | throw (.userError "no Execute")
  for leaves in [true, false] do
    let handler ← make
    discard <| handler.message (.ofByteArray (← request (if leaves then 4 else 5)))
    let .later reply abandon ← handler.finish | throw (.userError "Execute answers at once")
    let some early ← handler.early | throw (.userError "Execute sends nothing early")
    let mut waits := false
    for _ in [0:1000] do
      if !waits then
        waits := !(← early.take).isEmpty
        if !waits then IO.sleep 10
    check waits "it is not said to wait"
    if leaves then abandon
    discard <| take "an action whose caller has left, or has not looked" other
    IO.sleep 50
    if leaves then check (← early.take).isEmpty "something is sent to a caller who has left"
    other.finish succeeded
    discard <| IO.wait reply
    check (← early.take).isEmpty "something is sent after the answer"

  -- An action for two machines: the client is told that it waits, and that it runs only once both machines have it.
  let a ← machine pool "a"
  let b ← machine pool "b"
  client.send (call 13 (← request 6 [("nodes", "2")]))
  let seen ← client.wait "an action for two machines" 13 1
  check (stages seen == [2]) s!"it does not wait: {repr seen.told}"
  let onA ← take "the first machine" a
  let beginsA ← IO.asTask (prio := .dedicated) onA.begin
  client.still "an action that one machine of two has" 13 1
  let onB ← take "the second machine" b
  let beginsB ← IO.asTask (prio := .dedicated) onB.begin
  let seen ← client.wait "an action that both machines have" 13 2
  check (stages seen == [2, 3] && seen.told.all (!·.done)) s!"it does not run: {repr seen.told}"
  check ((← IO.wait beginsA).toOption == some true && (← IO.wait beginsB).toOption == some true) "it does not begin"
  a.finish succeeded
  client.still "an action that is done on one machine of two" 13 2
  b.finish succeeded
  let seen ← client.wait "an action that is done on two machines" 13 3
  discard <| answered "an action that is done on two machines" seen

  -- Whatever the queue says, and in which order: no stage is told twice, and none after a later one.
  let says : IO.Ref (Array (IO.Promise Unit)) ← IO.mkRef #[]
  let next : IO Unit := do
    let said ← IO.Promise.new
    says.modify (·.push said)
    discard <| IO.wait said.result?
  let go : IO Unit := do
    for _ in [0:1000] do
      if (← says.get).isEmpty then IO.sleep 10
    let all ← says.swap #[]
    check (all.size == 1) "the queue of the test does not wait"
    for said in all do said.resolve ()
  let odd ← Executor.new cache fun caller _ _ => do
    caller.heard .executing
    next
    caller.heard .queued
    caller.heard .executing
    caller.heard .queued
    next
    return succeeded
  let client ← Client.new (odd.service (← Room.new 1000000))
  client.send (call 1 (← request 7))
  let seen ← client.wait "a queue that says that it runs" 1 1
  check (stages seen == [3]) s!"it does not run: {repr seen.told}"
  go
  client.still "a queue that says that it waits after that" 1 1
  go
  let seen ← client.wait "a queue that says much" 1 2
  discard <| answered "a queue that says much" seen

  -- A call that ends with an error after a message has that as the end of the response which the message began.
  let reply : IO.Promise Reply ← IO.Promise.new
  let sent ← IO.mkRef false
  let one := encodeProgress "operations/x" (digestOf .empty) .queued
  let early : Early := {
    take := do if ← sent.modifyGet fun was => (was, true) then return #[] else return #[.ofByteArray (messageHeader one.size ++ one)]
    listen := fun _ => pure () }
  let failing : Service := fun _ => some do
    let handler ← unary fun _ => return .later (reply.result?.map fun r => .ok (r.getD { status := unimplemented "" }))
    return { handler with early := pure (some early) }
  let client ← Client.new failing
  client.send (call 1 .empty)
  let seen ← client.wait "a call that will fail" 1 1
  check (seen.headers == 1 && !seen.ended) "the response has not begun, or has ended"
  reply.resolve { status := resourceExhausted "no more" }
  for _ in [0:1000] do
    client.turn
    if !(← client.seen 1).ended then IO.sleep 10
  let seen ← client.seen 1
  check (seen.ended && seen.headers == 2 && seen.told.length == 1) s!"the response has {seen.headers} blocks of headers, or no end"
  check (seen.last.contains "grpc-status" && !seen.last.any (·.startsWith ":")) s!"the response ends with the headers {seen.last}"
  IO.println "all as expected"

public def main : IO UInt32 := do
  -- The pool's threads never end, so the process has to.
  try test; IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
