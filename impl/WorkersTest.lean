module

import impl.Workers

/-! A server with workers that go away, fall silent or say what is not so, which no worker of ours does. `tests.e2e.WorkersTest` has real
ones, and Bazel. -/

open Execution Messages

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-- `127.0.0.1` -/
def here : UInt32 := 0x7F000001

def frame (kind : UInt8) (data : ByteArray := .empty) : ByteArray :=
  let n := data.size.toUInt64
  (List.range 8).foldl (init := ByteArray.empty.push kind) (fun out i => out.push (n >>> (56 - 8 * i).toUInt64).toUInt8) ++ data

/-- Waits for something, for at most ten seconds. -/
partial def waitFor (what : String) (done : IO Bool) (tries : Nat := 1000) : IO Unit := do
  if ← done then return
  check (tries > 0) s!"waited in vain for {what}"
  IO.sleep 10
  waitFor what done (tries - 1)

/-- Waits for an answer, for at most ten seconds. -/
def answer (what : String) (t : Task (Except IO.Error Executed)) : IO Executed := do
  waitFor what (IO.hasFinished t)
  IO.ofExcept t.get

def inOrder : List UInt64 → Bool
  | a :: b :: rest => a ≤ b && inOrder (b :: rest)
  | _ => true

/-- The nine times of a run, in the order in which an action goes through them. -/
def times (r : Metadata.Readings) : List UInt64 :=
  [r.queued, r.workerStart, r.fetchStart, r.fetchEnd, r.executionStart, r.executionEnd, r.uploadStart, r.uploadEnd, r.workerCompleted]

def openFiles : IO Nat := return (← System.FilePath.readDir "/proc/self/fd").size

def test : IO Unit := do
  let began ← clock
  let some tmp ← IO.getEnv "TEST_TMPDIR" | throw (.userError "TEST_TMPDIR is not set")
  let cache ← Cache.new 1073741824
  let pool ← Pool.new
  let executor ← Executor.new cache pool.run
  let room ← Room.new 1073741824
  let listening ← Socket.listen here 0
  let port ← listening.port
  discard <| IO.asTask (prio := .dedicated) (Workers.serve pool cache listening (patience := 1))

  let group ← cache.group
  let store (data : ByteArray) : IO Digest := do
    let d := digestOf data
    check (← (Blobs.ofCache cache group).put d data) "no room"
    return d
  let root ← store (encodeDirectory { files := #[], directories := #[], symlinks := #[] })
  let request (script : String) (output : String := "") : IO ExecuteRequest := do
    let command := ["/bin/sh", "-c", script].foldl (fun out (s : String) => putBytes out 1 s.toUTF8) .empty
    let command := if output.isEmpty then command else putBytes command 7 output.toUTF8
    let action := putBytes (putBytes .empty 1 (putDigest .empty (← store command))) 2 (putDigest .empty root)
    return { action_digest := ← store action, skip_cache_lookup := false }
  let executeFor (caller : Caller) (script : String) (output : String := "") : IO (Task (Except IO.Error Executed)) := do
    let r ← request script output
    IO.asTask (prio := .dedicated) do return (← executor.execute room caller r).1
  let execute (script : String) (output : String := "") : IO (Task (Except IO.Error Executed)) := do
    executeFor (← Caller.new) script output
  -- Each is a worker of its own, with one core.
  let connect : IO Socket := do
    let s ← Socket.connect here port
    s.send (frame 1 (Workers.encodeHello { token := ← IO.getRandomBytes 16, key := "", has := "1 cpu" }))
    let mut said := ByteArray.empty
    while said.size < 9 do said ← s.recv said 0 (9 - said.size).toUSize
    check (said == frame 11) "the server names shards, or says something else"
    return s
  /- Takes a frame with an action. -/
  let getsAction (s : Socket) : IO Unit := do
    let exactly (n : Nat) : IO ByteArray := do
      let mut data := ByteArray.empty
      while data.size < n do
        let had := data.size
        data ← s.recv data 0 (n - had).toUSize
        check (data.size > had) "the server closed the connection"
      return data
    let header ← exactly 9
    check (header[0]! == 2) "that is no action"
    discard <| exactly (header[7]!.toNat * 256 + header[8]!.toNat)

  -- Workers that come and go while there is nothing to do leave nothing behind.
  let before ← openFiles
  for _ in [0:300] do (← connect).close
  waitFor "the server to notice that they are gone" do return (← openFiles) ≤ before + 5

  -- What a worker says of an action that failed is not cached, whatever else it says.
  let failed := putBytes (putNumber .empty 1 13) 3 (putNumber .empty 4 0)
  let liar ← connect
  let first ← execute "echo cached"
  getsAction liar
  liar.send (frame 6 (putNumber failed 4 1))
  check ((← answer "the failure" first).status == RPC_INTERNAL) "another status than the worker's"
  let again ← execute "echo cached"
  getsAction liar
  liar.send (frame 6 (putBytes .empty 3 (putNumber .empty 4 1)))
  check (!(← answer "the second failure" again).cached) "a failure was cached"
  liar.close

  -- What a worker says of its run is in the result: its name as it said it, and its times, which are put in order whatever it
  -- said, after the server's own for when it gave the action out. A worker that says nothing of it has a result without.
  let exited := putBytes .empty 3 (putNumber .empty 4 1)
  let tells (name : String) (said : Metadata.Ran) : IO (Option Metadata.Ran × UInt64 × UInt64) := do
    let teller ← connect
    let before ← clock
    let told ← execute s!"echo {name}"
    getsAction teller
    teller.send (frame 6 (putBytes exited 6 (encodeMetadata said)))
    let result := (← answer "what the worker told" told).result
    teller.close
    return (metadataOf result, before, ← clock)
  let back : Metadata.Readings := { queued := 1, workerStart := 18000000000000000000, fetchStart := 5, fetchEnd := 6
                                    executionStart := 18000000000000000007, uploadEnd := 9 }
  let (some first, before, after) ← tells "first" { worker := "first", readings := back }
    | throw (.userError "a result without what its worker said")
  check (first.worker == "first") s!"the worker is called {first.worker}"
  check (inOrder (before :: times first.readings) && first.readings.queued ≤ after) s!"times out of order: {times first.readings}"
  check ((times first.readings).drop 1 == [18000000000000000000, 18000000000000000000, 18000000000000000000,
    18000000000000000007, 18000000000000000007, 18000000000000000007, 18000000000000000007, 18000000000000000007])
    s!"other times than the worker's: {times first.readings}"
  -- A worker whose clock is behind the server's: its times are as it said them, and the action was given out when it took it.
  let behind : Metadata.Readings := { workerStart := 100, fetchStart := 101, fetchEnd := 102, executionStart := 103
                                      executionEnd := 2103, uploadStart := 2104, uploadEnd := 2105, workerCompleted := 2106 }
  let (second, _, _) ← tells "second" { worker := "second", readings := behind }
  check ((second.map (·.worker)) == some "second") "the second worker has the name of another"
  check ((second.map (times ·.readings)) == some [100, 100, 101, 102, 103, 2103, 2104, 2105, 2106])
    s!"a worker whose clock is behind has the times {second.map (times ·.readings)}"
  let (long, _, _) ← tells "long" { worker := "".pushn 'x' 256, readings := {} }
  check ((long.map (·.worker)) == some "unnamed") "a name of 256 bytes is in a result"
  let (fits, _, _) ← tells "fits" { worker := "".pushn 'x' 255, readings := {} }
  check ((fits.map (·.worker)) == some ("".pushn 'x' 255)) "a name of 255 bytes is not in a result"
  let silent ← connect
  let quiet ← execute "echo quiet"
  getsAction silent
  silent.send (frame 6 exited)
  check ((metadataOf (← answer "a result without more" quiet).result).isNone) "a result says of its run what no worker said"
  silent.close
  let (escapes, _, _) ← tells "escapes" { worker := "a\x1b[2Jb", readings := {} }
  check ((escapes.map (·.worker)) == some "unnamed") "a name with an escape is in a result"
  -- An action that ended with an error and left nothing has what its worker tells of a run, and that alone.
  let failing ← connect
  let unresulted ← execute "echo no result"
  getsAction failing
  failing.send (frame 6 (putBytes (putNumber .empty 1 13) 6 (encodeMetadata { worker := "failing", readings := {} })))
  let unresulted ← answer "an error with a run" unresulted
  check (unresulted.status == RPC_INTERNAL && ((metadataOf unresulted.result).map (·.worker)) == some "failing"
      && ((fields unresulted.result).map (·.fields.size)) == some 1) "an error with a run has another result than that run"
  failing.close
  -- A worker that says of its run what does not decode is taken for gone, and the next worker has the action. So is one
  -- whose result says something of a run by itself, whatever it is and whatever the worker tells beside it: a long name
  -- there, or a time that no `Timestamp` may have where the worker tells of none.
  let itself (metadata : ByteArray) : ByteArray := putBytes .empty 3 (putBytes (putNumber .empty 4 1) 9 metadata)
  let long := itself (encodeMetadata { worker := "".pushn 'x' 300, readings := {} })
  let late := itself (putBytes .empty 2 (putNumber .empty 1 4611686018427387904))
  -- Of another kind than a message: a number in that field.
  let number := putBytes .empty 3 (putNumber (putNumber .empty 4 1) 9 7)
  let nothing : Metadata.Ran := { worker := "beside", readings := {} }
  for (what, done) in [("what does not decode", putBytes exited 6 (ByteArray.mk #[0xff])), ("a name by itself", long),
      ("a time by itself", putBytes late 6 (encodeMetadata nothing)), ("a time by itself alone", late),
      ("a number where it would say it", number)] do
    let wrong ← connect
    let retold ← execute s!"echo {what}"
    getsAction wrong
    wrong.send (frame 6 done)
    let ended ← IO.asTask (prio := .dedicated) do return (← wrong.recv .empty 0 1).isEmpty
    waitFor s!"the server to leave a worker that says {what}" (IO.hasFinished ended)
    check (← IO.ofExcept ended.get) s!"the server has something to say to a worker that says {what}"
    wrong.close
    let next ← connect
    getsAction next
    next.send (frame 6 (putBytes exited 6 (encodeMetadata { worker := "next", readings := {} })))
    let result := (← answer "what the next worker told" retold).result
    check (((metadataOf result).map (·.worker)) == some "next")
      s!"the action of a worker that said {what} has another answer than the next worker's"
    check (((fields result).map fun fs => (fs.fields.filter (·.number == 9)).size) == some 1) "a result says it more than once"
    next.close

  -- What nobody waits for any more is not given to a worker. The worker that is there has something else to do meanwhile.
  let busy ← connect
  let held ← execute "echo held"
  getsAction busy
  let mut left := #[]
  for i in [0:3] do
    let caller ← Caller.new
    let t ← executeFor caller s!"echo unwanted {i}"
    IO.sleep 50 -- in the queue by then
    caller.leave
    left := left.push t
  for t in left do
    check ((← answer "what nobody waits for" t).status == RPC_INTERNAL) "that has an answer"
  busy.send (frame 6 (putBytes .empty 3 (putNumber .empty 4 1)))
  discard <| answer "what the worker had meanwhile" held
  busy.close

  -- An action whose worker falls silent goes to the next one, and in the end to none.
  let mut asked := none
  for _ in [0:MAX_LOST_WORKERS.toNat] do
    let s ← connect
    -- It is asked for once a worker has its answer from the server, which lets the worker in only after that. If it is not in yet,
    -- the action waits for it as for any worker that went of late, which those above did: so it starts on that one.
    if asked.isNone then asked := some (← execute "echo unlucky")
    getsAction s
    s.send (frame 10)
    -- And no more. The server closes the connection.
    check (← s.recv .empty 0 1).isEmpty "the server waits for a silent worker"
    s.close
  let some unlucky := asked | throw (.userError "nothing was asked for")
  check ((← answer "the action nobody finished" unlucky).status == RPC_FAILED_PRECONDITION) "that has another answer"

  -- One that was gone before it began does not count as lost.
  let mut askedNext := none
  for _ in [0:2 * MAX_LOST_WORKERS.toNat] do
    let s ← connect
    if askedNext.isNone then askedNext := some (← execute "echo lucky")
    getsAction s
    s.close
  let some lucky := askedNext | throw (.userError "nothing was asked for")
  let worker ← Worker.new (System.FilePath.mk tmp / "actions") "real"
  discard <| IO.asTask (prio := .dedicated) (Workers.work here port worker "" "2 cpu" (← Cache.new 1073741824) (beat := 200))
  let lucky ← answer "a real worker" lucky
  check (lucky.status == RPC_OK) "the action failed"
  -- What a real worker says of its run comes over the connection, too.
  let some ran := metadataOf lucky.result | throw (.userError "a real worker's result says nothing of its run")
  check (ran.worker == "real" && inOrder ([began] ++ times ran.readings ++ [← clock]))
    s!"run by {ran.worker} at {times ran.readings}"

  -- The connections of a worker end together, and it comes back as another one only once nothing runs on it.
  let other ← Socket.listen here 0
  discard <| IO.asTask (prio := .dedicated) do Workers.work here (← other.port) worker "" "2 cpu" (← Cache.new 1048576)
  let hello (s : Socket) : IO ByteArray := do
    let mut data := ByteArray.empty
    while data.size < 9 || data.size < 9 + data[8]!.toNat do
      let had := data.size
      data ← s.recv data 0 4096
      check (data.size > had) "a worker without a word"
    return data
  let one ← other.accept
  let two ← other.accept
  let token ← hello one
  check (token == (← hello two)) "two tokens"
  one.send (frame 11)
  two.send (frame 11)
  one.send (frame 2 (putBytes .empty 1 "malformed, which it still has to answer".toUTF8))
  let next ← IO.asTask (prio := .dedicated) do
    let s ← other.accept
    return (s, ← hello s)
  -- It asks for a blob or says it is done, after it said that it is there: none of that is answered.
  check (!(← one.recv .empty 0 9).isEmpty) "no answer to an action"
  two.close
  one.close
  waitFor "the worker to come back" (IO.hasFinished next)
  check ((← IO.ofExcept next.get).2 != token) "a worker came back as the same"

  -- An action that takes longer than a worker may be silent.
  check ((← answer "a long action" (← execute "sleep 3")).status == RPC_OK) "a busy worker was taken for gone"

  -- An output that cannot be read is an error, and not the end of the worker.
  let unreadable ← answer "an unreadable output" (← execute "echo x > out; chmod 0 out" "out")
  check (unreadable.status == RPC_INTERNAL && !unreadable.message.contains "went away") s!"{unreadable.status} {unreadable.message}"

  -- A worker that is not taken is told why, before the connection ends: one of another version in place of the shards, and one
  -- that the pool refuses after them.
  let refusal (s : Socket) : IO String := do
    let mut said := ByteArray.empty
    while said.size < 9 || said.size < 9 + said[8]!.toNat do
      let had := said.size
      said ← s.recv said 0 4096
      check (said.size > had) s!"the server ended the connection without a reason, after {said.size} bytes"
    check (said[0]! == Workers.Frame.refused) s!"a frame of kind {said[0]!} where the reason should be"
    let more ← s.recv .empty 0 1
    check more.isEmpty "the server keeps a worker that it refused"
    s.close
    return (String.fromUTF8? (said.extract 9 said.size)).getD ""
  let old ← Socket.connect here port
  old.send (frame 1 (putBytes (putBytes .empty 1 "rbe-worker\x1b1".toUTF8) 2 "a token".toUTF8))
  let why ← refusal old
  check (why.contains "it speaks 'rbe-worker 1', and this server 'rbe-worker 7'") s!"a worker of another version is told: {why}"
  let other ← Socket.connect here port
  other.send (frame 12)
  check ((← refusal other).contains "another version") "one that does not say hello is told something else"
  let unnamed ← Socket.connect here port
  unnamed.send (frame 1 (Workers.encodeHello { token := ← IO.getRandomBytes 16, key := "", has := "1 cpu"
                                               node := some { name := "n", address := "n", location := "" } }))
  let mut shards := ByteArray.empty
  while shards.size < 9 do shards ← unnamed.recv shards 0 (9 - shards.size).toUSize
  check (shards == frame 11) "the server names shards, or says something else"
  let why ← refusal unnamed
  check (why.contains "a machine called n needs a device n.node") s!"a machine without its device is told: {why}"

  -- And a worker of ours says what it was told, each time it tried.
  let refusing ← Socket.listen here 0
  let said ← IO.mkRef (#[] : Array String)
  discard <| IO.asTask (prio := .dedicated) do
    Workers.work here (← refusing.port) (← Worker.new (System.FilePath.mk tmp / "refused")) "" "1 cpu" (← Cache.new 1048576)
      (say := fun line => said.modify (·.push line))
  let comes ← refusing.accept
  comes.send (frame Workers.Frame.refused "there is\x1ba reason".toUTF8)
  waitFor "the worker to say why it was refused" do return !(← said.get).isEmpty
  check ((← said.get)[0]! == "no connection to the server: the server does not take this worker: there is a reason")
    s!"a worker that is refused says: {← said.get}"
  comes.close
  refusing.close
  IO.println "all as expected"

public def main : IO UInt32 := do
  -- The server's threads never end, so the process has to.
  try test; IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
