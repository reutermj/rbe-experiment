module

public import impl.Messages
public import spec.model.service.Execution
public import spec.claims.Metadata.Rules
public import spec.claims.Progress.Rules

/-! Decoding and encoding the messages of `Execute`. Tested, not proved. -/

public section

namespace Messages

/-- An `ExecuteRequest`: the action's digest, and whether not to look for a cached result. -/
def decodeExecute (data : ByteArray) : Option ExecuteRequest := do
  let fs ← fields data
  if !servedHere fs 9 then none
  return { action_digest := ← decodeDigest (← submessage fs 6), skip_cache_lookup := lastVarint fs 3 != 0 }

/-- An `Action`, as far as we need it. -/
structure Action where
  command : Digest
  inputRoot : Digest
  /-- In milliseconds, and `none` if there is none. -/
  timeout : Option Int
  doNotCache : Bool
  /-- What it asks for of the machine it runs on: names and values. -/
  platform : Array (String × String)

/-- A field of several strings. `none` if one is not UTF-8. -/
def strings (fs : Fields) (number : UInt64) : Option (Array String) :=
  (repeated fs number).mapM (String.fromUTF8? ·)

/-- The properties of a `Platform`, or none if it is not there. -/
private def properties (fs : Fields) (number : UInt64) : Option (Array (String × String)) := do
  let some platform := submessage fs number | return #[]
  (repeated (← fields platform) 1).mapM fun p => do
    let p ← fields p
    return (← String.fromUTF8? (lastBytes p 1), ← String.fromUTF8? (lastBytes p 2))

def decodeAction (data : ByteArray) : Option Action := do
  let fs ← fields data
  let timeout ← match submessage fs 6 with
    | none => some none
    | some t => do
      let t ← fields t
      some <| some <| (lastVarint t 1).toInt64.toInt * 1000 - -(lastVarint t 2).toUInt32.toInt32.toInt / 1000000
  return {
    command := ← decodeDigest (← submessage fs 1)
    inputRoot := ← decodeDigest (← submessage fs 2)
    timeout
    doNotCache := lastVarint fs 7 != 0
    platform := ← properties fs 10 }

/-- A `Command`, as far as we need it. -/
structure Command where
  arguments : Array String
  environment : Array (String × String)
  outputPaths : Array String
  workingDirectory : String
  /-- As in the action: clients send it in both. -/
  platform : Array (String × String)

def decodeCommand (data : ByteArray) : Option Command := do
  let fs ← fields data
  -- `output_files` and `output_directories` count only if `output_paths` are not there. We do not support them.
  if (repeated fs 7).isEmpty && !((repeated fs 3).isEmpty && (repeated fs 4).isEmpty) then none
  let environment ← (repeated fs 2).mapM fun v => do
    let v ← fields v
    return (← String.fromUTF8? (lastBytes v 1), ← String.fromUTF8? (lastBytes v 2))
  return {
    arguments := ← strings fs 1
    environment
    outputPaths := ← strings fs 7
    workingDirectory := ← String.fromUTF8? (lastBytes fs 6)
    platform := ← properties fs 5 }

/-- A `Directory`: what is in it, by name. -/
structure Directory where
  /-- With whether each can be executed. -/
  files : Array (String × Digest × Bool)
  directories : Array (String × Digest)
  /-- With what each link holds. -/
  symlinks : Array (String × String)

/-- Whether this can name something in a directory, and nothing outside of it. -/
def isName (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && !s.contains '/' && !s.contains '\x00'

private def nameOf (fs : Fields) : Option String := do
  let name ← String.fromUTF8? (lastBytes fs 1)
  if isName name then some name else none

def decodeDirectory (data : ByteArray) : Option Directory := do
  let fs ← fields data
  return {
    files := ← (repeated fs 1).mapM fun f => do
      let f ← fields f
      return (← nameOf f, ← decodeDigest (← submessage f 2), lastVarint f 4 != 0)
    directories := ← (repeated fs 2).mapM fun d => do
      let d ← fields d
      return (← nameOf d, ← decodeDigest (← submessage d 2))
    symlinks := ← (repeated fs 3).mapM fun s => do
      let s ← fields s
      return (← nameOf s, ← String.fromUTF8? (lastBytes s 2)) }

/-- A string or bytes field, which proto3 leaves out when it is empty. -/
private def putNonempty (out : ByteArray) (number : UInt64) (bytes : ByteArray) : ByteArray :=
  if bytes.isEmpty then out else putBytes out number bytes

private def putString (out : ByteArray) (number : UInt64) (s : String) : ByteArray :=
  putNonempty out number s.toUTF8

private def putFlag (out : ByteArray) (number : UInt64) (b : Bool) : ByteArray :=
  putNumber out number (if b then 1 else 0)

/-- A `Directory`, each part already sorted by name. -/
def encodeDirectory (d : Directory) : ByteArray :=
  let out := d.files.foldl (init := .empty) fun out (name, digest, executable) =>
    putBytes out 1 (putFlag (putBytes (putString .empty 1 name) 2 (putDigest .empty digest)) 4 executable)
  let out := d.directories.foldl (init := out) fun out (name, digest) =>
    putBytes out 2 (putBytes (putString .empty 1 name) 2 (putDigest .empty digest))
  d.symlinks.foldl (init := out) fun out (name, target) =>
    putBytes out 3 (putString (putString .empty 1 name) 2 target)

/-- A `Tree` of encoded directories, the root first and each before those in it. -/
def encodeTree (root : ByteArray) (children : Array ByteArray) : ByteArray :=
  children.foldl (init := putBytes .empty 1 root) (putBytes · 2 ·)

/-- What an action left. -/
structure Outputs where
  files : Array (String × Digest × Bool) := #[]
  /-- With the digest of each one's `Tree`. -/
  directories : Array (String × Digest) := #[]
  symlinks : Array (String × String) := #[]
  exitCode : UInt32 := 0
  /-- `none` if nothing was written there. -/
  stdout : Option Digest := none
  stderr : Option Digest := none

/-- The exit code in an encoded `ActionResult`. -/
def exitCode (result : ByteArray) : Option UInt32 := return (lastVarint (← fields result) 4).toUInt32

/-- An `ActionResult`. -/
def encodeActionResult (o : Outputs) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for (path, digest, executable) in o.files do
    out := putBytes out 2 (putFlag (putBytes (putString .empty 1 path) 2 (putDigest .empty digest)) 4 executable)
  for (path, tree) in o.directories do
    out := putBytes out 3 (putFlag (putBytes (putString .empty 1 path) 3 (putDigest .empty tree)) 4 true)
  for (path, target) in o.symlinks do
    out := putBytes out 12 (putString (putString .empty 1 path) 2 target)
  -- An `int32` that is negative is sent as 64 bits.
  out := putNumber out 4 o.exitCode.toInt32.toInt64.toUInt64
  if let some digest := o.stdout then out := putBytes out 6 (putDigest .empty digest)
  if let some digest := o.stderr then out := putBytes out 8 (putDigest .empty digest)
  return out

/-- A `google.protobuf.Timestamp`, also if it is 1970. -/
private def putTime (out : ByteArray) (number time : UInt64) : ByteArray :=
  putBytes out number (putNumber (putNumber .empty 1 (Metadata.seconds time)) 2 (Metadata.nanos time))

/-- A time that a `Timestamp` field has, or 0 if it is not there. -/
private def timeIn (fs : Fields) (number : UInt64) : Option UInt64 := do
  let some time := submessage fs number | return 0
  let time ← fields time
  return lastVarint time 1 * 1000000000 + lastVarint time 2

/-- An `ExecutedActionMetadata`: the worker's name, and each time in the field that REAPI has for it. -/
def encodeMetadata (ran : Metadata.Ran) : ByteArray :=
  let r := ran.readings
  let out := putTime (putTime (putTime (putString .empty 1 ran.worker) 2 r.queued) 3 r.workerStart) 4 r.workerCompleted
  let out := putTime (putTime (putTime (putTime out 5 r.fetchStart) 6 r.fetchEnd) 7 r.executionStart) 8 r.executionEnd
  putTime (putTime out 9 r.uploadStart) 10 r.uploadEnd

def decodeMetadata (data : ByteArray) : Option Metadata.Ran := do
  let fs ← fields data
  return {
    worker := ← String.fromUTF8? (lastBytes fs 1)
    readings := {
      queued := ← timeIn fs 2, workerStart := ← timeIn fs 3, workerCompleted := ← timeIn fs 4, fetchStart := ← timeIn fs 5
      fetchEnd := ← timeIn fs 6, executionStart := ← timeIn fs 7, executionEnd := ← timeIn fs 8, uploadStart := ← timeIn fs 9
      uploadEnd := ← timeIn fs 10 } }

/-- Whether an encoded `ActionResult` says something of a run by itself: it has an `execution_metadata`, of whatever kind, or
cannot be read. -/
def saysItself (result : ByteArray) : Bool :=
  match fields result with
  | none => true
  | some fs => fs.fields.any (·.number == 9)

/-- An encoded `ActionResult` that says nothing of a run by itself, with what it is to say of its run: its `execution_metadata`. -/
def withMetadata (result : ByteArray) (ran : Metadata.Ran) : ByteArray := putBytes result 9 (encodeMetadata ran)

/-- What an encoded `ActionResult` says of its run. -/
def metadataOf (result : ByteArray) : Option Metadata.Ran := do decodeMetadata (← submessage (← fields result) 9)

private def putAny (out : ByteArray) (number : UInt64) (type : String) (message : ByteArray) : ByteArray :=
  putBytes out number (putNonempty (putString .empty 1 s!"type.googleapis.com/{type}") 2 message)

/-- `blobs/{hash}/{size}`. -/
def blobName (d : Digest) : String :=
  s!"blobs/{(String.fromUTF8? (pushHash .empty d.hash)).getD ""}/{d.size_bytes.toUInt64}"

/-- What an action is answered with. -/
structure Executed where
  /-- An `ActionResult`, or empty. -/
  result : ByteArray := .empty
  cached : Bool := false
  status : rpc_code := RPC_OK
  /-- Why it is not `RPC_OK`. -/
  message : String := ""
  /-- Blobs without which it cannot run. -/
  missing : Array Digest := #[]
deriving Inhabited

/-- An `ExecuteResponse`. Its `status` names each missing blob as REAPI asks: a `PreconditionFailure` with a `Violation` for it, whose
`type` is `MISSING`. -/
def encodeExecuteResponse (e : Executed) : ByteArray :=
  -- Bazel takes one without a result for a server gone wrong if the status is `OK`.
  let out := if e.status == RPC_OK then putBytes .empty 1 e.result else putNonempty .empty 1 e.result
  let out := putFlag out 2 e.cached
  if e.status == RPC_OK then out else
    let status := putString (putNumber .empty 1 e.status.toInt64.toUInt64) 2 e.message
    let status := if e.missing.isEmpty then status else
      putAny status 3 "google.rpc.PreconditionFailure" <| e.missing.foldl (init := .empty) fun out d =>
        putBytes out 1 (putString (putString .empty 1 "MISSING") 2 (blobName d))
    putBytes out 3 status

/-- The number of a stage in REAPI's `ExecutionStage.Value`: `QUEUED` and `EXECUTING`. -/
def stageNumber : Progress.Stage → UInt64
  | .queued => 2
  | .executing => 3

/-- An `Operation` with its name and the stage of its action, by its number, and nothing else yet: so one that is not done. -/
private def operationAt (name : String) (action : Digest) (stage : UInt64) : ByteArray :=
  let metadata := putBytes (putNumber .empty 1 stage) 2 (putDigest .empty action)
  putAny (putString .empty 1 name) 2 "build.bazel.remote.execution.v2.ExecuteOperationMetadata" metadata

/-- The `Operation` that tells how far an action is, before it is done. -/
def encodeProgress (name : String) (action : Digest) (stage : Progress.Stage) : ByteArray :=
  operationAt name action (stageNumber stage)

/-- The `Operation` that an action is answered with, once it is done: its stage is `COMPLETED`, which is 4. -/
def encodeOperation (name : String) (action : Digest) (e : Executed) : ByteArray :=
  putAny (putFlag (operationAt name action 4) 3 true) 5 "build.bazel.remote.execution.v2.ExecuteResponse"
    (encodeExecuteResponse e)

end Messages
