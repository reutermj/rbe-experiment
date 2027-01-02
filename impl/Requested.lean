module

public import impl.ExecutionMessages

/-! Two of the messages that `Execute` reads whole from the storage before an action runs: the action that a client names, and the command
that the action names. A client may store a blob of 1 GiB and name it as either. So each has a limit, and whether a message is within it is
told by the size in its digest, before anything is read. The storage sees to it that a blob has that size.

`m` is what reading a blob takes, `IO` in the server. `spec.claims.Requested` says what is proved of this. -/

@[expose] public section

namespace Execution

/-- The most bytes of an encoded `Action`: without its command, it has little but platform properties. -/
def maxAction : Int64 := 16384

/-- The most bytes of an encoded `Command`, which has the arguments, the environment and the paths of all outputs. -/
def maxCommand : Int64 := 16777216

/-- The answer to an action that cannot run without these blobs. -/
def missing (digests : Array Digest) : Messages.Executed :=
  { status := RPC_FAILED_PRECONDITION, message := "blobs are missing", missing := digests }

/-- The message with a digest, still encoded, or with what the action is refused: `why` says so if the size in the digest is not between 0
and `most` bytes. -/
@[specialize] def readMessage {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (most : Int64) (why : String)
    (d : Digest) : m (Except Messages.Executed ByteArray) := do
  if d.size_bytes < 0 || d.size_bytes > most then return .error { status := RPC_INVALID_ARGUMENT, message := why }
  match ← blob? d with
  | some data => return .ok data
  | none => return .error (missing #[d])

@[specialize] def readAction {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) :
    Digest → m (Except Messages.Executed ByteArray) :=
  readMessage blob? maxAction
    s!"the size of the action, by its digest, is not between 0 and {maxAction} bytes. If it is larger, give it fewer or shorter \
      exec_properties, which are most of it"

@[specialize] def readCommand {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) :
    Digest → m (Except Messages.Executed ByteArray) :=
  readMessage blob? maxCommand
    s!"the size of the command, by its digest, is not between 0 and {maxCommand} bytes. If it is larger, shorten its arguments, its \
      environment or the paths of its outputs"

end Execution
