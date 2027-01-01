module

public import Init
public import spec.external.grpc.Status

/-! With what an action ends whose run came to nothing for a reason that REAPI gives no status for: the worker could not make its
inputs or start its program, or what it left is more than the server stores. The status is the one that Buildbarn answers with:
`spec.requirements.Execution` says what that is, and where it was read. `impl.Execution`, `impl.Outputs` and `impl.Combine` ask
these rules, and `spec.claims.Statuses` says what is proved of them.

- What a worker cannot do is the action's doing or the worker's own. An action at fault is so each time that it is tried, and is told
  so for good. A worker at fault may do better the next time, or another worker may, and the client may ask again.
- Which of the two it is, is told by what the operating system said when it refused, by the number of its error. A program does not
  start by the action's doing if it is not there or may not be run (`ENOENT`, `EACCES`, `EPERM`), and by the rule also if it is a
  directory or no program (`EISDIR`, `ENOEXEC`), which are Buildbarn's and do not arrive here: to `execve` a directory is
  `EACCES`, and the server starts programs with `execvp`, through Lean's runtime and libuv, which hands a file that is no program
  to `/bin/sh`. An input is not made by the
  action's doing if there is something already where it is to be: only an input root with two entries of one name in a directory has
  that, as each action has a new directory and every input is made once. All else is the worker's doing: no space, no memory, no
  process or file to be had, and also what the operating system gave no number for. Some of it is the action's to mend all the
  same, as in Buildbarn: arguments or a name that are too long (`E2BIG`, `ENAMETOOLONG`), a program below something that is no
  directory (`ENOTDIR`), and links that lead in a circle (`ELOOP`).
- An output that is larger than the server stores is the action's doing too. One for which there is no room now is not. -/

public section

namespace Statuses

/-- Whose doing it is that a run came to nothing. -/
inductive Whose where
  | action
  | worker
deriving DecidableEq, Inhabited

/-- With what the action is answered then. -/
def Whose.status : Whose → rpc_code
  | .action => RPC_INVALID_ARGUMENT
  | .worker => RPC_INTERNAL

/-! The numbers of the errors that tell the two apart, which are `errno`'s on Linux. -/
def EPERM : UInt32 := 1
def ENOENT : UInt32 := 2
def ENOEXEC : UInt32 := 8
def EACCES : UInt32 := 13
def EEXIST : UInt32 := 17
def EISDIR : UInt32 := 21

/-- Whose doing it is that a program did not start, by the number of the error that the operating system gave, if it gave one. -/
def notStarted (said : Option UInt32) : Whose :=
  if said == some ENOENT || said == some EACCES || said == some EPERM || said == some EISDIR || said == some ENOEXEC then .action
  else .worker

/-- Whose doing it is that an input was not made, in the same way. -/
def notMade (said : Option UInt32) : Whose :=
  if said == some EEXIST then .action else .worker

/-- With what an action ends of which something is not stored, an output or what it wrote, by whether that is larger than the
server stores: then it is the action's doing, and else there was no room for it now. -/
def notStored (large : Bool) : rpc_code := if large then RPC_INVALID_ARGUMENT else RPC_RESOURCE_EXHAUSTED

end Statuses
