module

public import impl.Grpc

/-! Words that go where people read them, and that someone else wrote in part: a line of the server's log, which has words from
clients and workers, and what a server and a worker say of each other. Whoever wrote them could send any length, and control
characters, such as those that begin an escape sequence. So such text is cut to a length, and has a space for each control
character: those below `U+0020`, `U+007F`, and `U+0080` to `U+009F`. Nothing is done about other characters that a terminal may
make something of, such as those that turn the direction of writing. `spec.claims.Claims` says what is proved of this. -/

@[expose] public section

namespace Plain

/-- The control characters of Unicode: below `U+0020`, `U+007F`, and `U+0080` to `U+009F`. -/
def isControl (c : Char) : Bool := c.val < 0x20 || c.val == 0x7f || (0x80 ≤ c.val && c.val ≤ 0x9f)

def clean (c : Char) : Char := if isControl c then ' ' else c

/-- Text with a space for each control character, and at most `most` characters of it, with three dots for what is left out. -/
def of (most : Nat) (s : String) : String :=
  let chars := s.toList.map clean
  if chars.length ≤ most then String.ofList chars else String.ofList (chars.take most ++ ['.', '.', '.'])

end Plain

namespace Grpc

/-- The most characters of a line of the log, but for three dots. -/
def maxLogged : Nat := 1000

/-- How many bytes a reply brings: in its messages, and of a blob that is sent step by step. -/
def Reply.bytes (reply : Reply) : Nat := reply.messages.foldl (· + ·.size) ((reply.rest.map (·.size)).getD 0)

/-- A line for the log about a call that was answered after so many milliseconds: its name, the number of the status that the client
has, which is `told` if that is there, how many bytes the reply brings, and the time. Then the words of that status, if it has
any. All of it in one line of at most `maxLogged` characters, as `Plain.of` makes it: the words may be a client's. -/
def Reply.logged (reply : Reply) (method : String) (ms : Nat) : String :=
  let status := reply.told.getD reply.status
  Plain.of maxLogged <| s!"{method} {status.code} " ++
    s!"{reply.bytes}B {ms}ms{if status.message.isEmpty then "" else ": " ++ status.message}"

end Grpc
