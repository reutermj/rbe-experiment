module

public import CStyle
public import impl.Plain

/-! What is proved of words that others wrote, where people read them: a line of the server's log has words of clients and of workers in it,
and a server and a worker write what the other said of why it is not taken. `Plain.of` in `impl.Plain` makes such text fit to print: so much
of it, in one line, without control characters. And `Grpc.Reply.logged` makes the line of the log about one call.

Not proved:

- That `impl.Main` writes each line of the log as `Grpc.Reply.logged` gives it, and that `impl.Workers` hands what it sends and prints of a
  refusal to `Plain.of`: those are single calls in code with sockets and threads.

Not covered:

- Other characters that a terminal may make something of, such as those that turn the direction of writing: they stay. So do `U+2028` and
  `U+2029`, at which some viewers begin a new line.
- That a line of the log has nothing else between the time and the words of the status. The example at the end has nothing that matters. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- Some text, one character of it, and how many characters. -/
abbrev text_to_print := String
abbrev printed_character := Char
abbrev character_count := Nat

/-- What a call was answered with, and how many milliseconds that took. -/
abbrev reply_to_log := Grpc.Reply
abbrev milliseconds_taken := Nat

namespace Plain

/-! ## The words of the properties -/

/-- Whether a character is a control character of Unicode: below `U+0020`, `U+007F`, or `U+0080` to `U+009F`. Line breaks are some of them,
and so is what begins an escape sequence. -/
def is_control_character (c : printed_character) : Bool := c.toNat < 0x20 || c.toNat == 0x7f || (0x80 ≤ c.toNat && c.toNat ≤ 0x9f)
def has_control_character (t : text_to_print) : Bool := t.toList.any is_control_character

def SPACE : printed_character := ' '

/-- Whether text has a character at place `i`, counted from 0, and whether that is one of the first so many places. -/
def has_at (t : text_to_print) (i : character_count) (c : printed_character) : Bool := t.toList[i]? == some c
def is_among_first (i count : character_count) : Bool := i < count

/-- Whether text has more characters than so many. Whether it has at most so many and `more`. -/
def is_longer_than (t : text_to_print) (count : character_count) : Bool := t.length > count
def has_at_most_and (t : text_to_print) (count more : character_count) : Bool := t.length ≤ count + more

def has_same_length (a b : text_to_print) : Bool := a.length == b.length
def is_same_text (a b : text_to_print) : Bool := a == b
def begins_with (t beginning : text_to_print) : Bool := beginning.toList.isPrefixOf t.toList
def ends_with (t ending : text_to_print) : Bool := ending.toList.isSuffixOf t.toList

/-- The status that the client has: the one that a message tells, if the reply has such a one, and else the status of the call. -/
def status_for_client (reply : reply_to_log) : Grpc.Status := match reply.told with
  | some told => told
  | none => reply.status

/-- How many bytes a reply brings: in its messages, and of a blob that is sent step by step. -/
def bytes_of_reply (reply : reply_to_log) : Nat := (reply.messages.toList.map (·.size)).sum + (reply.rest.map (·.size)).getD 0

/-- The name of a call, the number of that status, the bytes and the time, as in `Execute 0 1310B 52ms`. Then the words of that status after
a colon and a space, or nothing if it has none. -/
def name_status_bytes_and_time (method : text_to_print) (reply : reply_to_log) (ms : milliseconds_taken) : text_to_print :=
  method ++ " " ++ toString (status_for_client reply).code ++ " " ++ toString (bytes_of_reply reply) ++ "B " ++ toString ms ++ "ms"
def words_of_status (reply : reply_to_log) : text_to_print :=
  if (status_for_client reply).message.isEmpty then "" else ": " ++ (status_for_client reply).message

/-! ## What the properties ask of the Lean code -/

/-- What is made of text, of which `most` characters may stay. The line of the log about a call. -/
def plain_text (t : text_to_print) (most : character_count) : text_to_print := of most t
def log_line (reply : reply_to_log) (method : text_to_print) (ms : milliseconds_taken) : text_to_print := reply.logged method ms

/-- What is at the end of text that was cut. -/
def THREE_DOTS : text_to_print := "..."

/-- For examples: two lines, and one. An action for which no worker is there, as `Execute` answers it: the call is `OK`, and a message tells
the status. Then how its line ends. -/
def two_lines : text_to_print := "no\nworker"
def one_line : text_to_print := "no worker"
def Execute : text_to_print := "Execute"
def without_a_worker : reply_to_log :=
  { status := Grpc.ok, told := some { code := RPC_UNAVAILABLE, message := "no worker\nis there" } }
def end_without_a_worker : text_to_print := ": no worker is there"

end Plain

open Plain

/-! ## Any text -/

-- Plain text has at most `most` characters and three more, whatever it was made of.
--
-- Why: our choice. Others can send text of any length.
bool prop_plain_text_is_short(text_to_print t, character_count most) {
  return has_at_most_and(plain_text(t, most), most, 3);
}

-- Plain text has no control character. So it is one line, and has no escape sequence.
--
-- Why: our choice. Nobody can write lines of their own into the log, or have a terminal do something.
bool prop_plain_text_has_no_control_character(text_to_print t, character_count most) {
  return !has_control_character(plain_text(t, most));
}

-- Each of the first `most` characters that is no control character stays in its place. `i` is any place, and `c` what is there.
--
-- Why: whoever reads it is to see what was said.
bool prop_plain_text_keeps_what_is_plain(text_to_print t, character_count most, character_count i, printed_character c) {
  if (!is_among_first(i, most) || !has_at(t, i, c)) return true;
  return is_control_character(c) || has_at(plain_text(t, most), i, c);
}

-- In the place of each control character among the first `most` is a space.
--
-- Why: our choice, and the README says it. Words on two lines stay two words.
bool prop_plain_text_has_a_space_for_each_control_character(
    text_to_print t, character_count most, character_count i, printed_character c) {
  if (!is_among_first(i, most) || !has_at(t, i, c)) return true;
  return !is_control_character(c) || has_at(plain_text(t, most), i, SPACE);
}

-- Nothing is added to text that is short enough, and nothing left out: it has as many characters afterwards. So if it has no control
-- character either, it is left as it is.
--
-- Why: most text is so, and whoever reads it is to see all of it, and nothing that nobody said.
bool prop_plain_text_is_as_long_as_short_text(text_to_print t, character_count most) {
  return is_longer_than(t, most) || has_same_length(plain_text(t, most), t);
}

-- Text that is too long is seen to be cut: three dots come after its first `most` characters, or after some more of it.
--
-- Why: or else a reader takes the part for the whole.
bool prop_a_cut_is_marked(text_to_print t, character_count most) {
  if (!is_longer_than(t, most)) return true;
  return is_longer_than(plain_text(t, most), most) && ends_with(plain_text(t, most), THREE_DOTS);
}

bool witness_two_lines_become_one(void) {
  return is_same_text(plain_text(two_lines, 9), one_line) && is_longer_than(plain_text(two_lines, 8), 8);
}

/-! ## A line of the log -/

/-- The characters that a line of the log has before it is cut, as the README says. -/
def MAX_LOGGED_CHARACTERS : character_count := 1000

-- A line of the log has at most 1000 characters, and three more if it is cut.
--
-- Why: the words in it may be a client's.
bool prop_a_line_of_the_log_is_short(reply_to_log reply, text_to_print method, milliseconds_taken ms) {
  text_to_print line = log_line(reply, method, ms);
  return has_at_most_and(line, MAX_LOGGED_CHARACTERS, 3);
}

-- A line of the log that is cut ends with three dots.
--
-- Why: or else a reader takes the part for the whole.
bool prop_a_line_of_the_log_that_is_cut_is_marked(reply_to_log reply, text_to_print method, milliseconds_taken ms) {
  text_to_print line = log_line(reply, method, ms);
  return !is_longer_than(line, MAX_LOGGED_CHARACTERS) || ends_with(line, THREE_DOTS);
}

-- A line of the log has no control character.
--
-- Why: each call has one line, and no client can write others into the log.
bool prop_a_line_of_the_log_has_no_control_character(reply_to_log reply, text_to_print method, milliseconds_taken ms) {
  return !has_control_character(log_line(reply, method, ms));
}

-- It begins with the name of the call, the number of the status that the client has, the bytes of the answer and the time, made plain.
--
-- Why: the README says so. `Execute` is answered with `OK` whatever comes of the action, and a message tells how that went. That is what
-- somebody looks for who wants to know what went wrong.
--
-- Not covered: a name that takes the whole line. No call has such a name.
bool prop_a_line_of_the_log_begins_with_the_call_and_how_it_went(reply_to_log reply, text_to_print method, milliseconds_taken ms) {
  text_to_print beginning = name_status_bytes_and_time(method, reply, ms);
  if (is_longer_than(beginning, MAX_LOGGED_CHARACTERS)) return true;
  return begins_with(log_line(reply, method, ms), plain_text(beginning, MAX_LOGGED_CHARACTERS));
}

-- If it is not cut, it ends with the words of that status, if it has any, made plain.
--
-- Why: the README says so. They are what says why a call failed.
bool prop_a_line_of_the_log_ends_with_the_words_of_the_status(reply_to_log reply, text_to_print method, milliseconds_taken ms) {
  text_to_print line = log_line(reply, method, ms);
  if (is_longer_than(line, MAX_LOGGED_CHARACTERS)) return true;
  return ends_with(line, plain_text(words_of_status(reply), MAX_LOGGED_CHARACTERS));
}

-- The line of an action for which no worker is there is not cut, and ends with why it did not run, on one line. This
-- is no witness, as Lean's kernel does not write numbers as digits. It is proved like the other properties.
bool prop_a_line_of_the_log_has_all_of_short_words(void) {
  text_to_print line = log_line(without_a_worker, Execute, 52);
  return !is_longer_than(line, MAX_LOGGED_CHARACTERS) && ends_with(line, end_without_a_worker);
}
