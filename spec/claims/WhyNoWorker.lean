module

public import CStyle
public import impl.Pool.Steps
public import spec.claims.Lost

/-! What is proved of the words with which a client is told that no worker runs its action: none is there that could, when the action comes
or after it waited, or none has the devices for it. Whoever started the build is to see for which platform to start a worker. So the words
have the platform properties of the action, or that it has none. `Pool.Steps.worded` in `impl.Pool.Steps` has these words, and gives every
other answer as it is.

When each of the three is the answer is in `spec.claims.Actions` (`prop_every_answer_has_a_reason`), with which status in
`spec.claims.Refused` and `spec.claims.Statuses`.

Not proved:

- That `impl.Pool` has each answer told with the properties of the action that it is for: `Pool.run` hands the answer to `worded` with
  `Platform.linesOf` of the properties that a worker has to have, in one line without a choice, on the thread of the call.
  `//impl:pool_test` has a platform without workers and a request that fits nowhere, and reads the words. `spec/tested/Pool.md` says what
  is tested of them (`answers-name-the-platform`).

Not covered: that the words say whether no worker is there or none has the devices, and what to do about it, and that they say nothing
else of the platform. `//impl:pool_test` reads the sentences, and `//tests/e2e:bazel_9_grace_test` and its like for 10 read what Bazel
shows of one. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- The platform properties of an action, each with its name and its value, in the order in which the client has them. They are those that
a worker has to have, without those that the server reads itself, such as `devices`. -/
abbrev platform_properties := Array (String × String)
abbrev platform_property := String × String

/-- Some words, and a number of characters. -/
abbrev told_words := String
abbrev number_of_characters := Nat

namespace WhyNoWorker

/-! ## The words of the properties -/

/-- A property as people read it: its name, `=` and its value, both in quotes as `String.quote` has them. All of them, with a comma and a
space between two. -/
def in_quotes (p : platform_property) : told_words := p.1.quote ++ "=" ++ p.2.quote
def all_in_quotes (properties : platform_properties) : told_words := ", ".intercalate (properties.toList.map in_quotes)

def is_one_of (p : platform_property) (properties : platform_properties) : Bool := properties.contains p
def has_none (properties : platform_properties) : Bool := properties.isEmpty

/-- Whether some words have others in them, in one piece. Whether they have more characters than so many, and the first so many. -/
def has_within (words part : told_words) : Bool := decide (part.toList <:+: words.toList)
def is_longer_than (words : told_words) (count : number_of_characters) : Bool := words.length > count
def first_of (words : told_words) (count : number_of_characters) : told_words := String.ofList (words.toList.take count)

/-- Whether some words have the first of others, at least so many characters of them, and three dots right after that. -/
def has_cut_within (words all : told_words) (least : number_of_characters) : Bool :=
  (List.range (all.length + 1)).any fun n => least ≤ n && has_within words (first_of all n ++ "...")

def WITHOUT_PROPERTIES : told_words := "without platform properties"

/-- So many characters of the properties are repeated at least, if they have as many, and so many do the words have at most. Both are our
choice: the words are for people, and the properties are the client's and may be long. -/
def SHOWN_OF_PROPERTIES : number_of_characters := 200
def MOST_WORDS : number_of_characters := 500

/-- The words of an answer. Whether two answers are the same in all that they have, and whether they are but for their words. -/
def words_of (a : action_answer) : told_words := a.executed.message
def is_same_but_for_words (a b : action_answer) : Bool :=
  a.executed.status == b.executed.status && a.executed.result == b.executed.result && a.executed.cached == b.executed.cached &&
    a.executed.missing == b.executed.missing && a.succeeded == b.succeeded && a.ran == b.ran
def is_same_answer (a b : action_answer) : Bool := is_same_but_for_words a b && words_of a == words_of b

/-! ## What the properties ask of the Lean code -/

/-- Whether an answer says that no worker runs the action, by its status and its words: that none is there that could, to an action that
comes or to one that waited, or that none has the devices for it. -/
def is_about_workers (a : action_answer) : Bool :=
  [Pool.Steps.noWorkers, Pool.Steps.workersWent, Pool.Steps.fitsNowhere].any fun b =>
    a.executed.status == b.executed.status && words_of a == words_of b

/-- What the client is told of an answer, whose action has these properties. -/
def told_to_client (properties : platform_properties) (a : action_answer) : action_answer :=
  Pool.Steps.worded (Platform.linesOf properties) a

end WhyNoWorker

open WhyNoWorker

/-! ## Only the words -/

-- A client is told an answer with its own status and result, and all else that it has but for the words.
--
-- Why: so what other files say of an answer is so of what the client gets.
bool prop_a_client_is_told_an_answer_in_other_words_at_most(platform_properties properties, action_answer answer) {
  return is_same_but_for_words(told_to_client(properties, answer), answer);
}

-- An answer that does not say that no worker runs the action is told in its own words.
--
-- Why: the worker's words say what went wrong, or the server's.
bool prop_answers_that_are_not_about_workers_keep_their_words(platform_properties properties, action_answer answer) {
  return is_about_workers(answer) || words_of(told_to_client(properties, answer)) == words_of(answer);
}

/-! ## The platform of the action -/

-- An answer that says that no worker runs the action has each of its properties, if all of them have at most 200 characters together.
--
-- Why: our choice. They say what kind of worker is missing.
bool prop_an_answer_about_missing_workers_has_each_platform_property(platform_properties properties, platform_property p,
    action_answer answer) {
  if (!is_about_workers(answer) || is_longer_than(all_in_quotes(properties), SHOWN_OF_PROPERTIES)) return true;
  return !is_one_of(p, properties) || has_within(words_of(told_to_client(properties, answer)), in_quotes(p));
}

-- If they have more, such an answer has all of them, or at least the first 200 characters of them and then three dots.
--
-- Why: our choice. The start still says most of what kind of worker is missing, and without the dots one would take it for all.
bool prop_an_answer_about_missing_workers_marks_properties_that_are_cut(platform_properties properties, action_answer answer) {
  told_words all = all_in_quotes(properties);
  if (!is_about_workers(answer) || !is_longer_than(all, SHOWN_OF_PROPERTIES)) return true;
  told_words words = words_of(told_to_client(properties, answer));
  return has_within(words, all) || has_cut_within(words, all, SHOWN_OF_PROPERTIES);
}

-- If the action has no properties, such an answer says that.
--
-- Why: our choice. It waits for a worker without any, and not for any worker.
bool prop_an_answer_about_missing_workers_says_if_there_are_no_properties(platform_properties properties, action_answer answer) {
  if (!is_about_workers(answer) || !has_none(properties)) return true;
  return has_within(words_of(told_to_client(properties, answer)), WITHOUT_PROPERTIES);
}

-- Such an answer has at most 500 characters, however long the properties are.
--
-- Why: our choice. They are for people, and the properties are the client's.
bool prop_an_answer_about_missing_workers_has_at_most_500_characters(platform_properties properties, action_answer answer) {
  return !is_about_workers(answer) || !is_longer_than(words_of(told_to_client(properties, answer)), MOST_WORDS);
}
