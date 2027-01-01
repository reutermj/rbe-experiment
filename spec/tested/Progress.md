# What a client is told before the answer

While an action has no answer, whoever asked is told how far it is: REAPI's `QUEUED` and `EXECUTING`. What is told, and when, is
proved ([spec/claims/Progress.lean](../claims/Progress.lean)). That the queue's threads say how far an action is, that each step
is taken with a lock, and that the connection sends what is to be told before the answer and nothing after it, is tested by
`//impl:progress_test` ([impl/ProgressTest.lean](../../impl/ProgressTest.lean)). The test plays a client on a connection, whose
frames it reads, and the workers. Each of these is a story that is run once:

| Name | Statement | How |
|---|---|---|
| `progress-stages` | A client whose action waits for a line and then runs is told that it waits, then that it runs, once a line has taken the action and not before, and then the answer. The connection's thread is woken when the action runs. The answer is the last message and the only one that is done; all have one name; the headers of the response come once before the first message, and its end after the last. | One worker, whose line takes the action after a tenth of a second in which nothing more comes, and finishes it after another. The test counts how often the connection is woken, and does not look before it was. |
| `progress-alone` | An answer from the cache is the one message of the call, and so is a refusal: of the queue, and for an action that is not there. | The same action again, one for a device that no worker has, and a digest of nothing stored. |
| `progress-late` | A client that was sent nothing while its action waited is told that it runs, and not that it waited. When the worker goes and another has the action, it is not told again. | The connection's thread of the test looks only once a line has the action. That line fails, and a second worker takes the action. |
| `progress-left` | A client that gives the call up is sent nothing more, though a line takes its action after that. Nor has the call anything to send once whoever asked has left, or once the answer is there, whatever the queue said before. | A reset of the stream; and the call without a connection, asked what there is to send after it was abandoned, and after its reply was made without anyone looking while the action ran. |
| `progress-machines` | An action for two machines is said to wait when it waits for them, and to run once both have it, not when the first has. | Two machines, whose lines take it a tenth of a second apart. |
| `progress-order` | Whatever the queue says and in which order, no stage is told twice, and none after a later one. | An executor of the test says that the action runs, then that it waits, that it runs and that it waits. |
| `progress-error` | A call that ends with an error after a message has the error as the end of the response that the message began: its status, and no second `:status`. | A service of the test, with one message and then `RESOURCE_EXHAUSTED`. The test decodes the last headers. |

With Bazel, `//tests/e2e:bazel_9_progress_test` and its like for Bazel 10
([tests/e2e/ProgressTest.lean](../../tests/e2e/ProgressTest.lean)): a server that runs one action at a time, and three actions
of two seconds each. Bazel's progress lines, without `--curses`, say how many actions there are and how many run, and for how
long the first has: some line has one that has run for a second or more while others wait, and none has three that run. Bazel's
log of what it ran and its build events do not have this: they say what came of an action. The server's log has one line for
each call.

Shown to fail when the code is wrong: if a line that takes an action does not say so, `progress-stages` fails, and both tests
with Bazel, in which every action then waits until it is done; if the machines that begin are not heard, `progress-machines`. If
an action is said to run when it arrives, `progress-stages` fails, and both tests with Bazel, which then show three as running;
if it is said to run when its first machine has it, `progress-machines`. If nobody hears that an action waits,
`progress-stages` fails. If the rules tell whatever was heard last, `progress-order` fails, and if they tell something once it is
over, or the call does not say that the answer is there, `progress-left`. If the connection's thread is not woken when
something was heard, `progress-stages` fails, and if an error after a message has the first headers again, `progress-error`. If
an action that waits for machines is not said to wait, `progress-machines` fails.

Not checked here: that an action which is refused is never said to wait, which is proved of the queue's steps, and which a test
would see only if the connection looked in the moment between the two; that the lock is held for each step, other than by the
answers being as they should; more than one order of events for each story; and what Bazel does when a connection breaks after it
was told of an operation, which `spec/external/bazel/Execution.lean` has from its source: it asks with `WaitExecution`, and
then again with `Execute`, so that it has one try fewer left than before. No test breaks a connection. With Bazel, every other
call keeps the connection's thread awake, so the tests with Bazel would pass without the wake.
