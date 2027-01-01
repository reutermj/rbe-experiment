# What a result says of its run

A result says which worker ran the action, and when: REAPI's `ExecutedActionMetadata`. What is made of the clocks' readings and
of what a worker calls itself is proved ([spec/claims/Metadata.lean](../claims/Metadata.lean)), and so is which machine is named
for an action on several ([spec/claims/Combine.lean](../claims/Combine.lean)). That the clocks are read at the right moments, and
that what was read and said reaches the result, its worker's connection and the cache between, is tested:
`//impl:execution_test` ([impl/ExecutionTest.lean](../../impl/ExecutionTest.lean)) with a worker in the server's process,
`//impl:workers_test` ([impl/WorkersTest.lean](../../impl/WorkersTest.lean)) with workers on connections, and
`//impl:combine_test` ([impl/CombineTest.lean](../../impl/CombineTest.lean)).

| Name | Statement | How |
|---|---|---|
| `metadata-times` | The result of an action whose command exited or was stopped has nine times that lie between what the clock said before the call and after it, in order. The two of the command are as far apart as the command took, and getting the inputs and storing the outputs took time too. A command that was stopped and wrote nothing has a result that says when it ran and nothing else, and the response has that result. An action that did not come to run has no result. | A command that sleeps 0.3 s, one that exits with 3, one that is stopped after 1 s with a line written and one with none, one with 8 MB to get and 16 MB to store, and a program that is not there. |
| `metadata-worker` | The result names the worker that ran the action. | The worker in the server's process has a name, and so has one that connects, which runs a command. Of workers that the test plays, each says its own name with the result of the action that it took. |
| `metadata-said` | What a worker says of its run on its connection is what the result has, once `Metadata.made` was asked: times that go back are put in order; those of a worker whose clock is behind the server's are as it said them, after a first one that is its own; a name of 255 bytes is as it is, and one of 256 is not, nor one with an escape in it. If a worker says nothing of its run, the result does not either. An error that left nothing has what its worker tells of a run, and that alone. | Workers that the test plays say such times and names, or nothing, or an error with a run. |
| `metadata-once` | A result says it once, and never in a worker's own words. A worker whose result has an `execution_metadata`, whatever is in it and whatever the worker tells beside it, is taken for gone: its connection ends, and the next worker has the action, whose result has one. So is a worker that tells of its run what does not decode. Whatever else runs actions for the server and hands it such a result, the answer is `INTERNAL` without a result, and nothing is cached. | Workers that the test plays send a name of 300 bytes in the result alone, a time that no `Timestamp` may have there with and without a run told beside it, a number in that field, and a byte that is no message; another one then answers, and the fields of the result are counted. An executor whose actions come back with such a result, twice. |
| `metadata-cached` | What is answered from the cache says of the run what the answer said when the action ran. | The same action twice. |
| `metadata-message` | The message has the name and each time in the field that REAPI has for it, with seconds and nanoseconds apart, and decoding gives them back, also next to the other fields of a result. | An example with nine different times, the largest and 0 among them, read field by field. |
| `metadata-joined` | The result of an action on several machines has the worker and the times of one of them: of the first, or of the one whose error it ends with. | Two and three results that name different workers, and one alone. |

With Bazel, `//tests/e2e:bazel_9_execution_test`, `bazel_9_workers_test` and `bazel_9_nodes_test`, and their like for Bazel 10,
read what Bazel writes with `--execution_log_json_file`. Bazel takes how long a command ran from the result only if that names a
worker, and leaves a time of nothing out, so a time that is there shows both. An action that sleeps two seconds ran for at least
two, and began in this century; from the cache, in a build that knows nothing of the first, it began at the same time. Twelve such
actions on workers that connect ran for at least two seconds each, also those that ran again after their worker was killed. An
action on two machines began in this century.

Shown to fail when the code is wrong: if the server does not put what was said into the result, all of these fail but
`metadata-joined`, and all six tests with Bazel. If what is stored is the result without it, `metadata-cached` fails, and with
Bazel the time from the cache is another. If a worker does not send it, `metadata-worker` fails for the one that connects, and
Bazel has no times for the twelve actions. If the result of several machines takes it from another machine than the rules
name, `metadata-joined` fails, and from none, the test with Bazel on two machines. If the clock is not read when the command
ends, when the inputs are there, or when the outputs are stored, `metadata-times` fails. If two times change their fields, in the
encoder alone or in the decoder too, `metadata-times` or `metadata-message` does. If the worker's times are put after the
server's, `metadata-said` fails. `metadata-once` fails if what does not decode counts as nothing said, if a worker's result is
not looked at for what it says itself, with the worker on a connection and without, and if that is looked for only where a
worker tells of a run.

Each of these is a story that is run once, with one order of events. Not checked here: that a clock which is set back while an
action runs is read as it is, which the rules are proved for and no test does to the machine that it runs on; the readings
that are taken right after another, which no test can tell from it: when the worker took the action and began with the inputs,
when it started the command, when it began to store, and when it was done; that a worker without `--node` has the name of its
host, which the tests with Bazel run and Bazel shows nowhere; and how long an action waited for a worker, which Bazel leaves out
where it is less than a millisecond.
