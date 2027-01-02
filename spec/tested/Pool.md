# Actions and workers, on threads

`impl.Pool` gives the queue of a platform to threads: callers that ask for actions, and the lines of workers that run them. What
it decides is proved (`spec/claims/`). That the threads then do what was decided is tested by `//impl:pool_fuzz_test`
([impl/PoolFuzzTest.lean](../../impl/PoolFuzzTest.lean)).

The test has three machines of two cores each, with three lines each, and four callers. They ask for one or two cores, or for
one to three machines, now and then for three in one place, which there are not. Three in ten of the actions for machines fail
on one of their machines, which the test chooses. A line that has finished an action goes away two times in a hundred, and its
machine with it, which then comes back under the same name once its lines have ended. One caller in ten leaves before the
answer. Each run is 240 actions, and then seven more when no machine goes away any more, and the test makes four runs. It prints
how many actions of each kind came to what. `bazel-bin/impl/pool_fuzz_test 60 100` makes sixty runs of 400.

It checks, of whatever happens:

| Name | Statement | How |
|---|---|---|
| `pool-room` | No worker runs more at once than it has cores. | Each line counts its cores in and out for its machine. |
| `pool-alone` | An action that has a machine to itself runs alone there. | The same count: nothing else is in when it comes, and it takes all. |
| `group-all-or-none` | An action for several machines begins on all of them or on none. | On how many it began, and on how many it was called off, when it is answered. |
| `group-success` | If it is answered as a success, it ran on each machine to its end, and succeeded there. | The successes that the lines counted. |
| `group-stopped` | Once it fails on one machine, it is stopped on the others within a second. | Where it does not fail it goes on until it is stopped, for five seconds at most, and notes when that was. Where it fails, the time is noted once the pool has heard. |
| `pool-answers` | Whoever asks has an answer within twenty seconds, also if a machine went away or they left. | Each caller waits for its answer. |
| `pool-reasons` | Whoever asks and stays is told of an error only for a reason. `UNAVAILABLE`, for cores: no machine was there at some time since they asked. `FAILED_PRECONDITION` in the words for a platform without workers: the same, for cores and for machines. `UNAVAILABLE`, for machines: a machine was away when they asked, or one went before the answer, or there are not the machines that they ask for. `FAILED_PRECONDITION` in other words: it is for cores, and three lines went away while they had this action. It names no blob. No other status but `OK` here, where nothing asks for what no worker has, and no limit is reached. An action for machines is answered as a failure only if it failed on one. | The test chooses where an action fails, and counts each line that goes, and for which action, before the pool hears of it. What the machines said is put together in the order of `spec/claims/Combine/Rules.lean`, by the test: so a failure on one machine is what the action ends with, and not that the others were stopped. |
| `pool-nothing-left` | In the end, when no machine goes away any more, each that went is back under its name, and every machine and every core can be had again. | A machine comes again once its lines have ended, and has to be let in. Then one more action for all three machines, which has to succeed, and six for one core each, which have to run all at one time. |

`//impl:pool_test` ([impl/PoolTest.lean](../../impl/PoolTest.lean)) has these as stories, which are run once each:

| Name | Statement |
|---|---|
| `nodes-wait` | An action for which there are not the machines, nor were of late, is `UNAVAILABLE` at once, and stays so, however long the pool has been there, if the platform has a machine. One for a platform that never had a worker, or that has no machine at all if it asks for machines, is answered at once too: with `UNAVAILABLE` while the pool has not been there for as long as it remembers a worker, and with `FAILED_PRECONDITION` after that, in the same words. One that waits for a machine that went has it if it comes back in time, and is `UNAVAILABLE` once the time for that is over, or at once when 400 other machines went since, so that it is remembered no more; that its worker comes back too late and is refused does not end the wait, unless as many others are remembered by then as may be, or the time is looked at just while it is being refused and it says another place; the next behind it gets the machines that are free as soon as the machine goes. |
| `workers-back` | When the last worker of a platform has gone, an action that it had, one that waited and one that comes after all wait for the next worker. If none comes in the time, a quarter of an hour unless the test says less, they are `UNAVAILABLE` then, and one that comes later is `FAILED_PRECONDITION` at once, in the same words, until a worker comes. It is the same when the only worker that could run them goes and a smaller one stays, which works on meanwhile: after the time, what comes for the large one is `INVALID_ARGUMENT` at once. If the large one is back in time, what waited for it runs. An action that a line of a worker still runs when that worker was lost and forgotten is `UNAVAILABLE` at once when the line fails. |
| `lost-workers` | An action whose worker went away three times is `FAILED_PRECONDITION`. Nothing is remembered of it: when it is asked for once more, it runs. An action for several machines that loses one is `UNAVAILABLE`, four times over, and runs when it is asked for again and the machines stay. |
| `answers-name-the-platform` | Whoever is told that no worker is there that could run their action, or that none has the devices for it, reads the platform properties of that action, each with its name and value in quotes, in the action's order, and no property that the server reads itself. Of long properties only a part is repeated, and neither of these answers has more than 500 characters or a second line. |
| `shared-setups` | An action with `affinity` or `persistentWorkerKey` runs on a worker that has neither, and the line that takes it has what the action says of its key, also if it is for a machine of its own. Its other properties are still the worker's to have. The queue has what it says as well: an action that says `exclusive` with another key than one that runs goes to another worker, though the first has room. |

The pool stops an action that failed on one machine within a few milliseconds on the others. `group-stopped` says a second, as
the threads of the test are late by more than that now and then, by 19 ms in a hundred runs on a machine with little else to do:
a limit near what the pool needs would fail without a fault, and no client could tell it from this one.

What `pool-reasons` does not see, so that these wrong pools pass: one that refuses an action for machines because some machine
was away when it was asked for, or went since, also a machine that the action did not have or need, which is about one action
in five here; and one that tells an action for cores that no worker is there though one that went is still remembered, when
all three machines were away at one time. `workers-back` has that wait as a story.

Shown to fail when the code is wrong: with an action that asks for one core of each of its machines and not for all,
`pool-alone` fails at once. `pool-room` fails if each line of a worker counts as a worker with its cores. `group-all-or-none`
fails if the first machine begins without the others. `group-success` fails if what fails on a machine is passed on as a
success. `group-stopped` fails with nobody told to stop, and if they are told a second and a half late. `pool-answers` fails
if an answer is dropped now and then, and if a core stays taken now and then. `pool-reasons` fails if actions for two or more
machines are refused for want of machines, if an action for a core is told that nobody waits for it, or that no worker is
there when its own went and others stay, if what succeeds on a machine is passed on as a failure, if the success of an action
for machines is lost on the way to whoever asked, if an action is stopped on all its machines as it begins, and if an action
is given up when its worker went once. `pool-nothing-left` fails if the name of a machine that went stays taken, if a machine
that went is not among the machines when it is back, and if a core stays taken now and then. `nodes-wait` fails if an action
is let in without its machines, if nobody gives up when the time is over, if machines are not given to the next when a machine
goes, if a machine that went is forgotten at once, if one that waits for a machine is not told when that is forgotten
early, and if a machine is forgotten as its worker comes back and is refused. `lost-workers` fails if the action is
`INTERNAL` after three workers, if it is refused when it is asked for once more after that, and if an action for several
machines is refused once three machines went away under it. `workers-back` fails if an action that comes does not count the
workers that went, if a worker that goes is not remembered, if nobody is told when the time is over, if the time is never
over, if no thread looks whether it is, and if an action whose line fails waits again without asking whether a worker could
run it. `shared-setups` fails if a worker has to have either property, if what an action says is not handed on to the line,
and if the queue is not told that a key is `exclusive`. `answers-name-the-platform` fails if an answer is told as the steps
gave it, without the properties.

`//tests/e2e:bazel_9_lost_workers_test`, and its like for Bazel 10
([tests/e2e/LostWorkersTest.lean](../../tests/e2e/LostWorkersTest.lean)), has what Bazel makes of `lost-workers`: three workers
of four are killed while they run one action, and the build fails with the server's message, though a worker is left that would
run the action if Bazel asked again. It fails if the answer is `INTERNAL`: Bazel asks again then, and the build succeeds.

`//impl:execution_test` ([impl/ExecutionTest.lean](../../impl/ExecutionTest.lean)) has these as stories, with a worker that runs
commands and makes files:

| Name | Statement |
|---|---|
| `given-up-for-good` | An action is `INVALID_ARGUMENT`, and has no result, if its program is not there, may not be run or is a directory, if two of its inputs have one name, if its command writes more than 64 MiB to its output, and if an output is larger than a blob may be, which is then not read. So it is if the action has more than 16 KiB or its command more than 16 MiB, or a directory of its inputs more than 128 MiB, by the size in the digest, also if that is not stored: with a byte less it is looked for. An action for a platform that no worker has is `UNAVAILABLE` here, where the server is new, names no blob and has no result. A file that may be run and is a text, and no program, is run by the shell. |
| `given-up-for-now` | An action is `INTERNAL`, and has no result, if the operating system refuses to start its program or to make an input for another reason: the stories have arguments that are too long for any program, and a name that is too long for a file. One for whose output there is no room is `RESOURCE_EXHAUSTED`. |

`given-up-for-good` fails if a command that writes too much is `RESOURCE_EXHAUSTED`, and if an output that is too large is. It
also fails if an action, a command or an input directory that is too large is looked for.
`nodes-wait` fails if a platform that never had a worker is answered without regard to how long the pool has been there, either
way. `given-up-for-now` fails if a program that does not
start, or an input that is not made, is `INVALID_ARGUMENT` whatever the operating system said. The output that is too large and
the one without room are made up, as a file of that size takes long to write: the story asks what stores outputs, with files
that it describes. No story has a disk that is full, a worker that can make no process, or a command whose output never ends,
for which the server waits a minute.

`//tests/e2e:bazel_9_statuses_test`, and its like for Bazel 10
([tests/e2e/StatusesTest.lean](../../tests/e2e/StatusesTest.lean)), has what Bazel makes of two answers. A command that writes
too much is asked for once, by the server's log, and Bazel shows the server's words: it fails if the answer is one that Bazel
asks again after. An action for a platform without workers, while the server is new, is asked for six times, and Bazel ends the
build, which has `--keep_going`, before another action of it is done that takes half a minute: it fails if the answer is
`FAILED_PRECONDITION` then.

`//tests/e2e:bazel_9_grace_test`, and its like for Bazel 10 ([tests/e2e/GraceTest.lean](../../tests/e2e/GraceTest.lean)), has servers
that are told with `--grace` how long to wait:

- For no time. An action for a platform without workers is asked for once, right after the server started, and is
  `FAILED_PRECONDITION`. The rest of the build, which has `--keep_going`, goes on to its end.
- For 5 seconds. The only worker is killed while it runs an action, and none comes. The action is `UNAVAILABLE`, by the server's log
  not before 5 seconds were over. Bazel asks again, is told `FAILED_PRECONDITION`, and the build fails with the server's words.
- For an hour. The only worker is killed while it runs an action, another one comes, and the build succeeds: Bazel asked once.

Nothing has to happen within the time that `--grace` says. Each wait of the test ends after a minute, so only a machine that is slower
than that fails it.

Not checked here: that a line that is woken looks again, other than by the answers coming; what the commands themselves do,
which `//impl:execution_test` has; and workers over a connection, which `//impl:workers_test` has with threads of the test, and
`//tests/e2e` with other processes and Bazel. No test has workers on other hosts: the server refuses any address that is not of
this machine.
