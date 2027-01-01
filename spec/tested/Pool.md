# Actions and workers, on threads

`impl.Pool` gives the queue of a platform to threads: callers that ask for actions, and the lines of workers that run them. What
it decides is proved (`spec/claims/`). That the threads then do what was decided is tested by `//impl:pool_fuzz_test`
([impl/PoolFuzzTest.lean](../../impl/PoolFuzzTest.lean)).

The test has three machines of two cores each, with three lines each, and four callers. They ask for one or two cores, or for
one to three machines. A line that has finished an action goes away two times in a hundred, and its machine with it, which then
comes back under the same name. One caller in ten leaves before the answer. Each run is 240 actions and then twelve more when no
machine goes away any more, and the test makes four runs. `bazel-bin/impl/pool_fuzz_test 60 100` makes sixty runs of 400.

It checks, of whatever happens:

| Name | Statement | How |
|---|---|---|
| `pool-room` | No worker runs more at once than it has cores. | Each line counts its cores in and out for its machine. |
| `pool-alone` | An action that has a machine to itself runs alone there. | The same count: nothing else is in when it comes, and it takes all. |
| `group-all-or-none` | An action for several machines begins on all of them or on none. | On how many it began, and on how many it was called off, when it is answered. |
| `group-success` | If it is answered as a success, it ran on each machine to its end, and succeeded there. | The successes that the lines counted. |
| `group-stopped` | Once it fails on one machine, it is stopped on the others within 20 ms. | A line that runs it for 40 ms looks at the end when it first failed elsewhere. |
| `pool-answers` | Whoever asks has an answer within twenty seconds, also if a machine went away or they left. | Each caller waits for its answer. |
| `pool-nothing-left` | In the end, when no machine goes away any more, every core and every machine can be had again. | One more action for all three machines, and three for one core each, three times over. |

`//impl:pool_test` ([impl/PoolTest.lean](../../impl/PoolTest.lean)) has these as stories, which are run once each:

| Name | Statement |
|---|---|
| `nodes-wait` | An action for which there are not the machines, nor were of late, is `UNAVAILABLE` at once, and so is one for a platform that never had a worker. One that waits for a machine that went has it if it comes back in time, and is `UNAVAILABLE` once the time for that is over; the next behind it gets the machines that are free as soon as the machine goes. |
| `workers-back` | When the last worker of a platform has gone, an action that it had, one that waited and one that comes after all wait for the next worker. If none comes in the time, a quarter of an hour unless the test says less, they are `UNAVAILABLE` then, and one that comes later is so at once, until a worker comes. It is the same when the only worker that could run them goes and a smaller one stays, which works on meanwhile: after the time, what comes for the large one is `INVALID_ARGUMENT` at once. If the large one is back in time, what waited for it runs. An action that a line of a worker still runs when that worker was lost and forgotten is `UNAVAILABLE` at once when the line fails. |
| `lost-workers` | An action whose worker went away three times is `FAILED_PRECONDITION`. Nothing is remembered of it: when it is asked for once more, it runs. An action for several machines that loses one is `UNAVAILABLE`, four times over, and runs when it is asked for again and the machines stay. |
| `answers-name-the-platform` | Whoever is told that no worker is there that could run their action, or that none has the devices for it, reads the platform properties of that action, each with its name and value in quotes, in the action's order, and no property that the server reads itself. Of long properties only a part is repeated, and neither of these answers has more than 500 characters or a second line. |
| `shared-setups` | An action with `affinity` or `persistentWorkerKey` runs on a worker that has neither, and the line that takes it has what the action says of its key, also if it is for a machine of its own. Its other properties are still the worker's to have. |

Shown to fail when the code is wrong: with an action that asks for one core of each of its machines and not for all,
`pool-alone` fails at once, and with nobody told to stop, `group-stopped` does. `nodes-wait` fails if an action is let in
without its machines, if nobody gives up when the time is over, if machines are not given to the next when a machine goes, and
if a machine that went is forgotten at once. `lost-workers` fails if the action is `INTERNAL` after three workers, if it is
refused when it is asked for once more after that, and if an action for several machines is refused once three machines went
away under it. `workers-back` fails if an action that comes does not count the workers that went, if a worker that goes is not
remembered, if nobody is told when the time is over, if the time is never over, if no thread looks whether it is, and if an
action whose line fails waits again without asking whether a worker could run it. `shared-setups` fails if a worker has to
have either property, and if what an action says is not handed on to the line. `answers-name-the-platform` fails if an answer is
told as the steps gave it, without the properties.

`//tests/e2e:bazel_9_lost_workers_test`, and its like for Bazel 10
([tests/e2e/LostWorkersTest.lean](../../tests/e2e/LostWorkersTest.lean)), has what Bazel makes of `lost-workers`: three workers
of four are killed while they run one action, and the build fails with the server's message, though a worker is left that would
run the action if Bazel asked again. It fails if the answer is `INTERNAL`: Bazel asks again then, and the build succeeds.

No test with Bazel has the wait: the time is a quarter of an hour in the server, which has no option to set it, and a test may
not take that long. The status that Bazel gets is the one that it had for a platform without workers before, and the pool test
sets the time itself.

Not checked here: that a line that is woken looks again, other than by the answers coming; what the commands themselves do,
which `//impl:execution_test` has; and workers over a connection, which `//impl:workers_test` has with threads of the test, and
`//tests/e2e` with other processes and Bazel. No test has workers on other hosts: the server refuses any address that is not of
this machine.
