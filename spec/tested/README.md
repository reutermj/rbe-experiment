# What is tested

Statements about the server that are not proved, because they are about threads, files or processes, but that a test checks
against the real code. Each says what is so, which test checks it, and how.

A test samples. It runs the code many times, with events in random order and with workers and callers that go away, and checks
the statement of what happened each time. It says nothing of the runs that it did not make. So a statement here is weaker than
one in `spec/claims/`, and stronger than one in `spec/assumptions/`, which nobody checks.

A statement comes here from [NOT_PROVED.md](../NOT_PROVED.md), and leaves if it is proved.
