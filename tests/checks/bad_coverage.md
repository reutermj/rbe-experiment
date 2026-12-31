# A list that the check is to complain of

Five things are wrong here, and `//tests/checks:coverage_fails_test` fails unless the check says just the lines of
`bad_coverage.expected`: a test that is not there, a
target that is no test, a file that is there twice, a file that the server does not have, and `impl/Pool.lean`, which is missing.

| File | Rests on | Where |
|---|---|---|
| impl/Strikes.lean | tested | //impl:no_such_test |
| impl/Nodes.lean | unproved | //impl:Strikes |
| impl/Nodes.lean | unproved | //impl:nodes_test |
| impl/NoSuchFile.lean | test | |
