# A list that the check is to complain of

Eleven things are wrong here, and `//tests/checks:coverage_fails_test` fails unless the check says just the lines of
`bad_coverage.expected`: a test that is not there, a target that is no test, a file that is there twice, a file that the server does
not have, a file proved in part that names no claims, one that names no test, a directory and a path that leads out of `spec/claims/`
in the place of a file of claims, `impl/Pool.lean`, which is missing, `impl/Hex.lean`, which `bad_checks.txt` does not have
among the modules that are checked for missing proofs, but in a comment, and `impl/Socket.lean`, which is called a test.

| File | Rests on | Where |
|---|---|---|
| impl/Hex.lean | tested | //impl:no_such_test |
| impl/Nodes.lean | unproved | //impl:Hex |
| impl/Nodes.lean | unproved | //impl:nodes_test |
| impl/NoSuchFile.lean | test | |
| impl/Socket.lean | test | |
| impl/Shards.lean | in part | //impl:shards_test |
| impl/Shared.lean | in part | spec/claims/Claims.lean |
| impl/Store.lean | proved | spec/claims/ |
| impl/Storage.lean | in part | spec/claims/../../impl/Main.lean, //impl:cache_test |
