# Memory for calls in progress

A call that needs more than 64 KiB has its room before its client may send the rest. Who has room, who waits, how much a client may
send, when a call ends whose client does nothing, and how much a call asks for are proved
([spec/claims/Room.lean](../claims/Room.lean)). That threads take these steps with a lock, that connections do what is decided, and that
what a call held is free again is tested by `//impl:room_test` ([impl/RoomTest.lean](../../impl/RoomTest.lean)). The test plays the clients
on connections, whose frames it writes and reads, and says what time it is.

| Name | Statement | How |
|---|---|---|
| `room-threads` | Threads that ask for room and give it back never have more together than there is, each of them is told whether it has room, and once all are done nothing is taken and nobody waits. | Eight threads ask 3000 times each for random amounts, up to 0.6 of all. Now and then one leaves while it waits, or says twice that it is done. Every amount is counted. The most at once was more than 0.9 of all there is. |
| `room-order` | Nobody who came later is let past one that waits, though there would be room, and once that one leaves, the next has its own. | One that has 80 of 100, one that asks for 30, and then one that asks for 10. |
| `room-upload` | An upload is not told that it may send more than 64 KiB until it has room, and then it goes on to its end and is stored. A small one on the same connection is not held up meanwhile, and asks for no room, also if what came ends in the middle of a message. The connection's thread is woken when there is room. | Two uploads of 2 MB with room for 3 MB, on two connections, one of 50 KB, and one of 60 KB in two messages of which the second is cut. |
| `room-stuck` | An upload whose client sends nothing of it for 60 seconds is ended, though the client goes on with another upload and with `PING`s, and the one that waited goes on. One that waits for room is not ended, nor one that goes on, however long that takes. | Two uploads of 2 MB with room for 3 MB, looked at over several minutes of a clock that the test sets. |
| `room-not-taken` | An answer that its client does not take for 60 seconds is ended and its room is free, and not one that is taken slowly. If the client takes nothing on the whole connection, that counts too, and not if it takes other answers. | An answer of 100 KB to a client that takes 1000 bytes now and then, of this answer or on the connection. |
| `room-freed` | However a call ends, its room is free again: answered, refused, given up by its client while it waits or while it sends, or with its connection. | Uploads that end in each of these ways, one with other bytes than its name says, one that announces a message longer than its blob, and one whose message names a small blob and then a large one, which counts. What is taken is counted after each. |
| `room-first-message` | An upload whose first message is longer than 64 KiB has the room that the name in it says, as soon as all of the name is there. If the message begins with something else, the upload is refused with `INVALID_ARGUMENT`. One that is larger than all the room there is, is refused at once. | A first message of 1.5 MB for a blob of 2 MB, of which 64 KiB came, or only its length, or half the name; and 1 byte more than there is. |
| `room-stored` | An upload of a blob that is stored is answered once its client would need room, and what the client sent after that does no harm. | 64,000 bytes of a blob of 2 MB, and then 16,000 more. |
| `room-read` | A `Read` of a large blob brings its bytes, each once and in order, from wherever it begins and with whatever windows. It takes no room. What the server keeps for clients that take nothing is 64 KiB for each call, whatever the blob's size, and if the blob is evicted meanwhile, the client is told `NOT_FOUND`. | A blob of 5 MB, read from six places, one of them its end, and with windows of odd sizes. 50 calls at once that take 1000 bytes each, and 20 that take all on a connection that takes 64 KiB and up to 1 MB more. |
| `room-result` | A cached result with a large `Tree` waits for room, is then answered as it is stored, and gives its room back. A call whose client leaves while it waits does not wait any more, at whatever moment that is, also when it has to ask for more than at first. | A tree of 600 KB with half of 1 MB taken, asked for twice. Then 200 calls whose result is replaced by one with a tree of 900 KB while they wait, and whose clients leave a random moment later. |
| `room-execute` | `Execute` has room for a cached result until its answer is sent. It waits for that room, gives up its place once its client leaves, and has no room when the action runs. | By `//impl:shards_test`: a result of 200 KB with trees of 300 KB and 600 KB, on shards. One call has all the room there is and two wait, of which one's client leaves. Then there is a byte too little, and then a file in a tree is missing. |

`//impl:http2_test` has a client that sends one byte more than it may, whose connection ends with `FLOW_CONTROL_ERROR`, and
`//impl:shards_test` has a server that reads from shards with little room, a result of 200 KB there with trees of 300 KB and 600 KB, and a
shard that announces a byte more than a blob has.

Shown to fail when the code is wrong:

- If a call that is refused, reset or ended keeps its room, or one that waits goes on waiting once its client has left, `room-freed`,
  `room-stuck` and `room-result` fail; also if that is so only for a client that leaves just before its call asks again.
- If a client may send more before it has room, or the room is not that of the size in its name, `room-upload` fails, and if the
  connection's thread is not woken, or does not let a call go on that has its room, too. If a name that is not there is awaited for ever,
  `room-first-message` does.
- If what is there of a message that is cut counts as still to come, `room-upload` fails.
- If a message may be as long as the room, whatever the call holds already, or a message may name another blob than the one that the call
  has room for, `room-freed` fails.
- If a call that waits counts as stuck, or what came or went for a call is not counted, or not what went for the others that it is behind,
  `room-stuck` and `room-not-taken` fail.
- If what was read of a blob is kept as it is stored and not as a copy of 64 KiB, or a piece is left out, `room-read` fails; also if
  each answer is offered all of the connection's window, without what others were given in the same round or had left from before, or if
  the answers are not offered it in the order in which they are sent.
- If `Execute` keeps its room when the action runs, or after its answer is sent, or waits on once its client has left, `room-execute`
  fails.
- If a result asks for no room, `room-result` fails, and if a step is not kept, `room-threads`. If a connection goes on after a client
  sent more than it may, `//impl:http2_test` does.

Seen by hand, with a server on its own that has room for 2.1 GB: 30 clients sent 200 MB each at 10 MB a second, which takes 20 seconds. All
were stored, 10 at a time, the last after 62 seconds, and the process took 5.5 GB at most with 3.2 GB for what it stores, so 2.3 GB for the
calls. Four clients that sent 250 MB each at once had it take 1.1 GB. The process had not given memory back 7 seconds after all was done: 30
clients that sent 200 MB each as fast as they could left it with 5.6 GB, 3.2 of them stored. 400 clients that sent 4 MB each, 10 at a time,
left it with 4.9 GB if they stayed connected and 1.8 GB if not, 1.6 of them stored. So a connection that stays keeps about 8 MB, and as much
if it sent only 1 MB. Of 25 that sent 199 of 200 MB and then only `PING`s, each was ended 65 to 69 seconds after its last byte, and the next
ones had their room. Bazel 9 stored 16 outputs of 300 MB at once. Of 1001 connections, 1000 were served, and the last once another had left.

Not checked by a test: that a connection is closed if the rest of a frame does not come for 60 seconds, or its client is gone without a
word, for which the system was seen to ask; that the one after 1000 waits; and what the process takes in all, which the system's allocator
decides in part.
