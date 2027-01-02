---
name: design-for-speed
description: Design a part of the server for the most speed and the least memory that the machine allows. Use before writing a fast version of something, in Lean or in assembly, before choosing how data lies in memory, and when asked how fast or how small something could be.
---

# Design for speed

For a part that is hot, by measurement, or that the owner picks. Everywhere else the simplest thing that is right wins. The order matters.
Each step can make the later ones unnecessary.

## 1. Measure what there is

- Time the whole and each of its parts, and say how much of a real call it is. What takes a tenth of the time cannot save more than that.
- Measure small and large: data that fits the processor's caches, and data that does not. One and many threads. What is found and what is
  missing.
- Use an optimized build. Repeat, and give the median and the spread. Say what else ran on the machine. Check the answers, off the clock.
- Count cache misses, instructions and cycles with `perf`. About one instruction per cycle means that it waits. Cache misses say that it is
  for memory: then faster instructions do not help, and another layout does. Branch misses say that it is for wrong guesses.
- Keep the benchmark in the repo, with a place to plug in another version.

## 2. Work out the floor

Know the best that is possible before designing. Without it nobody can tell a good result from a poor one, or when to stop.

- **Time**: what must be read, computed and written at least, times what the machine takes for each. Measure that on the machine, with a
  small program outside the repo: random cache lines one after the other, and many side by side, from as much memory as the real data has,
  and the inner loop alone with its data in the nearest cache.
- **Memory**: what information must an entry have at least? Count bits, not types. A size up to 1 GiB takes 31 bits, and a hash cannot be
  made smaller. Then list everything above that, and for each why it is there and how it could go.
- Say what the floor leaves out. Two or three times the floor is very good. If it is ten times, something is not understood yet.

On a Ryzen 9 7950X, one thread, for 64 bytes at a random place, in pages of 2 MB. With pages of 4 KB it takes longer:

| From | One after the other | Many side by side |
|---|---|---|
| 480 KB | 2.5 ns | 0.4 ns |
| 16 MB | 9 ns | 0.5 ns |
| 480 MB | 75 ns | 4.3 ns |

Checking and decoding 64 hexadecimal digits takes 0.5 to 0.7 ns there, with AVX-512. So one load from memory that the program waits for
costs as much as a hundred such steps.

## 3. Design the layout before the code

- **Count cache lines** for each operation, for what is found and what is missing. That count decides the speed of anything that is larger
  than the caches.
- **No chains.** Following a pointer to find the next pointer makes the processor wait for each. Keep what is read together in one array,
  and name things by their number in it, not by an address.
- **Keep apart what is read at different times.** A search needs a few bits of each entry. The rest of the entry, and its data, go
  elsewhere.
- **Few bits first.** Some bits of a hash, next to the number of the entry, answer most questions without reading the entry. Work out how
  often they are wrong, and what that costs.
- **Make groups as large as a cache line** and as the registers, so that one comparison looks at all of them.
- **Empty places are small.** In a table that is not full, what is empty costs as much as what is there. So the table has numbers, and the
  entries lie in an array without gaps.
- **Use the whole width of numbers**, and say why the value always fits. A size up to 1 GiB leaves one bit of 32 for a flag.
- **Look for what is not ours**: an object's header in Lean has 8 bytes, and that of an array 24. The allocator rounds up. An array that
  doubles has up to half of it empty. These are often more than the data.
- **Say how it is written**: how something is added, removed and moved, how it grows, and what readers see meanwhile. Lean copies an array
  that several threads can reach at each change. So what is changed often is in small arrays, under a root that leads to all of them.
- **Say what the worst input does.** Clients choose the digests that they ask about, and can choose them so that all fall into one group
  or look like what is there. Bound what that costs.
- Write the layout down as a table of bytes, with the sum for an entry, calculated and then measured.

## 4. Then the work

- **Many at once.** Take all that a request asks for together. Ask for the memory of the next ones before it is needed, so that the
  processor waits for many at the same time. Lean has no instruction for that, and assembly has.
- **Do not do what nobody asked for.** Whether something is there does not need its data, nor a count of who refers to it.
- **As free of locks as possible.** A request takes one snapshot, which never changes, and looks everything up in that. Who writes prepares
  the new version aside and swaps it in, so that nobody who reads waits for a copy. A lock for each item needs a reason. Where a lock
  stays, hold it for the swap, and not while copying, hashing, reading or sending.
- **Count references once for a request**, and not for each part of it: several threads that count on one object wait for each other.
- **No objects in the loop**: no allocation, no tuples, no boxed numbers.
- **No branches that the processor cannot guess.** Collect what is wrong, and look once at the end.
- **Assembly comes last**, for what is hot and does not change any more, and after trying 64-bit arithmetic on eight bytes at once, as
  [AGENTS.md](../../AGENTS.md) says.
- **Decode the usual form fast** and hand all else to the simple version, which is right for everything.

## 5. Tune to the end

- One change at a time, each measured alone and in the whole. Write down the cycles before and after, also for what did not help.
- Stop when a part is near its floor, or when two changes in a row bring nothing.
- Tell apart what the layout brings, what careful Lean brings, and what assembly brings: compare versions that differ in one of these only.

## 6. Right first

Speed does not change what has to be proved.

- The fast version and the simple one answer the same, and that is a property. What it takes for granted of the layout is written down.
- Assembly is proved against [Kraken](https://github.com/AeneasVerif/kraken)'s model of the processor, as `impl/asm/Sha256.lean` is. Look
  whether it has an instruction before the design needs it.
- There is a version in Lean for processors without the instructions.
- Anything that changes memory which Lean takes for constant is a new assumption. Design without it first, and say what it would bring.

## What to hand over before code is written

One page: what takes the time today, the layout as a table of bytes, the cache lines for each operation, the floor for time and for memory,
what was rejected and why, and the decisions that are open. A layout is expensive to change later, so the owner of the repo reads it first.
