module

import impl.Placement
import spec.requirements.Placement

/-! Compares `Placement.place` with a search through everything that could be given, on small workers. -/

open Placement

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-- All ways to give `devices` to `parts`, until one satisfies `ok`. -/
partial def anyOf (devices parts : Nat) (ok : Array UInt32 → Bool) (got : Array UInt32 := #[]) : Bool :=
  if got.size == devices then ok got else
  (List.range (parts + 1)).any fun p => anyOf devices parts ok (got.push p.toUInt32)

def part (type : UInt32) (demands : List (UInt32 × UInt32)) : request_part :=
  { type, n_demands := demands.length.toUInt32, demands := (demands.map fun (kind, count) =>
      ((default : device_demand).modify_kind fun _ => kind).modify_count fun _ => count).toArray }

def request (within : UInt32) (parts : List request_part) : device_request :=
  { within, n_parts := parts.length.toUInt32, parts := parts.toArray }

def shape (groups : List (UInt32 × UInt32)) (devices : List (UInt32 × UInt32)) : worker_shape :=
  { n_groups := groups.length.toUInt32, types := (groups.map (·.1)).toArray, parents := (groups.map (·.2)).toArray
    n_devices := devices.length.toUInt32, kinds := (devices.map (·.1)).toArray, homes := (devices.map (·.2)).toArray }

/-- How many groups were free as a whole, and are not any more. -/
def broken (s : worker_shape) (free : Array Bool) (got : Array UInt32) : Nat :=
  (List.range s.n_groups.toNat).countP fun g =>
    let devices := (List.range s.n_devices.toNat).filter fun d => in_group s d.toUInt32 g.toUInt32
    devices.all (free[·]!) && devices.any (got[·]! != 0)

/-- The fewest groups that need to be broken for one part, which has `count` of eight devices. -/
def fewestBroken (s : worker_shape) (free : Array Bool) (r : device_request) : Option Nat :=
  (List.range 256).foldl (init := none) fun best set =>
    let got := (Array.range 8).map fun d => if set.testBit d then 1 else 0
    if !Placement.is_good s free r got then best else
    let n := broken s free got
    some (min n (best.getD n))

/-- No more groups are broken than need be, on a worker with eight GPUs, for requests of one part. -/
def brokenGroups (s : worker_shape) : IO Unit := do
  for set in [0:256] do
    let free := (Array.range 8).map set.testBit
    for (type, count, within) in [(0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 1, 0), (1, 2, 0), (1, 3, 0), (2, 1, 0), (3, 1, 0),
        (3, 2, 0), (3, 3, 0), (0, 1, 1), (0, 1, 2), (0, 2, 2), (1, 2, 2), (2, 1, 1), (0, 1, 3), (0, 3, 3)] do
      let r := request within [part type [(7, count)]]
      let least := fewestBroken s free r
      let got := (place s free r).map (broken s free)
      check (got == least) s!"{count} in a group of type {type} within {within}, free {free}: broke {got} groups, not {least}"

public def main : IO UInt32 := do
  -- Four GPUs: a quad (type 1) of two pairs (type 2).
  let gpus := shape [(0, 0), (1, 0), (2, 1), (2, 1)] [(7, 2), (7, 2), (7, 3), (7, 3)]
  let all := Array.replicate 4 true
  let pair := part 2 [(7, 2)]
  let single := part 0 [(7, 1)]
  check (place gpus all (request 0 [part 1 [(7, 4)]]) == some #[1, 1, 1, 1]) "no quad"
  check (place gpus all (request 0 [pair, single, single]) |>.isSome) "no pair and two singles"
  check (place gpus all (request 1 [pair, pair]) |>.isSome) "no two pairs in a quad"
  let some first := place gpus all (request 0 [single]) | throw (.userError "no single")
  let free := first.map (· == 0)
  let some second := place gpus free (request 0 [single]) | throw (.userError "no second single")
  let free := (Array.range 4).map fun d => free[d]! && second[d]! == 0
  check (place gpus free (request 0 [pair])).isSome "two singles broke both pairs"
  check (place gpus #[true, false, true, false] (request 0 [pair])).isNone "a pair of two halves"
  check (place gpus #[true, false, true, false] (request 0 [single, single])).isSome "no two singles"

  -- A whole pair, and four with one taken: that has more left, and yet the pair stays whole.
  let mixed := shape [(0, 0), (2, 0), (1, 0)] [(7, 1), (7, 1), (7, 2), (7, 2), (7, 2), (7, 2)]
  let some third := place mixed #[true, true, false, true, true, true] (request 0 [single]) | throw (.userError "no third single")
  check (third[0]! == 0 && third[1]! == 0) "a single broke a whole pair"

  check (place gpus all (request 0 [part 0 [(7, 0)]])).isNone "nothing was asked for"
  check (place gpus all (request 0 [part 0 [(7, 1), (3, 0)]])).isSome "0 of a kind"
  let many := shape [(0, 0)] (List.replicate 20 (7, 0))
  let anyOfMany := Array.replicate 20 true
  check (place many anyOfMany (request 0 (List.replicate 8 single))).isSome "no eight parts"
  check (place many anyOfMany (request 0 (List.replicate 9 single))).isNone "too many parts"
  check (place many anyOfMany (request 0 [part 0 (List.replicate 17 (7, 1))])).isNone "too many demands"

  -- Two quads: one has two GPUs left that are no pair, and the other one pair. A single in a quad leaves the pair.
  let quads := shape ([(0, 0), (1, 0), (1, 0)] ++ [(2, 1), (2, 1), (2, 2), (2, 2)])
    ((List.range 8).map fun d => (7, (3 + d / 2).toUInt32))
  let some fourth := place quads #[true, false, false, true, true, true, false, false] (request 0 [part 1 [(7, 1)]])
    | throw (.userError "no single in a quad")
  check (fourth[4]! == 0 && fourth[5]! == 0) "a single in a quad broke a whole pair"
  -- Two GPUs in one pair: the one in a quad that others use already, and not one of the whole quad.
  let some fifth := place quads #[true, false, true, true, true, true, true, true] (request 2 [part 0 [(7, 2)]])
    | throw (.userError "no pair in a quad")
  check (fifth[2]! == 1 && fifth[3]! == 1) "a pair broke a whole quad"
  brokenGroups quads
  -- Two boards, each with a quad in it that has two pairs.
  brokenGroups <| shape ([(0, 0), (3, 0), (3, 0), (1, 1), (1, 2)] ++ [(2, 3), (2, 3), (2, 4), (2, 4)])
    ((List.range 8).map fun d => (7, (5 + d / 2).toUInt32))

  IO.setRandSeed 1
  let mut fitting := 0
  let cases := 6000
  for i in [0:cases] do
    let groups ← (List.range (← IO.rand 1 6)).mapM fun g =>
      if g == 0 then return ((0 : UInt32), (0 : UInt32)) else return ((← IO.rand 1 2).toUInt32, (← IO.rand 0 (g - 1)).toUInt32)
    let devices ← (List.range (← IO.rand 0 6)).mapM fun _ =>
      return ((← IO.rand 1 2).toUInt32, (← IO.rand 0 (groups.length - 1)).toUInt32)
    let s := shape groups devices
    let parts ← (List.range (← IO.rand 0 3)).mapM fun _ => do
      return part (← IO.rand 0 2).toUInt32 (← (List.range (← IO.rand 1 2)).mapM fun _ =>
        return ((← IO.rand 1 2).toUInt32, (← IO.rand 1 2).toUInt32))
    let r := request (← IO.rand 0 2).toUInt32 parts
    let free ← (Array.range devices.length).mapM fun _ => return decide ((← IO.rand 0 4) > 0)
    check (shape_valid s) "the test made a wrong shape"
    let ok (got : Array UInt32) : Bool := Placement.is_good s free r got
    let said := s!"case {i}: groups {groups}, devices {devices}, free {free}, within {r.within}, " ++
        s!"parts {parts.map fun p => (p.type, p.demands.map fun d => (d.kind, d.count))}"
    match place s free r with
    | some got => fitting := fitting + 1; check (ok got) s!"{said}: {got} does not do"
    | none => check (!anyOf devices.length parts.length ok) s!"{said}: missed one that does"
  IO.println s!"{cases} cases, {fitting} fit"
  check (fitting > cases / 5 && fitting < 4 * cases / 5) "too few cases of one kind"

  -- The worst case for time: 8 different parts on a big worker, which do not fit.
  let sockets := 8; let pairs := 128
  let big := shape ((0, 0) :: ((List.range sockets).map fun _ => (1, 0)) ++ (List.range pairs).map fun p => (2, (1 + p % sockets).toUInt32))
    ((List.range (2 * pairs)).map fun d => (7, (1 + sockets + d / 2).toUInt32))
  let half := (Array.range (2 * pairs)).map (· % 2 == 0)
  let start ← IO.monoNanosNow
  check (place big half (request 1 ((List.range 7).map (fun i => part 1 [(7, i.toUInt32 + 1)]) ++ [pair]))).isNone "a pair of two halves"
  let middle ← IO.monoNanosNow
  check (place big (Array.replicate (2 * pairs) true) (request 0 (List.replicate 8 pair))).isSome "no eight pairs"
  let last ← IO.monoNanosNow
  IO.println (s!"8 parts, {2 * pairs} devices, {1 + sockets + pairs} groups: {(middle - start) / 1000} us without room, " ++
      s!"{(last - middle) / 1000} us with")
  return 0
