module

public import CStyle
public import impl.Placement
public import spec.requirements.Placement

/-! What is proved of which devices of a worker an action gets: cores, GPUs, or machines, which are taken for the devices of one large
worker. `Placement.place` in `impl.Placement` looks for them, among those that are free. `spec.requirements.Placement` says which ones do
for what an action asks.

Here it is asked once, about any worker, any devices that are free, and any request. Who asks, and with what, is elsewhere: which action is
looked at first, and on which worker, in `spec.claims.Schedule`, and for machines in `spec.claims.Machines`.

Not proved:

- That finding devices is fast. It takes up to three times as long with each part more, and a request has eight at most.
  `//impl:placement_test` prints how long it takes for eight parts on a large worker.
- Which groups an action breaks up if it has to break up any, or if it asks for several parts. The server prefers to break up few, but in
  rare cases there is a better way that it does not find. For one part, the same test compares it with the best way. For several, nothing
  does.

Not covered:

- What is given for a request or a worker that is not valid, but that it does for the request. There may be devices that do, and none are
  found, as one may ask for more parts than we look for. None comes to this: an action whose request is not valid is
  not let in, as `spec.claims.Schedule` says, and a worker that is not valid is turned away by `State.join` in `impl.Pool.Steps`. Machines
  that do are always found, as `spec.claims.Machines` says.

The build runs no example of the search, as it does not evaluate in Lean's kernel. That test compares it with a search through all that
could be given, on 6000 small workers. The examples at the end are of which devices do. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- Which devices of a worker are free, one after the other. Then which ones an action gets, as `spec.requirements.Placement` has them: for
each device 0 if it does not get it, or 1 more than the number of the part that it is for. -/
abbrev devices_free := Array Bool
abbrev devices_for_parts := Array UInt32

/-- What the server finds for an action: some devices, or that there are none that do. -/
abbrev devices_found := Option (Array UInt32)

namespace Devices

/-! ## What the properties ask of the Lean code -/

/-- What the server finds on a worker of which some devices are free. Whether it finds these, and whether it finds any. -/
def found (shape : worker_shape) (free : devices_free) (request : device_request) : devices_found := Placement.place shape free request
def are_found (answer : devices_found) (gets : devices_for_parts) : Bool := answer == some gets
def finds_some (answer : devices_found) : Bool := answer.isSome

/-- Whether it is said for each device of a worker what it is for, and for no others. -/
def has_one_for_each_device (shape : worker_shape) (gets : devices_for_parts) : Bool := gets.size == shape.n_devices.toNat

/-! ### Examples -/

/-- A worker with four GPUs, of kind 7: a quad, of type 1, with two pairs in it, of type 2. -/
def four_gpus : worker_shape :=
  { n_groups := 4, types := #[WHOLE_WORKER, 1, 2, 2], parents := #[0, 0, 1, 1]
    n_devices := 4, kinds := #[7, 7, 7, 7], homes := #[2, 2, 3, 3] }

/-- A worker with two cores, of kind 3, and two GPUs, of kind 7, in no group. -/
def two_cores_and_two_gpus : worker_shape :=
  { n_groups := 1, types := #[WHOLE_WORKER], parents := #[0]
    n_devices := 4, kinds := #[3, 3, 7, 7], homes := #[0, 0, 0, 0] }

/-- For each of four devices whether it is free, and what it is for. All four are free. -/
def are_free (a b c d : Bool) : devices_free := #[a, b, c, d]
def for_parts (a b c d : UInt32) : devices_for_parts := #[a, b, c, d]
def all_free : devices_free := are_free true true true true

/-- So many devices of a kind, and a part that asks for some in one group of a type: so many GPUs, or what is listed. -/
def some_of (count kind : UInt32) : device_demand := ((default : device_demand).modify_kind fun _ => kind).modify_count fun _ => count
def part_with (type : UInt32) (demands : List device_demand) : request_part :=
  { type, n_demands := demands.length.toUInt32, demands := demands.toArray }
def gpus (type count : UInt32) : request_part := part_with type [some_of count 7]

/-- An action that asks for some parts, all in one group of a type. -/
def asks (within : UInt32) (parts : List request_part) : device_request :=
  { within, n_parts := parts.length.toUInt32, parts := parts.toArray }

/-- One GPU. A pair, and two pairs in one quad. Two GPUs, each anywhere. A pair and two such GPUs, all in one group of a type. -/
def one_gpu : device_request := asks WHOLE_WORKER [gpus WHOLE_WORKER 1]
def a_pair : device_request := asks WHOLE_WORKER [gpus 2 2]
def two_pairs_in_a_quad : device_request := asks 1 [gpus 2 2, gpus 2 2]
def two_single_ones : device_request := asks WHOLE_WORKER [gpus WHOLE_WORKER 1, gpus WHOLE_WORKER 1]
def a_pair_and_two_single_ones (within : UInt32) : device_request :=
  asks within [gpus 2 2, gpus WHOLE_WORKER 1, gpus WHOLE_WORKER 1]

/-- One part that asks for a core and a GPU, for a GPU and another one, for no GPU and a core, for no GPU, and for nothing. -/
def a_core_and_a_gpu : device_request := asks WHOLE_WORKER [part_with WHOLE_WORKER [some_of 1 3, some_of 1 7]]
def a_gpu_and_a_gpu : device_request := asks WHOLE_WORKER [part_with WHOLE_WORKER [some_of 1 7, some_of 1 7]]
def no_gpu_and_a_core : device_request := asks WHOLE_WORKER [part_with WHOLE_WORKER [some_of 0 7, some_of 1 3]]
def no_gpu : device_request := asks WHOLE_WORKER [part_with WHOLE_WORKER [some_of 0 7]]
def nothing : device_request := asks WHOLE_WORKER [part_with WHOLE_WORKER []]

end Devices

open Devices

/-! ## What an action gets -/

-- The devices that are found do for what the action asks: `is_good` in `spec.requirements.Placement`.
--
-- Why: an action that gets too few fails, and one that gets a device which another has disturbs both.
bool prop_devices_that_are_found_do(worker_shape shape, devices_free free, device_request request, devices_for_parts given) {
  return !are_found(found(shape, free, request), given) || Placement.is_good(shape, free, request, given);
}

-- What is found says for each device of the worker what it is for, and for no others.
--
-- Why: what does for an action is asked only about these, so one more would not be noticed.
bool prop_devices_that_are_found_are_of_the_worker(
    worker_shape shape, devices_free free, device_request request, devices_for_parts given) {
  return !are_found(found(shape, free, request), given) || has_one_for_each_device(shape, given);
}

-- If any devices do, then some are found. `given` is any devices.
--
-- Why: an action that is told that there are none waits, or is refused if all devices are free.
bool prop_devices_are_found_if_any_do(worker_shape shape, devices_free free, device_request request, devices_for_parts given) {
  if (!shape_valid(shape) || !request_valid(request)) return true;
  return finds_some(found(shape, free, request)) || !Placement.is_good(shape, free, request, given);
}

-- An action that asks for a single part breaks up no group that is whole, if it can do without. `other` is any devices that do.
--
-- Why: our choice. So one GPU comes from a pair that is broken up already, and the other pairs stay for actions that need one.
--
-- Not covered: an action that has to break up some group, as the first one on a worker always does. And which worker it goes to, which
-- `prop_one_part_goes_where_groups_stay_whole` in `spec.claims.Schedule` is about.
bool prop_one_part_breaks_up_no_group_if_it_can_do_without(
    worker_shape shape, devices_free free, device_request request, devices_for_parts given, devices_for_parts other) {
  if (!shape_valid(shape) || !request_valid(request) || request.n_parts != 1) return true;
  if (!are_found(found(shape, free, request), given)) return true;
  if (!Placement.is_good(shape, free, request, other) || !Placement.breaks_no_group(shape, free, other)) return true;
  return Placement.breaks_no_group(shape, free, given);
}

/-! ## Examples

Of what `spec.requirements.Placement` and `request_valid` say. The first ones are about a worker with four GPUs in two pairs. -/

-- Two pairs in a quad may be the first two GPUs and the last two, and not every other one.
bool witness_two_pairs_are_not_every_other_gpu(void) {
  if (!shape_valid(four_gpus) || !request_valid(two_pairs_in_a_quad)) return false;
  return Placement.is_good(four_gpus, all_free, two_pairs_in_a_quad, for_parts(1, 1, 2, 2))
      && !Placement.is_good(four_gpus, all_free, two_pairs_in_a_quad, for_parts(1, 2, 1, 2));
}

-- A pair and two single ones fit beside each other, but not in one pair.
bool witness_a_pair_and_two_single_gpus_are_not_in_one_pair(void) {
  if (!request_valid(a_pair_and_two_single_ones(2))) return false;
  return Placement.is_good(four_gpus, all_free, a_pair_and_two_single_ones(WHOLE_WORKER), for_parts(2, 3, 1, 1))
      && !Placement.is_good(four_gpus, all_free, a_pair_and_two_single_ones(2), for_parts(2, 3, 1, 1));
}

-- With one GPU of each pair taken, two single ones fit, and a pair does not, though as many are free. A taken GPU does not do.
bool witness_two_halves_are_no_pair(void) {
  devices_free halves = are_free(true, false, true, false);
  return Placement.is_good(four_gpus, halves, two_single_ones, for_parts(1, 0, 2, 0))
      && !Placement.is_good(four_gpus, halves, two_single_ones, for_parts(1, 2, 0, 0))
      && !Placement.is_good(four_gpus, halves, a_pair, for_parts(1, 0, 1, 0));
}

-- One GPU is too few for a pair, and three are too many.
bool witness_a_pair_is_two_gpus(void) {
  return Placement.is_good(four_gpus, all_free, a_pair, for_parts(1, 1, 0, 0))
      && !Placement.is_good(four_gpus, all_free, a_pair, for_parts(1, 0, 0, 0))
      && !Placement.is_good(four_gpus, all_free, a_pair, for_parts(1, 1, 1, 0));
}

-- With the first GPU taken, its pair, group 2, and the quad, group 1, are not whole, and the other pair, group 3, is. The last GPU breaks
-- up that pair, and the second one breaks up none, and does for an action that asks for one.
bool witness_a_gpu_of_a_broken_pair_breaks_up_no_group(void) {
  devices_free three = are_free(false, true, true, true);
  if (!request_valid(one_gpu) || !Placement.is_good(four_gpus, three, one_gpu, for_parts(0, 1, 0, 0))) return false;
  if (!Placement.breaks_group(four_gpus, three, for_parts(0, 0, 0, 1), 3)) return false;
  if (Placement.breaks_group(four_gpus, three, for_parts(0, 0, 0, 1), 1)) return false;
  if (Placement.breaks_group(four_gpus, three, for_parts(0, 1, 0, 0), 2)) return false;
  if (Placement.breaks_group(four_gpus, three, for_parts(0, 1, 0, 0), 3)) return false;
  return !Placement.breaks_no_group(four_gpus, three, for_parts(0, 0, 0, 1))
      && Placement.breaks_no_group(four_gpus, three, for_parts(0, 1, 0, 0));
}

-- With none taken, the second GPU breaks up the worker and its own pair, and not the other pair. Taking no GPU
-- breaks up no group.
bool witness_a_gpu_of_a_whole_pair_breaks_up_its_groups(void) {
  if (!Placement.breaks_group(four_gpus, all_free, for_parts(0, 1, 0, 0), 0)) return false;
  if (!Placement.breaks_group(four_gpus, all_free, for_parts(0, 1, 0, 0), 2)) return false;
  if (Placement.breaks_group(four_gpus, all_free, for_parts(0, 1, 0, 0), 3)) return false;
  return !Placement.breaks_no_group(four_gpus, all_free, for_parts(0, 1, 0, 0))
      && Placement.breaks_no_group(four_gpus, all_free, for_parts(0, 0, 0, 0));
}

-- A core and a GPU are not two cores, and not a core alone.
bool witness_a_core_and_a_gpu_are_one_of_each(void) {
  return request_valid(a_core_and_a_gpu)
      && Placement.is_good(two_cores_and_two_gpus, all_free, a_core_and_a_gpu, for_parts(1, 0, 1, 0))
      && !Placement.is_good(two_cores_and_two_gpus, all_free, a_core_and_a_gpu, for_parts(1, 1, 0, 0))
      && !Placement.is_good(two_cores_and_two_gpus, all_free, a_core_and_a_gpu, for_parts(1, 0, 0, 0));
}

-- What a part asks for of one kind adds up: 1 GPU and 1 GPU are 2, and no core.
bool witness_a_gpu_and_a_gpu_are_two(void) {
  return Placement.is_good(two_cores_and_two_gpus, all_free, a_gpu_and_a_gpu, for_parts(0, 0, 1, 1))
      && !Placement.is_good(two_cores_and_two_gpus, all_free, a_gpu_and_a_gpu, for_parts(0, 0, 1, 0))
      && !Placement.is_good(two_cores_and_two_gpus, all_free, a_gpu_and_a_gpu, for_parts(1, 0, 1, 1));
}

-- A part may ask for 0 of a kind beside others, but not for nothing.
bool witness_a_part_asks_for_something(void) {
  return request_valid(no_gpu_and_a_core) && !request_valid(no_gpu) && !request_valid(nothing);
}
