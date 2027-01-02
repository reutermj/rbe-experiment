module

public import CStyle
public import spec.model.service.Placement

/-! Which devices of a worker an action may get. REAPI has only properties of a platform, whose meaning it leaves to the server. So all of
this is our choice. `spec.claims.Devices` says that the server follows `Placement.is_good`, and when what an action gets satisfies
`Placement.breaks_no_group`.

`given` says for each device what it is for: 0 if the action does not get it, or 1 more than the number of the part that it is for. So no
device is for two parts. `free` says which ones no other action has.

For example, a worker has four GPUs, in two pairs, and an action asks for two in one pair and one anywhere. Then `given` may be 1, 1, 2, 0:
the first pair is for part 0, and the third GPU for part 1. And 1, 2, 1, 0 is not good, as the two for part 0 are not in one pair. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Requests may have eight parts, each with sixteen demands. And they may not have many more.
--
-- Why: our choice. The upper bounds are for time: finding devices can take three times as long with each part more, and longer with each
-- kind.
bool prop_requests_are_neither_too_small_nor_slow(void) {
  return MAX_REQUEST_PARTS >= 8 && MAX_REQUEST_PARTS <= 10 && MAX_PART_DEMANDS >= 16
      && MAX_PART_DEMANDS <= 64;
}

namespace Placement

/-! ## Devices that are good for a request -/

-- Whether every device that is given is free, and is for a part that asks for its kind.
bool takes_only_free_ones(const worker_shape shape, const bool free[], const device_request request, const uint32_t given[]) {
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    if (given[d] != 0 && (!free[d] || given[d] > request.n_parts
        || part_asks(request.parts[given[d] - 1], shape.kinds[d]) == 0)) return false;
  }
  return true;
}

-- How many devices of a kind a part gets.
uint64_t part_gets(const worker_shape shape, const uint32_t given[], uint32_t part, uint32_t kind) {
  uint64_t count = 0;
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    if (given[d] == part + 1 && shape.kinds[d] == kind) count += 1;
  }
  return count;
}

-- Whether a part, which has the number `p`, gets exactly as many of each kind as it asks for.
bool part_gets_what_it_asks_for(const worker_shape shape, const request_part part, const uint32_t given[], uint32_t p) {
  for (uint32_t i = 0; i < part.n_demands; i += 1) {
    uint32_t kind = part.demands[i].kind;
    if (part_gets(shape, given, p, kind) != part_asks(part, kind)) return false;
  }
  return true;
}

-- Whether every part does.
bool gives_what_was_asked_for(const worker_shape shape, const device_request request, const uint32_t given[]) {
  for (uint32_t p = 0; p < request.n_parts; p += 1) {
    if (!part_gets_what_it_asks_for(shape, request.parts[p], given, p)) return false;
  }
  return true;
}

-- Whether a group has all that a part gets, or, if `part` is `n_parts`, all that any part gets.
bool is_in_group(const worker_shape shape, const device_request request, const uint32_t given[], uint32_t part, uint32_t group) {
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    bool counts = part == request.n_parts ? given[d] != 0 : given[d] == part + 1;
    if (counts && !in_group(shape, d, group)) return false;
  }
  return true;
}

-- Whether some group of a type has all of that.
bool is_together(const worker_shape shape, const device_request request, const uint32_t given[], uint32_t part, uint32_t type) {
  for (uint32_t g = 0; g < shape.n_groups; g += 1) {
    bool counts = shape.types[g] == type;
    if (counts && is_in_group(shape, request, given, part, g)) return true;
  }
  return false;
}

-- Whether an action that makes a request may get these devices:
-- 1. They are free.
-- 2. Each part gets what it asks for, and nothing else.
-- 3. What a part gets is together in one group of the type that the part names.
-- 4. All that the action gets is together in one group of the type that the request names.
bool is_good(const worker_shape shape, const bool free[], const device_request request, const uint32_t given[]) {
  if (!takes_only_free_ones(shape, free, request, given)) return false;
  if (!gives_what_was_asked_for(shape, request, given)) return false;
  for (uint32_t p = 0; p < request.n_parts; p += 1) {
    if (!is_together(shape, request, given, p, request.parts[p].type)) return false;
  }
  return is_together(shape, request, given, request.n_parts, request.within);
}

/-! ## Groups that are left whole -/

-- Whether an action takes devices from a group that was whole: one of which all devices were free.
bool breaks_group(const worker_shape shape, const bool free[], const uint32_t given[], uint32_t group) {
  bool takes = false;
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    if (in_group(shape, d, group) && !free[d]) return false;
    if (in_group(shape, d, group) && given[d] != 0) takes = true;
  }
  return takes;
}

-- Whether an action leaves all groups whole that were. The worker is one of them, so no action that gets a device can do that on a worker
-- that has nothing else to do.
--
-- Why: a group that is whole is left for an action that needs all of it. For example, if one GPU of a pair is taken, an action for one GPU
-- should get the other, and not one of a pair that is free.
bool breaks_no_group(const worker_shape shape, const bool free[], const uint32_t given[]) {
  for (uint32_t g = 0; g < shape.n_groups; g += 1) {
    if (breaks_group(shape, free, given, g)) return false;
  }
  return true;
}

end Placement
