module

public import CStyle
public import spec.model.service.Placement

/-! Which devices of a worker an action may get. REAPI has only properties of a platform, whose
meaning it leaves to the server. `spec.claims.Claims` says that the server follows `placement_ok`, and when
an action satisfies `placement_breaks_none`.

`given` says for each device what it is for: 0 if the action does not get it, or 1 more than the
number of the part it is for. So no device is for two parts. `free` says which ones no other action
has. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## What the helpers mean -/

-- A part asks for the sum of its demands for a kind: nothing without any, and the last one adds its
-- count, if it is for that kind.
bool prop_part_asks_adds_up_the_demands(request_part part, uint32_t kind) {
  uint64_t sum = part_asks(part, kind);
  if (part.n_demands == 0) return sum == 0;
  device_demand last = part.demands[part.n_demands - 1];
  uint64_t count = last.kind == kind ? last.count : 0;
  part.n_demands -= 1;
  return sum == part_asks(part, kind) + count;
}

-- A device is in its home, and in all that its home's parent is in, up to group 0.
bool prop_in_group_goes_from_parent_to_parent(worker_shape shape, uint32_t device, uint32_t group) {
  if (!shape_valid(shape) || device >= shape.n_devices || group >= shape.n_groups) return true;
  uint32_t home = shape.homes[device];
  bool is_in = in_group(shape, device, group);
  if (home == group) return is_in;
  if (home == 0) return !is_in;
  shape.homes[device] = shape.parents[home];
  return is_in == in_group(shape, device, group);
}

-- Requests may have eight parts, each with sixteen demands. The upper bounds are for time: finding
-- devices can take three times as long with each part more, and longer with each kind.
bool prop_requests_are_neither_too_small_nor_slow(void) {
  return MAX_REQUEST_PARTS >= 8 && MAX_REQUEST_PARTS <= 10 && MAX_PART_DEMANDS >= 16
      && MAX_PART_DEMANDS <= 64;
}

/-! ## Devices that do -/

-- Every device that is given is free, and for a part that asks for its kind.
bool placement_takes_only_free_ones(const worker_shape shape, const bool free[],
    const device_request request, const uint32_t given[]) {
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    if (given[d] != 0 && (!free[d] || given[d] > request.n_parts
        || part_asks(request.parts[given[d] - 1], shape.kinds[d]) == 0)) return false;
  }
  return true;
}

uint64_t part_gets(const worker_shape shape, const uint32_t given[], uint32_t part, uint32_t kind) {
  uint64_t count = 0;
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    if (given[d] == part + 1 && shape.kinds[d] == kind) count += 1;
  }
  return count;
}

bool part_gets_what_it_asks_for(const worker_shape shape, const request_part part,
    const uint32_t given[], uint32_t p) {
  for (uint32_t i = 0; i < part.n_demands; i += 1) {
    uint32_t kind = part.demands[i].kind;
    if (part_gets(shape, given, p, kind) != part_asks(part, kind)) return false;
  }
  return true;
}

-- Every part gets exactly as many of each kind as it asks for.
bool placement_gives_what_was_asked_for(const worker_shape shape, const device_request request,
    const uint32_t given[]) {
  for (uint32_t p = 0; p < request.n_parts; p += 1) {
    if (!part_gets_what_it_asks_for(shape, request.parts[p], given, p)) return false;
  }
  return true;
}

-- Whether a group has all that a part gets, or all that any part gets if `part` is `n_parts`.
bool placement_is_in_group(const worker_shape shape, const device_request request,
    const uint32_t given[], uint32_t part, uint32_t group) {
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    bool counts = part == request.n_parts ? given[d] != 0 : given[d] == part + 1;
    if (counts && !in_group(shape, d, group)) return false;
  }
  return true;
}

-- The same of some group of a type.
bool placement_is_together(const worker_shape shape, const device_request request,
    const uint32_t given[], uint32_t part, uint32_t type) {
  for (uint32_t g = 0; g < shape.n_groups; g += 1) {
    bool counts = shape.types[g] == type;
    if (counts && placement_is_in_group(shape, request, given, part, g)) return true;
  }
  return false;
}

-- Whether devices would do for a request.
bool placement_ok(const worker_shape shape, const bool free[], const device_request request,
    const uint32_t given[]) {
  if (!placement_takes_only_free_ones(shape, free, request, given)) return false;
  if (!placement_gives_what_was_asked_for(shape, request, given)) return false;
  for (uint32_t p = 0; p < request.n_parts; p += 1) {
    if (!placement_is_together(shape, request, given, p, request.parts[p].type)) return false;
  }
  return placement_is_together(shape, request, given, request.n_parts, request.within);
}

/-! ## Groups that are left whole -/

-- Whether an action takes devices from a group that was whole: one of which all devices were free.
bool placement_breaks_group(const worker_shape shape, const bool free[], const uint32_t given[],
    uint32_t group) {
  bool takes = false;
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    if (in_group(shape, d, group) && !free[d]) return false;
    if (in_group(shape, d, group) && given[d] != 0) takes = true;
  }
  return takes;
}

-- Whether it leaves all groups whole that were. The worker is one of them, so no action that
-- gets a device can do that on a worker that has nothing else to do.
bool placement_breaks_none(const worker_shape shape, const bool free[], const uint32_t given[]) {
  for (uint32_t g = 0; g < shape.n_groups; g += 1) {
    if (placement_breaks_group(shape, free, given, g)) return false;
  }
  return true;
}
