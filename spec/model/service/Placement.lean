module

public import CStyle

/-! Which devices of a worker an action gets. A device is anything that is handed out whole: a core, a GPU. Devices are in groups, and
groups in groups: a pair of GPUs with a fast link, two such pairs on one board, the worker. An action may ask for devices that are close to
each other. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The type of group 0, which is the whole worker: so "in a group of this type" is anywhere.
const uint32_t WHOLE_WORKER = 0;

-- What a worker has. Every group but 0 is in another, its parent, that comes before it. Every device is in one group directly, and in all
-- that this one is in. Kinds and types are numbers here, and names for people.
typedef lean struct {
  uint32_t n_groups;
  uint32_t types[];
  uint32_t parents[];
  uint32_t n_devices;
  uint32_t kinds[];
  uint32_t homes[];
} worker_shape;

typedef struct {
  uint32_t kind;
  uint32_t count;
} device_demand;

-- Devices that have to be in one group of a type, which may be the same one as another part's. If a kind is there twice, the counts add up.
typedef lean struct {
  uint32_t type;
  uint32_t n_demands;
  device_demand demands[];
} request_part;

-- What an action asks for: parts that share no device, all in one group of the type `within`.
typedef lean struct {
  uint32_t within;
  uint32_t n_parts;
  request_part parts[];
} device_request;

-- The most parts in a request. Finding devices takes longer with each, up to three times as long.
const uint32_t MAX_REQUEST_PARTS = 8;

-- The most demands in a part, and so four times as many kinds as we expect a worker to have.
const uint32_t MAX_PART_DEMANDS = 16;

-- Whether a part has no more demands than it may, and asks for something. It may ask for 0 of some kind, but one that asks for nothing at
-- all is a mistake.
bool part_valid(const request_part part) {
  if (part.n_demands > MAX_PART_DEMANDS) return false;
  for (uint32_t i = 0; i < part.n_demands; i += 1) {
    if (part.demands[i].count != 0) return true;
  }
  return false;
}

-- Whether a request has no more parts than it may, and each is valid.
bool request_valid(const device_request request) {
  if (request.n_parts > MAX_REQUEST_PARTS) return false;
  for (uint32_t p = 0; p < request.n_parts; p += 1) {
    if (!part_valid(request.parts[p])) return false;
  }
  return true;
}

-- Whether what a worker has is as `worker_shape` says: group 0 is the whole worker, and no other group has its type. Each other group is in
-- one before it, and each device in a group that there is.
bool shape_valid(const worker_shape shape) {
  if (shape.n_groups == 0 || shape.types[0] != WHOLE_WORKER) return false;
  for (uint32_t g = 1; g < shape.n_groups; g += 1) {
    if (shape.types[g] == WHOLE_WORKER || shape.parents[g] >= g) return false;
  }
  for (uint32_t d = 0; d < shape.n_devices; d += 1) {
    if (shape.homes[d] >= shape.n_groups) return false;
  }
  return true;
}

-- Whether a device is in a group, directly or not: the group is its home, or the parent of one that it is in. Outer groups have lower
-- numbers, so the way from the home to its parents ends at the group or passes it.
bool in_group(const worker_shape shape, uint32_t device, uint32_t group) {
  uint32_t at = shape.homes[device];
  for (uint32_t steps = 0; at > group && steps < shape.n_groups; steps += 1) {
    at = shape.parents[at];
  }
  return at == group;
}

-- How many devices of a kind a part asks for: the sum of its demands for that kind.
uint64_t part_asks(const request_part part, uint32_t kind) {
  uint64_t sum = 0;
  for (uint32_t i = 0; i < part.n_demands; i += 1) {
    if (part.demands[i].kind == kind) sum += part.demands[i].count;
  }
  return sum;
}
