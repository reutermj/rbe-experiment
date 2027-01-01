module

public import CStyle
public import spec.model.storage.Server

/-! Histories of the server: any calls, one after another, with groups started whenever the server likes. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

enum server_event_kind {
  SERVER_FIND_MISSING, SERVER_READ, SERVER_WRITE, SERVER_GET_RESULT, SERVER_UPDATE_RESULT,
  SERVER_START_GROUP
};

-- A call, with the request that its kind has.
typedef lean struct {
  enum server_event_kind kind;
  FindMissingBlobsRequest find_missing;
  ReadRequest read;
  WriteRequest writes[];
  uint32_t n_writes;
  GetActionResultRequest get_result;
  UpdateActionResultRequest update_result;
  uint64_t result_size;
} server_event;

-- Lets one event happen to a server.
void Server.happen<storage_index *ix, blob_map *cas, action_map *ac>(server_event event) {
  if (event.kind == SERVER_FIND_MISSING) {
    server_FindMissingBlobs<ix, cas>(event.find_missing);
  } else if (event.kind == SERVER_READ) {
    ReadResponse response = {};
    server_Read<ix, cas>(event.read, &response);
  } else if (event.kind == SERVER_WRITE) {
    WriteResponse response = {};
    server_Write<ix, cas, ac>(event.writes, event.n_writes, &response);
  } else if (event.kind == SERVER_GET_RESULT) {
    ActionResult result = {};
    server_GetActionResult<ix, cas, ac>(event.get_result, &result);
  } else if (event.kind == SERVER_UPDATE_RESULT) {
    ActionResult result = {};
    server_UpdateActionResult<ix, cas, ac>(event.update_result, event.result_size, &result);
  } else if (event.kind == SERVER_START_GROUP) {
    index_start_group<ix>();
  }
}

-- Lets `n` events happen to a server, in order.
void Server.run<storage_index *ix, blob_map *cas, action_map *ac>(const server_event events[],
    uint64_t n) {
  for (uint64_t i = 0; i < n; i += 1) {
    Server.happen<ix, cas, ac>(events[i]);
  }
}
