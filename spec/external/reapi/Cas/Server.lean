module

public import CStyle
public import spec.external.reapi.Cas.Messages

/-! # What a CAS server is

REAPI's rules hold for every correct server, so they are about any server and not about ours. The rules are in `spec.external.reapi.Cas`.

Below is a C header. A CAS server is anything that has these calls. Unlike in C, a rule may hold a server by value, though nobody knows
what is in the struct: it compares a server before and after a call.

To check a server of your own, write a model of it. `#provide` says which of its functions these are, `#property p of T` proves the rule
`p` of it, and `#check_api M of T` fails unless all rules of the module `M` are proved. `spec.model.service.Cas.Server` is ours. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

#header cas_server {
  -- All that a server knows at one moment, such as which blobs it has. What that is made of is up to the server.
  --
  -- Rules are about every value of a server's type. If some of those cannot occur, such as one with a blob that no upload could have
  -- stored, the server's `#provide` says so with `where`.
  typedef struct cas_server cas_server;

  -- Sends a blob, or the rest of one, to a client. It changes nothing that a client can see: a blob that goes meanwhile went before the
  -- call.
  rpc_code Read(const cas_server *server, ReadRequest request, ReadResponse *response);

  -- Takes a blob from a client, in `n` pieces.
  rpc_code Write(cas_server *server, const WriteRequest requests[], uint32_t n, WriteResponse *response);

  -- Says which of some blobs the server does not have. It changes nothing that a client can see, as for `Read`.
  FindMissingBlobsResponse FindMissingBlobs(const cas_server *server, FindMissingBlobsRequest request);

  -- The rest are not calls of REAPI, and no client can make them. Rules about what happens over time need them.

  -- A server that was just started, with nothing in it. Histories begin with it.
  cas_server new_server(void);

  -- How the server is after it dropped a blob. A server may do so to any blob at any time, also between two calls.
  void evict_blob(cas_server *server, Digest d);
}
