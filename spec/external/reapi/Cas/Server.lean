module

public import CStyle
public import spec.external.reapi.Cas.Messages

/-! # What a CAS server is

REAPI's rules hold for every correct server, so they are about any server and not about ours. The rules are in `spec.external.reapi.Cas`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A CAS server is anything that has these five. `Server` is all that it knows at one moment, such as which blobs it has. What that is made
of is up to the server.

A rule about `server` is about every value of `Server`, so the type has to leave out states that cannot occur: one in which a blob is stored
that no upload could have stored, say, breaks a rule that no client would see broken. Rules about `new` and what happened since have no
such need.

- `new` is a server that was just started, with nothing in it.
- `evict` is not a call. A server may drop any blob at any time, and this is how it is after that.
- The others are the calls that clients make.

It is Lean because C has no word for "any type". Each line says what goes in, one thing after another, and behind the last `→` what comes
out. Where a `Server` comes out, it is the server after the call. `Read` and `FindMissingBlobs` have none, as they change nothing that a
client can see: a blob that goes meanwhile went before the call. A response goes in as well, because C has the caller make room for it. `S`
is how the pieces of an upload are stored. -/
class cas_server (Server : Type) where
  new : Server
  evict : Server → Digest → void × Server
  Read : Server → ReadRequest → ReadResponse → rpc_code × ReadResponse
  Write : Server → {S : Type} → [CArray S WriteRequest] → S → uint32_t → WriteResponse → rpc_code × Server × WriteResponse
  FindMissingBlobs : Server → FindMissingBlobsRequest → FindMissingBlobsResponse

/-! So that C can call them: the number of arguments in `<>`, and which arguments are pointers that the call writes through, counted from 0.
For example, `Write<&server>(requests, n, &response)` writes the server, 0, and the response, 3. With a wrong number, nothing that calls it
compiles. -/

@[expose] def cas_server.evict.cModelParams := "1"
@[expose] def cas_server.evict.cRefs := "0"
@[expose] def cas_server.Read.cModelParams := "1"
@[expose] def cas_server.Read.cRefs := "2"
@[expose] def cas_server.Write.cModelParams := "1"
@[expose] def cas_server.Write.cRefs := "0,3"
@[expose] def cas_server.FindMissingBlobs.cModelParams := "1"
