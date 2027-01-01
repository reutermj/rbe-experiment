module

public import CStyle
public import spec.external.reapi.Capabilities.Messages

/-! # What a server that says what it supports is

The rules for it are in `spec.external.reapi.Capabilities`. They need no other call, so this header does not build on the others. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

#header capabilities_server {
  -- All that a server's answer may depend on. What that is made of is up to the server.
  typedef struct capabilities_server capabilities_server;

  -- Says what the server supports. It changes nothing that a client can see.
  ServerCapabilities GetCapabilities(const capabilities_server *server);
}
