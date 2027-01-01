module

public import CStyle
public import spec.external.reapi.Digest

/-! # Actions

An action is a command to run, with the files that it needs. It is made of blobs that refer to one another: the `Action` names a `Command`
and the input root, a `Directory`, which names the files and directories in it.

What is here is what such a blob says. How it is encoded is not said, so that each way to read one is a function that nothing is known of:
what is proved holds whichever function it is. It also means that no example can show an action that runs. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What a blob says as an encoded REAPI `Action`. Not `valid` if it is none, or one that the server does not support.
--
-- Left out: `salt`, which only makes digests differ, and the properties of the platform to run on.
typedef lean struct {
  bool valid;
  Digest command_digest;
  Digest input_root_digest;
  bool has_timeout;        -- whether the next field is set
  int64_t timeout_seconds; -- rounded up, or down if it is below 0
  bool do_not_cache;
} action_message;

-- What a blob says as an encoded REAPI `Command`. Not `valid` if it is none, or one that the server does not support.
--
-- Left out: all else, such as its arguments. Nothing here says what running a command does.
typedef struct {
  bool valid;
} command_message;

-- What a blob says as an encoded REAPI `Directory`: the digests of the files in it, and of the directories in it. Not `valid` if it is
-- none.
--
-- Left out: names, symlinks, which files can be executed, and other properties of files.
typedef lean struct {
  bool valid;
  Digest files[];
  uint32_t n_files;
  Digest directories[];
  uint32_t n_directories;
} directory_message;

/-- What a blob says as an encoded `Action`. -/
opaque action_of (b : Blob) : action_message

/-- What a blob says as an encoded `Command`. -/
opaque command_of (b : Blob) : command_message

/-- What a blob says as an encoded `Directory`. -/
opaque directory_of (b : Blob) : directory_message
