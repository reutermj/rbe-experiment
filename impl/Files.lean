module

public import Init.System.IO

/-! What Lean's library cannot do with files, in C: `impl/files.c`. What it does is trusted, and is only what the comments here say. -/

public section

namespace Files

@[extern "rbe_files_symlink"] private opaque symlinkRaw (target path : @& String) : IO Unit
@[extern "rbe_files_read_link"] private opaque readLinkRaw (path : @& String) : IO ByteArray
@[extern "rbe_files_is_executable"] private opaque isExecutableRaw (path : @& String) : IO Bool
@[extern "rbe_files_mode"] private opaque modeRaw (path : @& String) : IO UInt32
@[extern "rbe_files_free"] private opaque freeRaw (path : @& String) : IO UInt64
@[extern "rbe_files_free_files"] private opaque freeFilesRaw (path : @& String) : IO UInt64
@[extern "rbe_files_read_some"] private opaque readSomeRaw (file : @& IO.FS.Handle) (max : UInt32) : IO ByteArray

/-- What there is to read, up to `max` bytes, as soon as there is any: `IO.FS.Handle.read` waits for all of them. Empty at the end. Nothing
else may have read from the same handle. -/
def readSome (file : IO.FS.Handle) (max : UInt32) : IO ByteArray := readSomeRaw file max

/-- Makes a symbolic link at `path`, where nothing may be yet. -/
def symlink (target : String) (path : System.FilePath) : IO Unit := symlinkRaw target path.toString

/-- What the symbolic link at `path` holds. An error if that is not UTF-8. -/
def readLink (path : System.FilePath) : IO String := do
  let some target := String.fromUTF8? (← readLinkRaw path.toString)
    | throw <| .userError s!"the target of the link {path} is not UTF-8"
  return target

/-- Whether its owner may execute the file at `path`, which is not followed if it is a link. -/
def isExecutable (path : System.FilePath) : IO Bool := isExecutableRaw path.toString

/-- The permissions of the file at `path`, as numbers of `chmod`. A link is not followed. -/
def mode (path : System.FilePath) : IO UInt32 := modeRaw path.toString

/-- How many bytes may still be written where `path` is. -/
def free (path : System.FilePath) : IO UInt64 := freeRaw path.toString

/-- How many files may still be made there. -/
def freeFiles (path : System.FilePath) : IO UInt64 := freeFilesRaw path.toString

/-- Removes a directory and all below it, also where its owner took away the right to. Links are not followed. -/
partial def removeTree (path : System.FilePath) : IO Unit := do
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }
  for entry in ← path.readDir do
    if (← entry.path.symlinkMetadata).type == .dir then removeTree entry.path
    else IO.FS.removeFile entry.path
  IO.FS.removeDir path

end Files
