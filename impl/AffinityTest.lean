module

import impl.Affinity

/-! What actions say of the setup that they share, as a story: two tests with the same tools, one whose tool changed, the second action
of a test, which has the variable and none of the files, and what is refused. `spec.claims.Affinity` has the properties: these are
the examples that the build cannot run as witnesses, and what is read for them. -/

open Affinity Messages

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

def digestOf (data : ByteArray) : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }

/-- Blobs by digest. -/
abbrev Blobs := List (Digest × ByteArray)

def store (data : ByteArray) : StateM Blobs Digest := do
  modify ((digestOf data, data) :: ·)
  return digestOf data

def directory (files : List (String × Digest)) (directories : List (String × Digest) := []) : StateM Blobs Digest :=
  store (encodeDirectory { files := (files.map fun (name, d) => (name, d, false)).toArray, directories := directories.toArray
                           symlinks := #[("link", "tool")] })

/-- The input root of a test called `name`, with its tools among its runfiles, and the digests of the tools. -/
def testRoot (name : String) (tool : String := "a tool") : StateM Blobs (Digest × List Digest) := do
  let tool ← store tool.toUTF8
  let other ← store "another".toUTF8
  let lib ← directory [("lib.so", other)]
  let main ← directory [("data.txt", ← store name.toUTF8), ("other", other), ("tool", tool)] [("libs", lib)]
  let runfiles ← directory [] [("_main", main)]
  let bin ← directory [(name, ← store "the test".toUTF8)] [(s!"{name}.runfiles", runfiles)]
  return (← directory [] [("bin", bin)], [lib, other, tool])

/-- The variable of a test called `name`: its tools, sorted. -/
def tools (name : String) : String :=
  ":".intercalate (["libs", "other", "tool"].map fun tool => s!"bin/{name}.runfiles/_main/{tool}")

def test : IO Unit := do
  let (((rootA, digests), (rootB, _), (rootC, _), command, namesAB, namesBC, many, large), blobs) :=
      Id.run <| StateT.run (s := ([] : Blobs)) do
    let a ← testRoot "a_test"
    let b ← testRoot "b_test"
    let c ← testRoot "a_test" (tool := "a tool that changed")
    -- A command with the variable of the first test.
    let named := putBytes (putBytes .empty 1 toolsName.toUTF8) 2 (tools "a_test").toUTF8
    let command ← store (putBytes (putBytes .empty 1 "/bin/true".toUTF8) 2 named)
    -- The same two files, under other names.
    let x ← store "x".toUTF8
    let y ← store "y".toUTF8
    let namesAB ← directory [("a", x), ("b", y)]
    let namesBC ← directory [("b", y), ("c", x)]
    -- As many directories as paths may be named, each unlike the others, and one that is said to be larger than may be read.
    let many ← directory [] (← (List.range maxPaths).mapM fun i => return (s!"d{i}", ← directory [(s!"f{i}", x)]))
    let large ← directory [] [("large", { hash := Sha256.hash "large".toUTF8, size_bytes := maxDirectoryBytes.toInt64 }),
      ("missing", { hash := Sha256.hash "missing".toUTF8, size_bytes := 1000 })]
    return (a, b, c, command, namesAB, namesBC, many, large)
  let blob? (d : Digest) : Id (Option ByteArray) := blobs.lookup d
  let say (properties environment : List (String × String)) (root : Digest) : Except String (Option Said) :=
    said (m := Id) blob? (pure false) properties.toArray environment.toArray root
  let key (properties environment : List (String × String)) (root : Digest) : IO (Option Key) := do
    match say properties environment root with
    | .ok said => return said.map (·.key)
    | .error e => throw (.userError s!"refused: {e}")
  let refused (what : String) (properties environment : List (String × String)) (root : Digest := rootA) : IO Unit := do
    match say properties environment root with
    | .ok _ => throw (.userError s!"not refused: {what}")
    | .error e => check (!e.isEmpty) "refused without a word"
  let named (name : String) := [(toolsName, tools name)]

  -- Two tests with the same tools have the same key, though their paths differ, and it is the hash of the tools' digests.
  let a ← key [] (named "a_test") rootA
  let b ← key [] (named "b_test") rootB
  check (a == some (.tools (Sha256.hash (hashed digests)))) "the key is not that of the digests"
  check (a == b) "two tests with the same tools have different keys"
  -- A tool that changed gives another key, and so do fewer tools.
  check ((← key [] (named "a_test") rootC) != a) "a tool changed, and the key did not"
  let fewer := [(toolsName, "bin/a_test.runfiles/_main/libs:bin/a_test.runfiles/_main/tool")]
  check (((← key [] fewer rootA) != a) && (← key [] fewer rootA).isSome) "fewer tools, and the same key or none"
  -- The contents are all that counts: the same tools named in another order, or one of them twice, have the same key, and so
  -- have the same contents under other names, which come in another order.
  let main := "bin/a_test.runfiles/_main"
  let turned := [(toolsName, s!"{main}/tool:{main}/libs:{main}/other:{main}/tool")]
  check ((← key [] turned rootA) == a) "the same tools in another order, and one twice, have another key"
  let ab ← key [] [(toolsName, "a:b")] namesAB
  check (ab == (← key [] [(toolsName, "b:c")] namesBC) && ab.isSome) "the same contents under other names have another key"
  -- A directory counts with all that is in it: here by its digest alone.
  let lib := [(toolsName, "bin/a_test.runfiles/_main/libs")]
  check ((← key [] lib rootA) == some (.tools (Sha256.hash (hashed (digests.take 1))))) "a directory is not a tool"

  -- The second action of a test has the variable and none of the files: it has no key, and is not refused. Nor has one whose variable
  -- names something that is not there, is a link, or is no path at all.
  check ((← key [] (named "a_test") rootB) == none) "a key for tools of which none is there"
  let partly := [(toolsName, s!"{tools "a_test"}:bin/a_test.runfiles/_main/nothing")]
  check ((← key [] partly rootA) == none) "a key though one tool is missing"
  for path in ["", "bin//a_test", "bin/a_test/", "/bin", "bin/a_test.runfiles/_main/link", "bin/a_test/more", "nowhere/tool"] do
    check ((← key [] [(toolsName, path)] rootA) == none) s!"a key for the path '{path}'"

  -- Bazel's key is the hash of what was sent, unless the tools say more: another one for another text, and none of tools.
  check ((← key [(keyName, "5F 1a")] [] rootA) == some (sentKey "5F 1a")) "Bazel's key is not that of what was sent"
  check ((← key [(keyName, "5f1a")] (named "a_test") rootB) == some (sentKey "5f1a")) "no tools, and not Bazel's key"
  check (sentKey "5f1a" != sentKey "5F 1a") "two texts have one key"
  check (sentKey "5f1a" != .tools (Sha256.hash (sentBytes "5f1a"))) "a key that was sent is one of tools"
  check ((← key [(keyName, "5f1a")] (named "a_test") rootA) == a) "the tools do not win over Bazel's key"
  check ((← key [] [] rootA) == none && (← key [(modeName, "exclusive")] [] rootA) == none) "a key from nothing"

  -- How it is to be used: preferred unless `affinity` says otherwise.
  let mode (properties : List (String × String)) : Option Mode := match say properties (named "a_test") rootA with
    | .ok (some said) => some said.mode
    | _ => none
  check (mode [] == some .preferred && mode [(modeName, "preferred")] == some .preferred) "not preferred"
  check (mode [(modeName, "exclusive")] == some .exclusive) "not exclusive"

  -- Refused: another value, a name twice, and too much.
  refused "another mode" [(modeName, "always")] []
  refused "another mode without a key" [(modeName, "")] [] rootB
  refused "two modes" [(modeName, "preferred"), (modeName, "preferred")] []
  refused "two keys" [(keyName, "a"), (keyName, "a")] []
  refused "two variables" [] (named "a_test" ++ named "a_test")
  let paths (n : Nat) := [(toolsName, ":".intercalate (List.replicate n "a"))]
  check ((← key [] (paths maxPaths) rootA) == none) "as many paths as are allowed are refused"
  refused "too many paths" [] (paths (maxPaths + 1))
  check ((← key [] [(toolsName, "".pushn 'a' maxBytes)] rootA) == none) "as many bytes as are allowed are refused"
  refused "too many bytes" [] [(toolsName, "".pushn 'a' (maxBytes + 1))]

  -- Each directory is read once for an action, however many paths lead through it: here a thousand times the same path, and
  -- then the three tools, which are in one directory.
  let counted (d : Digest) : StateM Nat (Option ByteArray) := do
    modify (· + 1)
    return blobs.lookup d
  let reads (environment : List (String × String)) (root : Digest) (gone := false) : Nat × Bool :=
    let (answer, count) := (said counted (pure gone) #[] environment.toArray root).run 0
    (count, answer matches .ok (some _))
  let same := [(toolsName, ":".intercalate (List.replicate maxPaths s!"{main}/tool"))]
  check (reads same rootA == (4, true)) s!"a path a thousand times is read as {reads same rootA}"
  check (reads (named "a_test") rootA == (4, true)) s!"three tools in one directory are read as {reads (named "a_test") rootA}"
  -- Only so many directories are read, and only so many bytes of them: an action whose paths lead through more is refused, and
  -- what is too large is not read. A directory that is missing counts as what its digest says, and is no reason.
  let each (n : Nat) := [(toolsName, ":".intercalate ((List.range n).map fun i => s!"d{i}/f{i}"))]
  check ((← key [] (each (maxDirectories - 1)) many).isSome) "as many directories as may be read are refused"
  refused "too many directories" [] (each maxDirectories) many
  check ((reads (each maxDirectories) many).1 == maxDirectories) "more directories are read than may be"
  refused "too large a directory" [] [(toolsName, "large/tool")] large
  check ((reads [(toolsName, "large/tool")] large).1 == 1) "a directory that is too large is read"
  check ((← key [] [(toolsName, "missing/tool")] large) == none) "a directory that is missing is a reason to refuse"

  -- An action's variables are those of its command. Without its command it has none, and is not refused for that.
  let action (command : Digest) : Action :=
    { command, inputRoot := rootA, timeout := none, doNotCache := false, platform := #[(keyName, "5f1a")] }
  check ((read (m := Id) blob? (pure false) (action command)).toOption == some (some { key := (a.getD (sentKey "")), mode := .preferred }))
    "an action does not say what its command does"
  let sent : Option Said := some { key := sentKey "5f1a", mode := .preferred }
  check ((read (m := Id) blob? (pure false) (action rootA)).toOption == some sent)
    "an action whose command does not decode, or is not there, is refused or has another key"
  -- Nor are the variables read of a command that is said to be larger than a command with all its paths is: here the same command
  -- under a digest that says so. It is not refused, as a worker would run it.
  let larger : Digest := { command with size_bytes := (maxCommandBytes + 1).toInt64 }
  let alsoLarger (d : Digest) : StateM Nat (Option ByteArray) := do
    modify (· + 1)
    return if d == larger then blobs.lookup command else blobs.lookup d
  let (answer, count) := Id.run ((read alsoLarger (pure false) (action larger)).run 0)
  check (answer.toOption == some sent && count == 0) "a command that is too large is read, or refused"
  let (_, count) := Id.run ((read alsoLarger (pure false) (action { larger with size_bytes := maxCommandBytes.toInt64 })).run 0)
  check (count == 1) "a command that is said to be as large as may be read is not read"
  -- For a caller who has left, nothing is read, and no path is looked up.
  check (reads (named "a_test") rootA (gone := true) == (0, false)) "paths are looked up for a caller who has left"
  let (answer, count) := Id.run ((read counted (pure true) (action command)).run 0)
  check (answer.toOption == some none && count == 0) "something is read for a caller who has left"
  IO.println "all as expected"

public def main : IO UInt32 := do
  try test; return 0
  catch e => IO.eprintln e; return 1
