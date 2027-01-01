module

public import CStyle

/-! # Versions

The versions of REAPI itself, such as 2.11. Servers and clients say which ones they speak. -/

open CStyle.Ext.Api

public section

-- `build.bazel.semver.SemVer`. For 2.11, `major` is 2, `minor` is 11 and `patch` is 0.
--
-- Left out: `prerelease`, which is text for versions that are not released.
typedef struct {
  int32_t major;
  int32_t minor;
  int32_t patch;
} SemVer;

namespace SemVer

-- Whether version `a` is `b` or a later one: 2.11 is at least 2.9, and 3.0 is at least both.
bool is_at_least(SemVer a, SemVer b) {
  if (a.major != b.major) return a.major > b.major;
  if (a.minor != b.minor) return a.minor > b.minor;
  return a.patch >= b.patch;
}

end SemVer
