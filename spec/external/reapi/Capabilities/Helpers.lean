module

public import CStyle
public import spec.model.service.Capabilities

/-! What the helper means that `spec.external.reapi.Capabilities` and other properties are written
with. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Versions compare by their major numbers, then the minor ones, then the patches.
bool prop_semver_at_least_compares_in_order(SemVer a, SemVer b) {
  bool patch = a.patch >= b.patch;
  bool minor = a.minor > b.minor || (a.minor == b.minor && patch);
  return semver_at_least(a, b) == (a.major > b.major || (a.major == b.major && minor));
}
