// What impl/OverheadTest.lean needs of the system and Lean does not have. Nothing here is proved, and the server does not link it.

#include <lean/lean.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif

// Has the system give this process, and those that it starts, no large pages from now on. Whether it did.
lean_object *rbe_pages_small(void) {
#if defined(__linux__) && defined(PR_SET_THP_DISABLE)
  return lean_io_result_mk_ok(lean_box(prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0) == 0));
#else
  return lean_io_result_mk_ok(lean_box(0));
#endif
}
