// What impl/Files.lean needs of a file system and Lean's library does not have. It says what each
// function does. Nothing here is proved.

#include <errno.h>
#include <lean/lean.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <unistd.h>

static lean_object *failed(void) { return lean_io_result_mk_error(lean_decode_io_error(errno, NULL)); }

// A string with a zero byte in it would end there for C.
static int has_zero(b_lean_obj_arg s) { return strlen(lean_string_cstr(s)) != lean_string_size(s) - 1; }

lean_object *rbe_files_symlink(b_lean_obj_arg target, b_lean_obj_arg path) {
  if (has_zero(target) || has_zero(path)) {
    errno = EINVAL;
    return failed();
  }
  if (symlink(lean_string_cstr(target), lean_string_cstr(path)) < 0) return failed();
  return lean_io_result_mk_ok(lean_box(0));
}

lean_object *rbe_files_read_link(b_lean_obj_arg path) {
  char target[PATH_MAX];
  ssize_t size = readlink(lean_string_cstr(path), target, sizeof target);
  if (size == (ssize_t)sizeof target) {
    errno = ENAMETOOLONG;
    size = -1;
  }
  if (size < 0) return failed();
  lean_object *bytes = lean_alloc_sarray(1, (size_t)size, (size_t)size);
  memcpy(lean_sarray_cptr(bytes), target, (size_t)size);
  return lean_io_result_mk_ok(bytes);
}

lean_object *rbe_files_read_some(b_lean_obj_arg handle, uint32_t max) {
  // A handle of Lean's is a FILE. Nothing else reads from this one, so its buffer is empty.
  int fd = fileno((FILE *)lean_get_external_data(handle));
  lean_object *bytes = lean_alloc_sarray(1, 0, max);
  ssize_t size;
  do size = read(fd, lean_sarray_cptr(bytes), max);
  while (size < 0 && errno == EINTR);
  if (size < 0) {
    int error = errno; // which freeing memory may change
    lean_dec(bytes);
    errno = error;
    return failed();
  }
  lean_sarray_set_size(bytes, (size_t)size);
  return lean_io_result_mk_ok(bytes);
}

lean_object *rbe_files_is_executable(b_lean_obj_arg path) {
  struct stat s;
  if (lstat(lean_string_cstr(path), &s) < 0) return failed();
  return lean_io_result_mk_ok(lean_box((s.st_mode & S_IXUSR) != 0));
}

lean_object *rbe_files_mode(b_lean_obj_arg path) {
  struct stat s;
  if (lstat(lean_string_cstr(path), &s) < 0) return failed();
  return lean_io_result_mk_ok(lean_box_uint32(s.st_mode & 07777));
}

lean_object *rbe_files_free(b_lean_obj_arg path) {
  struct statvfs s;
  if (statvfs(lean_string_cstr(path), &s) < 0) return failed();
  return lean_io_result_mk_ok(lean_box_uint64((uint64_t)s.f_bavail * s.f_frsize));
}

lean_object *rbe_files_free_files(b_lean_obj_arg path) {
  struct statvfs s;
  if (statvfs(lean_string_cstr(path), &s) < 0) return failed();
  // Some file systems have no limit, and say that there are none at all.
  return lean_io_result_mk_ok(lean_box_uint64(s.f_files == 0 ? UINT64_MAX : (uint64_t)s.f_favail));
}
