// TCP sockets for impl/Socket.lean, which says what each function does. Lean's own (Std.Async.TCP)
// pass every byte through one thread for all connections. Nothing here is proved.
//
// Everything is opened with CLOEXEC: the commands of actions must not get hold of connections.

#define _GNU_SOURCE

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <lean/lean.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

static lean_object *failed(void) { return lean_io_result_mk_error(lean_decode_io_error(errno, NULL)); }

static lean_object *done(void) { return lean_io_result_mk_ok(lean_box(0)); }

lean_object *rbe_socket_listen(uint32_t address, uint16_t port) {
  int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
  if (fd < 0) return failed();
  int on = 1;
  struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(address)};
  if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &on, sizeof on) < 0 ||
      bind(fd, (struct sockaddr *)&a, sizeof a) < 0 || listen(fd, 1024) < 0) {
    lean_object *error = failed();
    close(fd);
    return error;
  }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

lean_object *rbe_socket_port(uint32_t fd) {
  struct sockaddr_in a;
  socklen_t size = sizeof a;
  if (getsockname((int)fd, (struct sockaddr *)&a, &size) < 0) return failed();
  return lean_io_result_mk_ok(lean_box(ntohs(a.sin_port)));
}

lean_object *rbe_socket_accept(uint32_t fd) {
  int client;
  do client = accept4((int)fd, NULL, NULL, SOCK_CLOEXEC);
  while (client < 0 && (errno == EINTR || errno == ECONNABORTED));
  if (client < 0) return failed();
  int on = 1;
  setsockopt(client, IPPROTO_TCP, TCP_NODELAY, &on, sizeof on); // only a matter of speed
  // A peer that is gone without a word is noticed after a minute, whether anything is to come from it or not.
  int idle = 30, every = 10, tries = 3;
  unsigned int unanswered = 60000; // ms, for what was sent and not acknowledged
  if (setsockopt(client, SOL_SOCKET, SO_KEEPALIVE, &on, sizeof on) < 0 ||
      setsockopt(client, IPPROTO_TCP, TCP_KEEPIDLE, &idle, sizeof idle) < 0 ||
      setsockopt(client, IPPROTO_TCP, TCP_KEEPINTVL, &every, sizeof every) < 0 ||
      setsockopt(client, IPPROTO_TCP, TCP_KEEPCNT, &tries, sizeof tries) < 0 ||
      setsockopt(client, IPPROTO_TCP, TCP_USER_TIMEOUT, &unanswered, sizeof unanswered) < 0) {
    lean_object *error = failed();
    close(client);
    return error;
  }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)client));
}

lean_object *rbe_socket_connect(uint32_t address, uint16_t port, uint32_t seconds) {
  int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
  if (fd < 0) return failed();
  int on = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &on, sizeof on); // only a matter of speed
  struct timeval t = {.tv_sec = seconds};
  if (setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &t, sizeof t) < 0 ||
      setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &t, sizeof t) < 0) {
    lean_object *error = failed();
    close(fd);
    return error;
  }
  struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(address)};
  if (connect(fd, (struct sockaddr *)&a, sizeof a) < 0) {
    lean_object *error = failed();
    close(fd);
    return error;
  }
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

// Takes `buffer`, and uses its memory again if no one else has it and it is large enough.
lean_object *rbe_socket_recv(uint32_t fd, lean_object *buffer, size_t start, size_t max) {
  size_t size = lean_sarray_size(buffer);
  if (start > size) start = size;
  size_t kept = size - start;
  if (max > ((size_t)1 << 30)) max = (size_t)1 << 30;
  if (lean_is_exclusive(buffer) && lean_sarray_capacity(buffer) >= kept + max) {
    memmove(lean_sarray_cptr(buffer), lean_sarray_cptr(buffer) + start, kept);
  } else {
    lean_object *larger = lean_alloc_sarray(1, kept, kept + max);
    memcpy(lean_sarray_cptr(larger), lean_sarray_cptr(buffer) + start, kept);
    lean_dec(buffer);
    buffer = larger;
  }
  ssize_t n;
  do n = recv((int)fd, lean_sarray_cptr(buffer) + kept, max, 0);
  while (n < 0 && errno == EINTR);
  if (n < 0) {
    lean_object *error = failed();
    lean_dec(buffer);
    return error;
  }
  lean_sarray_set_size(buffer, kept + (size_t)n);
  return lean_io_result_mk_ok(buffer);
}

// Borrows `data`.
lean_object *rbe_socket_send(uint32_t fd, lean_object *data) {
  const uint8_t *bytes = lean_sarray_cptr(data);
  size_t left = lean_sarray_size(data);
  while (left > 0) {
    ssize_t n = send((int)fd, bytes, left, MSG_NOSIGNAL);
    if (n < 0 && errno == EINTR) continue;
    if (n < 0) return failed();
    bytes += n;
    left -= (size_t)n;
  }
  return done();
}

lean_object *rbe_socket_end(uint32_t fd) { return shutdown((int)fd, SHUT_WR) < 0 ? failed() : done(); }

lean_object *rbe_socket_abort(uint32_t fd) { return shutdown((int)fd, SHUT_RDWR) < 0 ? failed() : done(); }

lean_object *rbe_socket_close(uint32_t fd) { return close((int)fd) < 0 ? failed() : done(); }

// The end to read from in the upper half, and the one to write to in the lower. Neither waits.
lean_object *rbe_socket_patience(uint32_t fd, uint32_t seconds) {
  struct timeval t = {.tv_sec = seconds};
  if (setsockopt((int)fd, SOL_SOCKET, SO_RCVTIMEO, &t, sizeof t) < 0 ||
      setsockopt((int)fd, SOL_SOCKET, SO_SNDTIMEO, &t, sizeof t) < 0)
    return failed();
  return done();
}

lean_object *rbe_waker_new(void) {
  int fds[2];
  if (pipe2(fds, O_CLOEXEC | O_NONBLOCK) < 0) return failed();
  return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(uint32_t)fds[0] << 32 | (uint32_t)fds[1]));
}

// If the pipe is full, that wakes the reader just as well.
lean_object *rbe_waker_wake(uint32_t fd) {
  char byte = 0;
  while (write((int)fd, &byte, 1) < 0 && errno == EINTR) {}
  return lean_box(0);
}

lean_object *rbe_socket_wait(uint32_t fd, uint32_t wake, uint32_t seconds) {
  struct pollfd fds[2] = {{.fd = (int)fd, .events = POLLIN}, {.fd = (int)wake, .events = POLLIN}};
  int n;
  do n = poll(fds, 2, seconds == 0 ? -1 : (int)seconds * 1000);
  while (n < 0 && errno == EINTR);
  if (n < 0) return failed();
  char bytes[256];
  if (fds[1].revents != 0)
    while (read((int)wake, bytes, sizeof bytes) == sizeof bytes) {}
  return lean_io_result_mk_ok(lean_box(fds[0].revents != 0));
}
