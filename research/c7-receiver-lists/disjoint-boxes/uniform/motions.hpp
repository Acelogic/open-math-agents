// Intersections in every relative position in the three-letter isometry group.
// Check cyclic indexing, axis order, direction of the coordinate map,
// self-intersection, partial words in the last 64-bit group, and all
// bit orders for every large-overlap candidate before use.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif
using namespace std;
using U = uint64_t;
using A = array<int, 32>;
struct alignas(16) Shape {
  U v[6]{};
  void put(int a) { v[a / 64] |= U(1) << (a % 64); }
  int overlap(const Shape &u) const {
#if defined(__aarch64__)
    auto x =
        vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vld1q_u64(v), vld1q_u64(u.v))));
    auto y = vcntq_u8(
        vreinterpretq_u8_u64(vandq_u64(vld1q_u64(v + 2), vld1q_u64(u.v + 2))));
    auto z = vcntq_u8(
        vreinterpretq_u8_u64(vandq_u64(vld1q_u64(v + 4), vld1q_u64(u.v + 4))));
    return vaddvq_u8(vaddq_u8(vaddq_u8(x, y), z));
#else
    int n = 0;
    for (int j = 0; j < 6; j++)
      n += __builtin_popcountll(v[j] & u.v[j]);
    return n;
#endif
  }
  bool owns(int a) const { return (v[a / 64] >> (a % 64)) & 1; }
};
constexpr int NG = 16464;
using namespace chrono;
Shape frames[NG];
uint16_t locs[NG][32];
// Full symmetry group of the three-letter code, no Mark symmetry.
uint16_t maps[NG][343];
void build() {
  int m[] = {1, 7, 49}, g = 0;
  do {
    for (int signs = 0; signs < 8; signs++)
      for (int shift = 0; shift < 343; shift++) {
        for (int y = 0; y < 343; y++) {
          int r = 0;
          for (int j = 0, w = 1; j < 3; j++, w *= 7) {
            int x = y / m[j] % 7, a = shift / w % 7;
            r += w * ((7 + a + (signs >> j & 1 ? -x : x)) % 7);
          }
          maps[g][y] = r;
        }
        ++g;
      }
  } while (next_permutation(m, m + 3));
  assert(g == NG);
}
A readone(FILE *f, int id) {
  U w[7];
  int n = 0;
  A a;
  assert(fseek(f, 56L * id, SEEK_SET) == 0);
  assert(fread(w, 8, 7, f) == 7);
  for (int q = 0; q < 7; q++)
    for (U v = w[q]; v; v &= v - 1) {
      assert(n < 32 && !(v >> 49));
      a[n++] = 49 * q + __builtin_ctzll(v);
    }
  assert(n == 32);
  return a;
}
void frame(const A &a) {
  for (int g = 0; g < NG; g++) {
    frames[g] = {};
    for (int i = 0; i < 32; i++) {
      locs[g][i] = maps[g][a[i]];
      frames[g].put(locs[g][i]);
    }
  }
}
