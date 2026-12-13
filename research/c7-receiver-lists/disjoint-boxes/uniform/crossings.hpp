// Fast necessary test for projected stacks of three consecutive levels.
// Check all 21 directions, include reversal, reflect and translate jointly.
// Equal hashes can add feasible cases only. Compare table regeneration and
// direct transforms of projections. Special-case empty middle unacceptable.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
namespace stacks {
using U = uint64_t;
static constexpr U ONE = 1, MASK = (ONE << 49) - 1;
static constexpr int N = 1 << 22;
int pop(U u) { return __builtin_popcountll(u); }
U mix(U a) {
  a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ULL;
  a = (a ^ (a >> 27)) * 0x94d049bb133111ebULL;
  return a ^ (a >> 31);
}
struct Orbit {
  U h;
  unsigned first;
  uint16_t n, rep;
};
Orbit dict[N];
unsigned place(U u) {
  unsigned j = mix(u) & (N - 1);
  while (dict[j].h && dict[j].h != u)
    j = (j + 1) & (N - 1);
  return j;
}
uint16_t poses[1 << 23];
unsigned tail = 0;
int reps = 0, filled = 0;
uint8_t maps2[392][49];
U moved[392][5][1024], comp[49];
int inverse[392];
U act(U u, int g) {
  auto t = moved[g];
  return t[0][u & 1023] | t[1][u >> 10 & 1023] | t[2][u >> 20 & 1023] |
         t[3][u >> 30 & 1023] | t[4][u >> 40];
}
void orbit(U a) {
  if (dict[place(a)].n)
    return;
  int id = ++reps;
  vector<pair<U, int>> q;
  for (int g = 0; g < 392; g++)
    q.emplace_back(act(a, g), g);
  sort(q.begin(), q.end());
  for (auto i : q) {
    auto &d = dict[place(i.first)];
    if (!d.n) {
      d.h = i.first;
      d.first = tail;
      d.rep = id;
      filled++;
    }
    assert(d.rep == id && tail == d.first + d.n &&
           tail < sizeof(poses) / sizeof(*poses));
    poses[tail++] = inverse[i.second];
    d.n++;
  }
}
void gen(U a, U rest, int k) {
  if (k >= 2)
    orbit(a);
  if (k >= 8)
    return;
  for (; rest; rest &= rest - 1) {
    int i = __builtin_ctzll(rest);
    gen(a | (ONE << i), rest & comp[i], k + 1);
  }
}
void setup() {
  int g = 0;
  for (int sw = 0; sw < 2; sw++)
    for (int a : {-1, 1})
      for (int b : {-1, 1})
        for (int w = 0; w < 49; w++) {
          for (int i = 0; i < 49; i++) {
            int x = i / 7, y = i % 7;
            if (sw)
              swap(x, y);
            int p = 7 * ((a * x + w / 7 + 7) % 7) + (b * y + w % 7 + 7) % 7;
            maps2[g][i] = p;
          }
          for (int j = 0; j < 5; j++)
            for (int i = 1; i < (j == 4 ? 512 : 1024); i++)
              moved[g][j][i] = moved[g][j][i & (i - 1)] |
                               (ONE << maps2[g][10 * j + __builtin_ctz(i)]);
          g++;
        }
  assert(g == 392);
  for (int p = 0; p < 392; p++) {
    int n = 0;
    for (int j = 0; j < 392; j++) {
      bool ok = true;
      for (int i = 0; i < 49; i++)
        if (maps2[p][maps2[j][i]] != i) {
          ok = false;
          break;
        }
      if (ok) {
        inverse[p] = j;
        n++;
      }
    }
    assert(n == 1);
  }
  for (int i = 0; i < 49; i++)
    for (int j = i + 1; j < 49; j++) {
      int a = abs(i / 7 - j / 7), b = abs(i % 7 - j % 7);
      if ((a >= 2 && a <= 5) || (b >= 2 && b <= 5))
        comp[i] |= ONE << j;
    }
  gen(0, MASK, 0);
  fprintf(stderr, "orbits %d, filled %d transforms %u\n", reps, filled, tail);
  assert(filled == 980 + 10388 + 63553 + 229908 + 486668 + 576856 + 346381);
}
U form(U l, U h, U r) {
  const auto &d = dict[place(h)];
  if (!d.n)
    return 0;
  U best = ~U(0);
  for (unsigned i = d.first; i < d.first + d.n; i++) {
    int t = poses[i];
    U a = act(l, t), b = act(r, t);
    if (a > b)
      swap(a, b);
    best = min(best, mix(a | (U(d.rep) << 49)) ^ mix(b));
  }
  return best;
}
void readrows(U *w, U (&rows)[3][7]) {
  for (int x = 0; x < 7; x++) {
    rows[0][x] = w[x];
    for (U u = w[x]; u; u &= u - 1) {
      int i = __builtin_ctzll(u), y = i / 7, z = i % 7;
      rows[1][y] |= ONE << (7 * x + z);
      rows[2][z] |= ONE << (7 * x + y);
    }
  }
}
void collect(U *w, vector<U> &out, int row) {
  U rows[3][7] = {};
  readrows(w, rows);
  for (auto &a : rows)
    for (int i = 0; i < 7; i++) {
      U l = a[(i + 6) % 7], h = a[i], r = a[(i + 1) % 7];
      auto k = form(l, h, r);
      assert(k && pop(l | h) == pop(l) + pop(h) &&
             pop(h | r) == pop(h) + pop(r));
      if (row % 1493 == 0) {
        for (int t = (row + i) % 7; t < 392; t += 11)
          assert(k == form(act(r, t), act(h, t), act(l, t)));
      }
      out.push_back(k);
    }
}
} // namespace stacks

namespace stacks {
constexpr unsigned bins = 1 << 22;
U present[bins];
void include(U key) {
  assert(key);
  unsigned j = key & (bins - 1);
  while (present[j] && present[j] != key)
    j = (j + 1) & (bins - 1);
  present[j] = key;
}
bool has(U key) {
  if (!key)
    return false;
  unsigned j = key & (bins - 1);
  while (present[j] && present[j] != key)
    j = (j + 1) & (bins - 1);
  return present[j] != 0;
}
void load() {
  setup();
  FILE *f = fopen("c32.bin", "rb");
  assert(f);
  U words[7];
  vector<U> rows;
  rows.reserve(21);
  for (int j = 0; j < 7266200; j++) {
    assert(fread(words, 8, 7, f) == 7);
    rows.clear();
    collect(words, rows, j);
    assert(rows.size() == 21);
    for (U u : rows)
      include(u);
  }
  assert(fgetc(f) == EOF);
  fclose(f);
  size_t count = 0;
  for (U i : present)
    count += i != 0;
  assert(count == 2358743);
  fprintf(stderr, "transverse fingerprints %zu\n", count);
}
} // namespace stacks
