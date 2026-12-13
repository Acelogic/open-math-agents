// Anti-collision certificate for the few surviving three-layer slabs.
// Enumerate all completions of two transverse 32-bands from coordinates,
// without any representative table. Directed signs on the two projections,
// the wrap at level six and the choice of each outer layer all matter.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
using namespace std;
using U = uint64_t;
constexpr U plane = (U(1) << 49) - 1;
U conflict[49];
int count(U s) { return __builtin_popcountll(s); }
bool near0(int a, int b) { return abs(a - b) <= 1 || abs(a - b) == 6; }
void build() {
  for (int i = 0; i < 49; i++)
    for (int j = 0; j < 49; j++)
      if (near0(i / 7, j / 7) && near0(i % 7, j % 7))
        conflict[i] |= U(1) << j;
}
U exclude(U s) {
  U z = 0;
  for (; s; s &= s - 1)
    z |= conflict[__builtin_ctzll(s)];
  return z;
}
template <class F> void sets(U pool, int n, U a, const F &next) {
  if (n == 0) {
    next(a);
    return;
  }
  for (; count(pool) >= n; pool &= pool - 1) {
    int i = __builtin_ctzll(pool);
    sets(pool & ~conflict[i], n - 1, a | (U(1) << i), next);
  }
}
int row(U w, int y) {
  return int((w >> (7 * y)) | (w >> (7 * ((y + 1) % 7)))) & 127;
}
using Stack = array<U, 3>;
using Slab = array<array<int, 16>, 3>;
struct Choices {
  long long total = 0;
  set<int> reports;
};
map<pair<Stack, int>, Choices> cache;
const Choices &complete(Stack a, int band) {
  auto [pos, fresh] = cache.try_emplace({a, band});
  auto &out = pos->second;
  if (!fresh)
    return out;
  int left = count(a[0]), right = count(a[2]),
      remaining = 32 - left - right - count(a[1]);
  // All layers have size 2..8: the other six are three pairs with
  // at most ten in each pair. Enumerate the two layers on the ends
  // of the remaining arc. The middle two form an independent union.
  for (int i = max(2, remaining - 10 - (10 - left)); i <= min(8, 10 - right);
       i++)
    sets(plane ^ exclude(a[2]), i, 0, [&](U level3) {
      U free4 = plane ^ exclude(level3);
      int R = row(level3, band);
      for (int j = max(2, remaining - i - 10); j <= min(8, 10 - left); j++) {
        int k = remaining - i - j;
        if (k < 4 || k > 10)
          continue;
        sets(plane ^ exclude(a[0]), j, 0, [&](U level6) {
          U free5 = plane ^ exclude(level6);
          int base = R | (row(level6, band) << 21);
          sets(free4 | free5, k, 0, [&](U w) {
            U either = free4 & free5 & w, forced4 = w & ~free5;
            for (U t = either;; t = (t - 1) & either) {
              U level4 = t | forced4, level5 = w ^ level4;
              if (count(level4) >= 2 && count(level5) >= 2) {
                assert(!(level4 & ~free4) && !(level5 & ~free5));
                ++out.total;
                out.reports.insert(base | (row(level4, band) << 7) |
                                   (row(level5, band) << 14));
              }
              if (!t)
                break;
            }
          });
        });
      }
    });
  return out;
}
Stack fix_band(const Slab &s, int axis, int start) {
  Stack a{};
  for (int i = 0; i < 3; i++)
    for (int t : s[i]) {
      int x = t / 49, y = t / 7 % 7, z = t % 7;
      int u = axis == 0 ? x : y, v = axis == 0 ? y : x;
      if (u == start || u == (start + 1) % 7) {
        int q = 7 * v + z;
        assert(!(a[i] & conflict[q]));
        a[i] |= U(1) << q;
      }
    }
  assert(!(a[1] & exclude(a[0] | a[2])));
  return a;
}
int main() {
  build();
  int i, j, g, e, n = 0;
  while (scanf("%d%d%d%d", &i, &j, &g, &e) == 4) {
    Slab s;
    for (auto &a : s)
      for (int &t : a) {
        assert(scanf("%d", &t) == 1 && t >= 0 && t < 343);
      }
    // Two fixed choices suffice. A pass here means a disjoint pair of
    // report sets was found. Every actual extension has a common report.
    bool impossible = false;
    for (int t : {1, 4}) {
      const auto &a = complete(fix_band(s, 0, 0), t);
      const auto &b = complete(fix_band(s, 1, t), 0);
      bool meet = false;
      for (int u : a.reports)
        if (b.reports.count(u)) {
          meet = true;
          break;
        }
      if (!meet) {
        printf("%d %d %d %d -> %d %lld %lld %zu %zu\n", i, j, g, e, t, a.total,
               b.total, a.reports.size(), b.reports.size());
        impossible = true;
        break;
      }
    }
    assert(impossible);
    n++;
    fflush(stdout);
  }
  assert(n == 12 && feof(stdin));
}
