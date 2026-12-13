// Enumerate a pair of adjacent 32-sets up to a simultaneous isometry
// and interchange. The common 16-set need not be the whole intersection.
// A stack absent from the table excludes the three layers. Include every
// survivor in plain text for independent verification.
#include "crossings.hpp"
#include "motions.hpp"
using I = long long;
constexpr I unit = 32000000000000LL;
constexpr I cap = unit * 33 / 20;
constexpr I penalty = unit * 17 / 10;
constexpr int N = 148521;
struct Section {
  U b[3][7]{};
  void add(int t) {
    for (int i = 0; i < 3; i++) {
      int s = i == 0 ? t / 49 : i == 1 ? t / 7 % 7 : t % 7;
      int cell = i == 0 ? t % 49 : i == 1 ? 7 * (t / 49) + t % 7 : t / 7;
      for (int j : {s, (s + 6) % 7})
        b[i][j] |= U(1) << cell;
    }
  }
};
A points[N];
Shape full[N];
Section sec[N];
I prices[N], eligible[6], alignment[6], tested[6], hits[6];
I choose(int n, int k) {
  I r = 1;
  for (int i = 0; i < k; i++)
    r = r * (n - i) / (i + 1);
  return r;
}
void input() {
  FILE *f = fopen("c32.bin", "rb"), *g = fopen("ratesort.txt", "r");
  assert(f && g);
  for (int i = 0; i < N; i++) {
    int id;
    assert(fscanf(g, "%d%lld", &id, &prices[i]) == 2);
    assert(id >= 0 && id < 7266200 && (i == 0 || prices[i] >= prices[i - 1]));
    assert(prices[i] > -8 * unit && prices[i] < 12 * unit);
    points[i] = readone(f, id);
    for (int x : points[i]) {
      sec[i].add(x);
      full[i].put(x);
    }
  }
  char extra;
  assert(fscanf(g, " %c", &extra) == EOF);
  fclose(g);
  fclose(f);
}
void process(int i, int j, int g, int e, const Section &a, unsigned common) {
  tested[e]++;
  Section h;
  const auto &b = sec[j];
  for (unsigned p = common; p; p &= p - 1)
    h.add(locs[g][__builtin_ctz(p)]);
  for (int d = 0; d < 3; d++)
    for (int s = 0; s < 7; s++) {
      U z = h.b[d][s];
      assert(!(z & ~(a.b[d][s] & b.b[d][s])));
      if (!stacks::has(stacks::form(a.b[d][s] ^ z, z, b.b[d][s] ^ z)))
        return;
    }
  ++hits[e];
  printf("%d %d %d %d\n", i, j, g, e);
  Shape middle;
  for (unsigned p = common; p; p &= p - 1)
    middle.put(locs[g][__builtin_ctz(p)]);
  for (int r = 0; r < 3; r++) {
    int n = 0;
    for (int y = 0; y < 343; y++) {
      bool pick =
          r == 1 ? middle.owns(y)
                 : (!middle.owns(y) && (r == 0 ? frames[g] : full[j]).owns(y));
      if (pick) {
        printf("%d ", y);
        n++;
      }
    }
    assert(n == 16);
    putchar('\n');
  }
}
void select16(int i, int j, int g, int e, const Section &a, unsigned keep,
              unsigned candidates, int drop) {
  if (!drop) {
    assert(__builtin_popcount(keep) == 16);
    process(i, j, g, e, a, keep);
    return;
  }
  // Pick the next one of the e discarded sites in increasing bit order.
  for (; __builtin_popcount(candidates) >= drop; candidates &= candidates - 1) {
    unsigned u = candidates & -candidates;
    select16(i, j, g, e, a, keep ^ u, candidates ^ u, drop - 1);
  }
}
int main() {
  stacks::load();
  build();
  input();
  for (int i = 0; i < N && prices[i] <= cap; i++) {
    frame(points[i]);
    for (int j = i; j < N; j++) {
      I delta = 2 * cap - prices[i] - prices[j];
      if (delta < 0)
        break;
      int max_extra = delta / (2 * penalty);
      assert(max_extra <= 5);
      for (int k = 0; k <= max_extra; k++)
        eligible[k]++;
      for (int g = 0; g < NG; g++) {
        int e = full[j].overlap(frames[g]) - 16;
        if (e < 0 || e > max_extra)
          continue;
        ++alignment[e];
        Section a;
        unsigned mask = 0;
        for (int k = 0; k < 32; k++) {
          int x = locs[g][k];
          a.add(x);
          if (full[j].owns(x))
            mask |= 1u << k;
        }
        assert(__builtin_popcount(mask) == 16 + e);
        select16(i, j, g, e, a, mask, mask, e);
      }
    }
    if (i % 500 == 0)
      fprintf(stderr, "anchor %d pairs %lld\n", i, eligible[0]);
  }
  for (int e = 0; e <= 5; e++) {
    assert(tested[e] == alignment[e] * choose(16 + e, e));
    fprintf(stderr, "e=%d eligible=%lld aligned=%lld splits=%lld pass=%lld\n",
            e, eligible[e], alignment[e], tested[e], hits[e]);
  }
}
