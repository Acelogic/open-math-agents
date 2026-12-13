// End-to-end independent labelled count of length-three C7 zero-error codes.
// Risks: a missing small level, unverified planar cap, misweighting
// a periodic profile, a mistaken near wrap, using a transverse bound as
// an equality, double-counting growth orders, or a missing closure edge.
// Anchor a fixed direction, enumerate oriented heights without using the
// other directions for symmetry, grow towards the interior from both ends.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using B = uint64_t;
using Counts = array<int, 7>;
using Edges = array<uint8_t, 14>;
int pop(B x) { return __builtin_popcountll(x); }
int rownear(int r) { return (r | r << 1 | r >> 1 | r << 6 | r >> 6) & 127; }
int nearcyc(int i, int j) { return abs(i - j) <= 1 || abs(i - j) == 6; }
B illegal[49], all = (B(1) << 49) - 1;
B block(B s) {
  B r = 0;
  for (; s; s &= s - 1)
    r |= illegal[__builtin_ctzll(s)];
  return r;
}
vector<int> rows;
int path[6][128][128];
Edges images[49];
// All possible planar ten-sets, reduced by the subgroup of translations
// and the pair of axis reflections, without exchanging the axes.
map<B, int> types;
int nten = 0;
using Mover = array<unsigned char, 49>;
using Code = array<B, 7>;
map<B, vector<Mover>> normalize;
vector<Code> canonical;
Code shape;
void addplane(B s) {
  B maximum = 0;
  for (int x = 0; x < 7; x++)
    for (int y = 0; y < 7; y++)
      for (int a : {1, -1})
        for (int b : {1, -1})
          for (int order = 0; order < 2; order++) {
            Mover m;
            for (int i = 0; i < 49; i++) {
              int u = (x + 7 + a * (i / 7)) % 7, v = (y + 7 + b * (i % 7)) % 7;
              m[i] = order ? 7 * v + u : 7 * u + v;
            }
            B t = 0;
            for (B w = s; w; w &= w - 1)
              t |= B(1) << m[__builtin_ctzll(w)];
            if (t > maximum) {
              maximum = t;
              normalize[s].clear();
            }
            if (t == maximum)
              normalize[s].push_back(m);
          }
  ++nten;
  B tag = 0;
  for (int x = 0; x < 7; ++x)
    for (int y = 0; y < 7; ++y)
      for (int a : {1, -1})
        for (int b : {1, -1}) {
          B t = 0;
          for (B f = s; f; f &= f - 1) {
            int i = __builtin_ctzll(f);
            t |= B(1) << (7 * ((x + 7 + a * (i / 7)) % 7) +
                          (y + 7 + b * (i % 7)) % 7);
          }
          tag = max(tag, t);
        }
  ++types[tag];
}
void planes(int k, int first, int last, B s, int want) {
  if (k == 7) {
    if (!want)
      addplane(s);
    return;
  }
  for (int r : rows)
    if (!(rownear(last) & r) && !(k == 6 && (rownear(first) & r)) &&
        pop(r) <= want && want - pop(r) <= 3 * (6 - k))
      planes(k + 1, k ? first : r, r, s | (B(r) << (k * 7)), want - pop(r));
}
void setup() {
  for (int i = 0; i < 49; i++) {
    int y = i / 7, z = i % 7;
    for (int j = 0; j < 49; ++j)
      if (nearcyc(y, j / 7) && nearcyc(z, j % 7))
        illegal[i] |= B(1) << j;
    for (int j = 0; j < 7; j++) {
      if (y == j || y == (j + 1) % 7)
        images[i][j] = 1 << z;
      if (z == j || z == (j + 1) % 7)
        images[i][7 + j] = 1 << y;
    }
  }
  for (int r = 0; r < 128; r++)
    if (!((r & (r >> 1)) || ((r & 1) && (r & 64))))
      rows.push_back(r);
  assert(rows.size() == 29);
  for (int x : rows)
    for (int y : rows)
      path[0][x][y] = (rownear(x) & y) ? -99 : 0;
  for (int g = 1; g <= 5; ++g)
    for (int x : rows)
      for (int y : rows) {
        int s = -99;
        for (int mid : rows)
          if (!(rownear(x) & mid))
            s = max(s, pop(mid) + path[g - 1][mid][y]);
        path[g][x][y] = s;
      }
  // Each adjacent pair of rows uses at most 3 of 7 columns, hence
  // the planar cap is floor(7*3/2)=10.
  planes(0, 0, 0, 0, 10);
  assert(nten == 980);
}
struct Plane {
  B used, bad;
  Edges e;
  Plane(B set) : used(set), bad(0), e{} {
    for (B s = set; s; s &= s - 1) {
      int i = __builtin_ctzll(s);
      assert(!(illegal[i] & (s - 1) & s));
      bad |= illegal[i];
      for (int j = 0; j < 14; ++j)
        e[j] |= images[i][j];
    }
  }
};
Counts h;
// A representative differs from the forward generator's: orient
// a full crossing by the greatest sequence of layer populations.
// Then maximize the normalized ten-set and the ordered layers.
void collect(const Code &p) {
  Code line[3]{p, {}, {}};
  Counts sizes[3]{};
  for (int a = 0; a < 7; a++) {
    sizes[0][a] = pop(p[a]);
    for (B w = p[a]; w; w &= w - 1) {
      int i = __builtin_ctzll(w), b = i / 7, c = i % 7;
      ++sizes[1][b];
      ++sizes[2][c];
      line[1][b] |= B(1) << (7 * a + c);
      line[2][c] |= B(1) << (7 * a + b);
    }
  }
  Code best{};
  Counts high{};
  for (int d = 0; d < 3; d++)
    for (int j = 0; j < 7; j++)
      for (int e : {-1, 1}) {
        if (sizes[d][j] + sizes[d][(j + 7 + e) % 7] != 10)
          continue;
        Counts seq;
        for (int k = 0; k < 7; k++)
          seq[k] = sizes[d][(j + 7 + k * e) % 7];
        if (seq < high)
          continue;
        if (seq > high) {
          high = seq;
          best = {};
        }
        B ten = line[d][j] | line[d][(j + 7 + e) % 7];
        const auto &maps = normalize.at(ten);
        for (const auto &m : maps) {
          Code y{};
          for (int k = 0; k < 7; k++) {
            for (B x = line[d][(j + 7 + k * e) % 7]; x; x &= x - 1)
              y[k] |= B(1) << m[__builtin_ctzll(x)];
          }
          best = max(best, y);
        }
      }
  assert(best[0]);
  canonical.push_back(best);
}
long long ways, total;
int M;
int orbit;
bool fits(const Plane &p, const Plane &q, int gap, int need) {
  for (int r : {0, 7}) {
    int k = 0;
    for (int i = r; i < r + 7; ++i)
      k += path[gap][p.e[i]][q.e[i]];
    if (k < need * 2)
      return false;
  }
  return true;
}
// The assigned arc ends at indices lo-1 and hi+1.
// Its complement lo..hi is a free path with fixed boundary planes.
void grow(int lo, int hi, const Plane &left, const Plane &right, int leftmass);
void fill_plane(B freepts, int need, B chosen, int lo, int hi,
                const Plane &left, const Plane &right, int mass, bool goleft) {
  if (need == 0) {
    shape[goleft ? lo : hi] = chosen;
    if (lo == hi) {
      ++ways;
      // The first oriented pair need not be globally greatest. Use
      // every leaf for the total count but suppress such representatives.
      bool take = true;
      for (int a : {0, 7}) {
        for (int j = 0; j < 7 && take; j++) {
          int left = 0, right = 0;
          for (B r : shape) {
            if (a == 0) {
              left += pop((r >> (7 * j)) & 127);
              right += pop((r >> (7 * ((j + 1) % 7))) & 127);
            } else {
              constexpr B col = ((B(1) << 49) - 1) / 127;
              left += pop(r & (col << j));
              right += pop(r & (col << ((j + 1) % 7)));
            }
          }
          if (left + right == 10 && max(left, right) > h[0])
            take = false;
        }
      }
      if (take)
        collect(shape);
      return;
    }
    Plane middle(chosen);
    if (goleft)
      grow(lo + 1, hi, middle, right, mass);
    else
      grow(lo, hi - 1, left, middle, mass);
    return;
  }
  while (pop(freepts) >= need) {
    B b = freepts & -freepts;
    freepts ^= b;
    fill_plane(freepts & ~illegal[__builtin_ctzll(b)], need - 1, chosen | b, lo,
               hi, left, right, mass, goleft);
  }
}
void grow(int lo, int hi, const Plane &left, const Plane &right, int leftmass) {
  if (!fits(left, right, hi - lo + 1, leftmass))
    return;
  // Prefer the tighter interface. A unique choice is made at each node.
  int l = pop(all & ~left.bad) - h[lo], r = pop(all & ~right.bad) - h[hi];
  bool goleft = (pop(left.used) + h[lo] > pop(right.used) + h[hi]) ||
                ((pop(left.used) + h[lo] == pop(right.used) + h[hi]) && l <= r);
  int n = goleft ? h[lo] : h[hi];
  B avail = all & ~(goleft ? left.bad : right.bad);
  if (lo == hi)
    avail &= ~(left.bad | right.bad);
  fill_plane(avail, n, 0, lo, hi, left, right, leftmass - n, goleft);
}
int profiles = 0;
void work() {
  // Enumerate one maximally ordered pair (height, next height) among
  // all oriented full bands, and use the complete dihedral orbit size.
  vector<Counts> v;
  for (int a = 0; a < 7; a++)
    for (int s : {-1, 1}) {
      Counts t;
      for (int j = 0; j < 7; j++)
        t[j] = h[(a + 7 + j * s) % 7];
      v.push_back(t);
      if (t[0] + t[1] == 10 && t > h)
        return;
    }
  sort(v.begin(), v.end());
  orbit = unique(v.begin(), v.end()) - v.begin();
  ++profiles;
  for (auto [P, N] : types) {
    ways = 0;
    for (B x = P; x; x = (x - 1) & P)
      if (pop(x) == h[0]) {
        shape[0] = x;
        shape[1] = P ^ x;
        grow(2, 6, Plane(P ^ x), Plane(x), M - 10);
      }
    total += ways * orbit * N;
  }
  fprintf(stderr, "%d %d%d%d%d%d%d%d %d %lld\n", profiles, h[0], h[1], h[2],
          h[3], h[4], h[5], h[6], orbit, total);
}
void heights(int i, int n) {
  if (i == 7) {
    if (n == 0 && h[6] + h[0] <= 10)
      work();
    return;
  }
  if (i == 1) {
    h[1] = 10 - h[0];
    heights(2, n - h[1]);
    return;
  }
  for (int j = M - 30; j <= min(n, i ? 10 - h[i - 1] : 10); ++j) {
    h[i] = j;
    heights(i + 1, n - j);
  }
}
int main(int argc, char **argv) {
  M = argc > 1 ? atoi(argv[1]) : 33;
  assert(M == 32 || M == 33);
  setup();
  canonical.reserve(M == 32 ? 15000000 : 5000);
  if (argc == 3) {
    FILE *f = fopen(argv[2], "rb");
    assert(f);
    Code z;
    while (fread(z.data(), 8, 7, f) == 7)
      collect(z);
    fclose(f);
  } else
    heights(0, M);
  sort(canonical.begin(), canonical.end());
  canonical.erase(unique(canonical.begin(), canonical.end()), canonical.end());
  fprintf(stderr, "representatives %zu\n", canonical.size());
  assert(canonical.size() == (M == 32 ? 7266200 : 1016));
  for (auto &v : canonical)
    assert(fwrite(v.data(), 8, 7, stdout) == 7);
  if (argc == 3)
    return 0;
  fprintf(stderr, "N %d profiles %d planar classes %zu labelled %lld\n", M,
          profiles, types.size(), total);
  assert(total == (M == 33 ? 16672544 : 119617597736LL));
}
