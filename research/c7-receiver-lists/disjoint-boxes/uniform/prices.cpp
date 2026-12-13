// Assign integer prices directly to every raw code in the catalogue.
// Risks include orientation of residues modulo seven, repeated triples,
// integer overflow, malformed input and discarding equal-price pairs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>
using namespace std;
using I = int64_t;
using Mask = uint64_t;
constexpr int N = 7266200;
constexpr I unit = 32000000000000LL;
constexpr I ceiling = unit * 33 / 20;
int offset[343][343];
I t[343][343], beta;
int distance(int a, int b) {
  int d = abs(a - b);
  return min(d, 7 - d);
}
bool separated(int a, int b) {
  for (int m : {1, 7, 49})
    if (distance(a / m % 7, b / m % 7) > 1)
      return true;
  return false;
}
void table() {
  FILE *f = fopen("weights.bin", "rb");
  assert(f);
  assert(fread(&beta, sizeof(I), 1, f) == 1);
  assert(-1000LL * 1000000000000LL < beta && beta < 1000LL * 1000000000000LL);
  assert(fread(t, sizeof(I), 343 * 343, f) == 343 * 343);
  assert(fgetc(f) == EOF);
  fclose(f);
  for (int a = 0; a < 343; a++)
    for (int b = 0; b < 343; b++) {
      int w = 0;
      for (int m : {1, 7, 49})
        w += m * ((b / m % 7 - a / m % 7 + 7) % 7);
      offset[a][b] = w;
      bool valid = (a == 0 || separated(a, 0)) && (b == 0 || separated(b, 0)) &&
                   (a == b || separated(a, b));
      if (valid) {
        assert(t[a][b] == t[b][a]);
        assert(-10000000000000LL < t[a][b] && t[a][b] < 10000000000000LL);
      } else
        assert(t[a][b] == numeric_limits<I>::min());
    }
  for (int a = 0; a < 343; a++)
    for (int b = 0; b < 343; b++)
      assert(t[a][b] == t[offset[a][0]][offset[a][b]]);
}
I value(const int (&p)[32]) {
  // 32^3 summands each <10^13, then 32 terms of size <10^15.
  I s = 0;
  for (int i = 0; i < 32; i++) {
    const auto &dx = offset[p[i]];
    for (int j = 0; j < i; j++) {
      assert(p[i] != p[j] && separated(p[i], p[j]));
      const auto &row = t[dx[p[j]]];
      s += row[0];
      for (int k = 0; k < j; k++)
        s += row[dx[p[k]]];
    }
  }
  return 32 * (t[0][0] - beta) + 6 * s;
}
int main() {
  table();
  FILE *f = fopen("c32.bin", "rb");
  assert(f);
  Mask r[7];
  vector<pair<I, int>> a;
  a.reserve(N);
  for (int j = 0; j < N; j++) {
    assert(fread(r, 8, 7, f) == 7);
    int p[32], k = 0;
    for (int i = 0; i < 7; i++) {
      assert(!(r[i] >> 49));
      for (Mask u = r[i]; u; u &= u - 1) {
        assert(k < 32);
        p[k++] = 49 * i + __builtin_ctzll(u);
      }
    }
    assert(k == 32);
    a.emplace_back(value(p), j);
  }
  assert(fgetc(f) == EOF);
  fclose(f);
  sort(a.begin(), a.end());
  int m = 0;
  for (auto [q, i] : a) {
    if (q + a[0].first > 2 * ceiling)
      break;
    printf("%d %lld\n", i, (long long)q);
    m++;
  }
  fprintf(stderr, "%d eligible shapes of %d, least price numerator %lld\n", m,
          N, (long long)a[0].first);
  assert(m == 148521);
}
