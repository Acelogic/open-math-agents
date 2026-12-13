// Evaluate a group-invariant integer Gram matrix using only scalar
// products. A factor of 7, a transposed digit or a dropped sign class
// would invalidate the result. Fill all 25^5 entries exactly once and
// verify the diagonal and swap symmetry by direct construction.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using I = int64_t;
using Z = __int128_t;
using Word = array<int, 5>;
constexpr int N = 16807, L = 9765625, T = 118755;
I R[L];
int label(int a, int b) {
  if (!a)
    return min(b, 7 - b);
  if (a > 3)
    return label(7 - a, (7 - b) % 7);
  return 4 + 7 * (a - 1) + b;
}
int code(const Word &w, int radix) {
  int k = 0;
  for (int i : w)
    k = radix * k + i;
  return k;
}
void digit(int j, int &a, int &b) {
  if (j < 4) {
    a = 0;
    b = j;
  } else {
    a = 1 + (j - 4) / 7;
    b = (j - 4) % 7;
  }
  assert(label(a, b) == j);
}
using Row = array<I, N>;
void fillrow(Row &out, int w) {
  int k = N - 1;
  for (int a = 6; a >= 0; a--) {
    int j = label(w / 2401, a) * 25;
    for (int b = 6; b >= 0; b--) {
      int t = (j + label(w / 343 % 7, b)) * 25;
      for (int c = 6; c >= 0; c--) {
        int u = (t + label(w / 49 % 7, c)) * 25;
        for (int d = 6; d >= 0; d--) {
          int v = (u + label(w / 7 % 7, d)) * 25;
          for (int e = 6; e >= 0; e--)
            out[k--] = R[v + label(w % 7, e)];
        }
      }
    }
  }
  assert(k == -1);
}
void decimal(Z a) {
  if (a < 0) {
    putchar('-');
    a = -a;
  }
  if (a > 9)
    decimal(a / 10);
  putchar('0' + int(a % 10));
}
int main() {
  map<int, Row> first;
  map<int, vector<pair<int, int>>> tasks;
  vector<Z> ans(T);
  int n = 0, r = 0;
  for (int a = 0; a < 25; a++)
    for (int b = a; b < 25; b++)
      for (int c = b; c < 25; c++)
        for (int d = c; d < 25; d++)
          for (int e = d; e < 25; e++) {
            Word s{a, b, c, d, e}, x, y;
            long long z;
            assert(scanf("%lld", &z) == 1 && -200000000000000LL < z &&
                   z < 200000000000000LL);
            for (int j = 0; j < 5; j++)
              digit(s[j], x[j], y[j]);
            first.try_emplace(code(x, 7));
            tasks[code(y, 7)].push_back({code(x, 7), n++});
            do {
              R[code(s, 25)] = z;
              ++r;
            } while (next_permutation(s.begin(), s.end()));
          }
  char extra;
  assert(scanf(" %c", &extra) == EOF);
  assert(r == L && n == T && first.size() == 56);
  for (auto &q : first)
    fillrow(q.second, q.first);
  for (auto &q : tasks) {
    Row row;
    fillrow(row, q.first);
    for (auto [i, id] : q.second) {
      const auto &a = first.at(i);
      // abs(sum) < 16807 * (2e14)^2 < 7e32 < 2^127.
      Z value = 0;
      for (int j = 0; j < N; j++)
        value += Z(a[j]) * row[j];
      if (i == q.first)
        assert(value >= 0);
      ans[id] = value;
    }
  }
  for (auto x : ans) {
    decimal(x);
    putchar('\n');
  }
  fprintf(
      stderr,
      "Gram evaluated at %d representatives from %zu by %zu vector families\n",
      n, first.size(), tasks.size());
}
