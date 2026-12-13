// An independent integral evaluation of the square term.
// Decode ordered differences by enumerating all simultaneous sign orbits.
// Permute the coordinates and negate alternating pairs of differences.
// Build the 7^5 scalar product recursively from separate tables for the
// first and last arguments. No Gram rows or group blocks are supplied.
// Check coverage, free signs at zero, and overflow before using a result.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using I = __int128;
using Base = array<int, 5>;
using XY = pair<int, int>;
constexpr int Size = 25 * 25 * 25 * 25 * 25;
long long z[Size];
vector<XY> both;
int act[7][7], first[5][7], second0[5][7];
int neg(int i) { return (7 - i) % 7; }
XY norm(int i, int j) { return min(XY{i, j}, XY{neg(i), neg(j)}); }
int idx(Base v) {
  int n = 0;
  for (int j : v)
    n = 25 * n + j;
  return n;
}
void init() {
  for (int i = 0; i < 7; ++i)
    for (int j = 0; j < 7; ++j)
      if (XY(i, j) == norm(i, j))
        both.emplace_back(i, j);
  assert(both.size() == 25);
  for (int i = 0; i < 7; i++)
    for (int j = 0; j < 7; j++) {
      auto k = find(both.begin(), both.end(), norm(i, j)) - both.begin();
      assert(k < 25);
      act[i][j] = k;
    }
}
template <int J> I inner(int m, int n) {
  if constexpr (J == 5)
    return I(z[m]) * z[n];
  else {
    I s = 0;
    for (int u = 0; u < 7; u++)
      s += inner<J + 1>(25 * m + first[J][u], 25 * n + second0[J][u]);
    return s;
  }
}
void out(I n) {
  if (n < 0) {
    cout << '-';
    out(-n);
    return;
  }
  if (n >= 10)
    out(n / 10);
  cout << int(n % 10);
}
int main() {
  init();
  vector<Base> cases;
  for (int k = 0; k < Size; k++) {
    Base seq;
    int m = k;
    for (int j = 4; j >= 0; j--) {
      seq[j] = m % 25;
      m /= 25;
    }
    Base sorted = seq;
    sort(sorted.begin(), sorted.end());
    if (seq == sorted) {
      assert(cin >> z[k]);
      assert(-200000000000000LL < z[k] && z[k] < 200000000000000LL);
      cases.push_back(seq);
    } else {
      int h = idx(sorted);
      assert(h < k);
      z[k] = z[h];
    }
  }
  assert(cases.size() == 118755);
  for (auto seq : cases) {
    for (int j = 0; j < 5; j++) {
      auto [x, y] = both[seq[(3 * j + 2) % 5]];
      if (j % 2) {
        x = neg(x);
        y = neg(y);
      }
      for (int i = 0; i < 7; i++) {
        first[j][i] = act[x][i];
        second0[j][i] = act[y][i];
      }
    }
    out(inner<0>(0, 0));
    cout << '\n';
  }
}
