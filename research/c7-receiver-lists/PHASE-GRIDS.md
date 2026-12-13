# Simultaneous full projections in local grids

A word $x\in(\mathbb Z/7)^n$ can be received as any point of $x+\{0,1\}^n$. For a zero-error code $C$ these boxes are disjoint. Write $U$ for their union, so $|U|=2^n|C|$. A grid $A=\prod_i A_i$ has an arbitrary set of allowed letters at each coordinate. Say that $P$ is **complete** for $D$ in this grid if the projection of $D\cap A$ onto $P$ is the whole $\prod_{i\in P} A_i$.

**Result for all lengths.** For $n>0$ one can retain a single subset $D\subseteq U$ after deleting fewer than $(2\cdot 3.311)^n$ points. **Every** grid meeting $D$ has a complete set of more than $n/24$ positions for $D$. For example, at $|C|\ge3.317^n$ the deleted fraction is below $(3311/3317)^n$. Choose any three pairwise nonadjacent letters at each position, subject to the grid meeting $D$. The combinations in the complete projection come from **distinct messages**, since one received box can meet such a grid in at most one point.

**Result for the systematic reduction.** Suppose there are $7^{53k}$ messages of length $86k$, with $53k$ data positions $R$ and $33k$ check positions $T$. The code may be nonlinear, and the statement holds even if it is not systematic. A single $D$ of relative size at least $1-3(20/21)^k$ works in every grid meeting it. For each such grid, the **same** complete set $P$ satisfies
$$
 |P|>11k/3,\qquad |P\cap R|>7k/6,\qquad |P\cap T|>k/12.
$$
The retained fraction bound is positive for $k\ge23$. The grid can be chosen after seeing $D$ and may depend on the point. In a grid of separated triples the code must supply at least $3^{\lfloor 11k/3\rfloor+1}$ messages. Singleton choices are allowed in the general statement. When using them, count only the unfrozen positions for variation. For instance, fixing the entire data output still forces more than $k/12$ positions of variation in any grid of separated triples on the checks through a retained point.

These results give necessary conditions for the [systematic route](https://github.com/lefttosolve2/open-math-agents/pull/241544). A [balanced example](PHASE-EXAMPLES.md) demonstrates why the relative-density and projection conclusions alone do not prove a strict capacity gap.

## Binary tests and the common subset

The local change of basis uses the same six-dimensional space as the [walk calculation](PHASE-WALKS.md). Indeed, write $f_i$ for the high broadcast column at $i$ in characteristic two. Their only relation is $\sum f_i=0$. The low column at $i$ is $f_i+f_{i-1}$. Thus the two columns span those indexed by a pair of adjacent letters. A shift of all letters exchanges the endpoint conventions.

Here is a proof for any $U\subseteq(\mathbb Z/7)^n$. Work over $\mathbb F_2$ with seven one-letter functions
$$
 h_0=\delta_0,\qquad h_j=\delta_j+\delta_0\quad(j\ne0).
$$
For a label $a$ let $H_a(x)=\prod_i h_{a_i}(x_i)$ and $Z(a)=\{i:a_i=0\}$. Given any family $J$ of labels, choose a largest $D\subseteq U$ with
$$
 \sum_{x\in D} H_a(x)=0\qquad(a\in J).
$$
The columns $(H_a(x))_{a\in J}$ for the omitted points are independent. A nonzero binary dependence could be added to $D$. In particular the deletion costs at most $|J|$ points, or more precisely the rank of these tests on $U$.

For local functions $g_i$ let $P(g)$ consist of the indices where $\sum_v g_i(v)=1$. Call these indices pins. The coefficients of $g_i$ in the displayed basis are its sum at index zero and $g_i(j)$ at each nonzero index $j$. Thus the label expansion of $\prod_i g_i$ uses only labels with
$$
 Z(a)\subseteq P(g),\qquad a_i=0\ \text{or}\ g_i(a_i)=1.
$$

## Obtaining a full projection

For a grid meeting $D$, choose functions $g_i$ supported on $A_i$ such that
$$
 \sum_{x\in D}\prod_i g_i(x_i)=1,
$$
minimizing $|P(g)|$. Such a choice exists by selecting just one point. Put $P=P(g)$. For any $i\in P$ we can replace $g_i$ by the singleton of **any** prescribed letter in $A_i$. Otherwise the sum of the old and new functions at $i$ would give a successful test with one fewer pin. The replacement keeps the minimum pin count. Repeat for all pins. Hence every assignment on $P$ occurs, in fact an odd number of times under the same remaining tests. On a grid of triples the unpinned tests each use exactly two letters.

At least one label in the expansion must have nonzero sum on $D$ and therefore lie outside $J$. Its zero set is contained in $P$ and is also complete. This argument works for all grids simultaneously.

For a binary grid, if all labels with at most $t$ zeros belong to $J$, every nonempty intersection with $D$ has at least $2^{t+1}$ points. With $s\le t$ positions frozen to singletons, the bound is $2^{t+1-s}$. More generally, each hit of a product test with $s$ pins has at least that many hits including itself. The test sum vanishes, so there is a second hit. Split on a coordinate distinguishing them, using two different singleton choices. Each child has at most one extra pin and an initial hit. Induction gives the bound.

## Counting labels

For a group $R$ of $m$ positions, let $J(R,t)$ consist of the labels with at most $t$ zeros there. For $0<q\le1$,
$$
 |J(R,t)| q^t
 \le \sum_a q^{|Z(a)\cap R|}
 =7^{n-m}(6+q)^m .
$$
Use all positions, $t=\lfloor n/24\rfloor$ and $q=6/23$. The exact inequality $(6+q)^{24}<(2\cdot 3311/1000)^{24}q$ gives the first result.

For the second result use the union of three label families. Each row bounds its own deletion cost by $[7^{53}2^{86}(20/21)]^k$. The inequality is checked by raising to the denominator of the threshold before rounding down.

| Group | $m$ | Threshold $t$ | $q$ |
|---|---:|---:|---:|
| All | $86k$ | $\lfloor11k/3\rfloor$ | $4/15$ |
| Data | $53k$ | $\lfloor7k/6\rfloor$ | $2/15$ |
| Checks | $33k$ | $\lfloor k/12\rfloor$ | $1/66$ |

The same union argument works for any collection of groups, including overlapping ones.

## A matching with an individually chosen grid at every point

For each $x\in U$ choose a grid $A(x)$ containing $x$. Each point can be assigned a **different** label $a(x)$ such that
* each nonzero $a_i(x)$ belongs to $A_i(x)$, and
* $Z(a(x))$ is complete for $U$ in $A(x)$.

To prove Hall's condition take any subfamily $W\subseteq U$. Let $J$ be the union of its allowable labels. If $|J|<|W|$, the common-subset argument on $W$ leaves a point $x\in D$. Using its grid in the expansion gives a label outside $J$ with both required properties, since $D\subseteq U$. This contradicts the choice of $J$.

In particular if $d(x)$ is the largest size of a complete projection in the grid chosen at $x$, then
$$
 \sum_{x\in U}q^{d(x)}\le (6+q)^n\quad(0<q\le1).
$$
The grids can minimize $d(x)$ separately. Using the full alphabet everywhere recovers the usual multivalued shattering count as a special case. For context see the [Karpovsky–Milman bound](https://www.ricam.oeaw.ac.at/files/reports/11/rep11-13.pdf) and [Optimal Multivalued Shattering](https://arxiv.org/abs/1109.1748). No priority claim is needed here.

## Verification

* [PhaseCore](disjoint-boxes/PhaseCore.lean) proves maximal parity selection, basis expansion and the exact 3.311 inequality. [PhaseBranch](disjoint-boxes/PhaseBranch.lean) proves the hit count.
* [PhaseGrid](disjoint-boxes/PhaseGrid.lean) verifies the minimal-pin argument. [PhaseOutputs](disjoint-boxes/PhaseOutputs.lean) proves the distinct-message application.
* [PhaseMatching](disjoint-boxes/PhaseMatching.lean) proves the matching and weight bound. [PhaseRegions](disjoint-boxes/PhaseRegions.lean), [PhaseBudget](disjoint-boxes/PhaseBudget.lean) and [PhaseSystematic](disjoint-boxes/PhaseSystematic.lean) check the simultaneous projection theorem and its numerical constants.

The [clean verifier](disjoint-boxes/phase_verify.py) covers these files and the [broadcast and walk](PHASE-WALKS.md). Use Python 3.10 or newer with assertions and a Lean 4.33.1 mathlib environment. Set `D` to the absolute path of the `disjoint-boxes` directory in this package. From the mathlib project run

```sh
out=$(mktemp -d)
python3 -I "$D/phase_walks.py" > "$out/phase-walks.json"
cmp "$out/phase-walks.json" "$D/phase-walks.json"
lake env python3 -I "$D/phase_verify.py" > "$out/phase-checks.json"
cmp "$out/phase-checks.json" "$D/phase-checks.json"
```

The verifier rebuilds the Lean sources in order in a fresh directory, checks the exact list of declarations and their axiom dependencies against the source receipts, and repeats the finite calculations. The [build record](disjoint-boxes/phase-checks.json) lists the checked sources. The asymptotic examples are written proofs with exact arithmetic checks.
