# What projected pair counts can certify for the seven-cycle

**The [strict capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open.** This note characterizes a particular way of trying to prove it. Give the usual positive semidefinite pair matrix every row bound obtained by restricting any positions to adjacent pairs and projecting them away. Even with exact maximum code sizes in all smaller dimensions, the resulting optimum lies within a factor $4/3$ of taking the best individual projection bound and the Lovász bound. Combining all these restrictions cannot supply an extra exponential saving.

There is also an exact result. Start with the cap 1 for zero letters. At each subsequent length use the integer parts of the earlier optima as caps. Write
$\tau=7\cos(\pi/7)/(1+\cos(\pi/7))=3.317667207\ldots$.

| Smaller-length input | Length 1 | Length 2 | Length 3 | Length 4 | Every length $n\ge5$ |
|---|---:|---:|---:|---:|---:|
| Previous pair optima, rounded down | 3 | $21/2$ | 35 | $\tau^4$ | $\tau^n$ |
| Replace the length-three cap by 33 | 3 | $21/2$ | 33 supplied | $231/2$ | $\tau^n$ |

These entries describe a relaxation. In particular 35 is **not** a three-letter code. For the actual three-letter result and the five-letter construction see [Polak, Chapter 9](https://ir.cwi.nl/pub/30367/30367.pdf#page=136) and [Polak and Schrijver](https://arxiv.org/abs/1808.07438).

For $n\ge1440$, the same optimum $\tau^n$ holds even if we supply every true maximum through $\lfloor20n/27\rfloor$, using $\lfloor\tau^d\rfloor$ for the larger proper dimensions $d$. The [exact certificates and tail proof](PAIR-CERTIFICATES.md) give details. The [tensor application](PAIR-ENERGY.md) explains the connection to estimates of arithmetic errors.

## Problem and theorem

Let $G=(\mathbb Z/7)^n$. A difference is *near* if all coordinates belong to $\{0,1,-1\}$ and *far* otherwise. A code is a set of words with every distinct pair far. Let $\alpha_d$ be the largest size of a code at length $d$.

A cylinder $B$ fixes any $s\ge1$ positions to arbitrary edges $\{v_i,v_i+1\}$ and leaves $d=n-s$ positions free. Take caps $U_d\ge\alpha_d$. On any nonempty domain $S\subseteq G$, maximize $\sum_{x,y\in S}X_{xy}$ subject to

* $X$ real symmetric, positive semidefinite, entrywise nonnegative, of trace one,
* $X_{xy}=0$ for distinct near words,
* $\sum_{y\in S:x-y\in B} X_{xy}\le U_d X_{xx}$ for every row and every cylinder.

A nonempty code $C\subseteq S$ gives $X=1_C1_C^\top/|C|$ of score $|C|$. Two words in the same row restriction can only be separated in the free coordinates, so projection there is injective and gives a code. The formulation imposes no symmetry requirement on $X$.

Write $P(S,U)$ for the optimum and set
$$
 Z=\min\left(\tau^n,\ \min_{0\le d<n}(7/2)^{n-d}U_d\right),
$$
with the empty minimum omitted. Then
$$
 \boxed{\quad \frac34\,\frac{|S|}{7^n}Z\ \le\ P(S,U)\ \le\ Z.\quad} \tag{1}
$$
At $n=7m$ the balanced domain requiring exactly $m$ of each symbol has density at least $(7m+1)^{-7}$. This includes the factorial frequencies in the upstream target. We use the same global caps after restricting the domain. Smaller caps that depend on the particular face, the composition or the code are outside (1).

With exact $\alpha_d$ as input, $2\alpha_{d+1}\le7\alpha_d$ by averaging over a single edge. Hence the best individual projection uses $d=n-1$. Equation (1) does not exclude an improvement already present in those inputs.

## The upper bounds

Each difference belongs to exactly $2^s7^d$ of the $7^n$ translated cylinders with a fixed set of constrained positions, counting the choice of a translate on every free position as well. Sum the row bounds over translates and then rows. The score is at most $(7/2)^s U_d$.

The matrix $H$ on one letter has diagonal one, entries $1/(2\cos(\pi/7))$ on adjacent letters and zero elsewhere. Its Fourier eigenvalues show $H\succeq J/\tau$, where $J$ is all ones. Thus $H^{\otimes n}\succeq J/\tau^n$. Pair the two sides on $S$ with $X$. On the left only the diagonal survives, so the score is at most $\tau^n$. The Lean proof derives the same dual matrix from two rescalings of the one-letter kernel below.

## First nonzero difference

Put $a=2\cos(\pi/7)-1$, $b=1-a^2$, $r=a+b=(\tau-1)/2$, $u=\tau/7$, $p=2u$. In cyclic order use the difference kernel
$$
 D=(1,0,a,b,b,a,0).
$$
It is nonnegative, sums to $\tau$, and the sum on any edge is at most $r$. On an edge containing 0 the only contribution is 1 from 0. The matrix $D(x-y)-u$ is positive semidefinite. For example,
$$
 \sum_z(D(z-x)-u)(D(z-y)-u)=\frac{7-\tau}{2}(D(x-y)-u).
$$
These identities follow from $a^3+2a^2-a-1=0$.

For an active set $A$ of coordinates put $K_\varnothing=1$. Inspect a uniformly chosen coordinate $i\in A$. If $z_i=0$, recurse on $A\setminus\{i\}$. Otherwise return $D(z_i)u^{|A|-1}$. Define $K_A(z)$ to be the expected value. This is a nonnegative symmetric function with value one at zero and zero on every other near difference. Its sum on the active words is $\tau^{|A|}$ by induction. More importantly, writing $z=x-y$ gives
$$
 K_A(z)-u^{|A|}=\mathbb E_i\left[
  1_{x_i=y_i}\big(K_{A\setminus\{i\}}(z)-u^{|A|-1}\big)
  +u^{|A|-1}(D(z_i)-u)\right].
$$
Both terms are positive semidefinite. The equality indicator in the first term just separates the matrix into blocks. Thus $K_A(x-y)\succeq u^{|A|}J$ on every domain.

## Simultaneous cylinder estimate

For $s$ constrained and $d$ free active positions, the sum of $K_A$ on the cylinder is at most
$$
 B(s,d)=r\tau^d p^{\min(s,d)}. \tag{2}
$$
For no active positions this follows from $r>1$. For a constrained first position the contribution before averaging is at most $B(s-1,d)$ if the edge contains zero. Otherwise it is at most $r\tau^d p^{s-1}\le B(s-1,d)$. Thus the charge relative to $B(s,d)$ is at most 1 if $s>d$ and $1/p$ otherwise.

For a free first position the corresponding sum is at most
$$
 B(s,d-1)+(\tau-1)\tau^{d-1}p^s\le c B(s,d),
 \qquad c=\frac{1}{\tau p}+\frac2\tau .
$$
We have $c\le1$ and $1/p+c\le2$, the latter equivalent to $4\tau^2-11\tau-7\ge0$. When $s\le d$, there are at least as many free positions as constrained ones. Averaging the charges proves (2).

## Paying all the caps

Let $\eta=3Z/(4\tau^n)\in[0,3/4]$, and on $S$ take
$$
 X_{xy}=\frac{(1-\eta)1_{x=y}+\eta K_{[n]}(x-y)}{|S|}.
$$
Its score is at least $\eta u^n |S|$. It meets all requirements except possibly the row bounds. Nonnegativity allows us to estimate a restricted row using the full cylinder.

Write $L_d=10^{\lfloor d/2\rfloor}3^{d\bmod2}$. Products of a three-word code of length one and a ten-word code of length two show $U_d\ge L_d$. Since $(\tau p)^2\le10$ and $\tau p\le79/25$, we also have $(\tau p)^d\le(79/75)U_d$.

* If $d=0$ and the cylinder contains the origin, its mass before division by $|S|$ is exactly one. Otherwise it is at most $\eta r<1$.
* If $1\le d\le s$, the mass is at most $1-\eta+\eta r(\tau p)^d$. This is at most $1/4+(3/4)(29/25)(79/75)U_d\le U_d$ since $r<29/25$ and $U_d\ge3$.
* If $1\le s<d$, then $\eta\tau^d p^s\le3U_d/4$ by definition of $Z$. The mass is at most $1+3rU_d/4\le U_d$ since $U_d\ge9$.

This proves (1). Finally, at length $7m$ a largest composition class must be balanced. Otherwise mark a letter occurring more than $m$ times and change that occurrence to a letter occurring less than $m$ times. Marked words inject into the new class with its new letter marked. The new class must be larger, a contradiction. There are at most $(7m+1)^7$ classes.

## Verification

[PairActual.two_sided](disjoint-boxes/PairActual.lean) checks both bounds on the full space. [PairRelaxation.main](disjoint-boxes/PairRelaxation.lean) and [PairBalanced.balanced_score](disjoint-boxes/PairBalanced.lean) check the density and balanced versions. [PairProjection](disjoint-boxes/PairProjection.lean) covers the projection upper bound and the true-code embedding. [PairTheta](disjoint-boxes/PairTheta.lean) checks the Lovász upper bound. The construction runs through [PairSeed](disjoint-boxes/PairSeed.lean), [PairKernel](disjoint-boxes/PairKernel.lean), [PairBox](disjoint-boxes/PairBox.lean), [PairEstimate](disjoint-boxes/PairEstimate.lean) and [PairMixture](disjoint-boxes/PairMixture.lean).

Run `python3 -I disjoint-boxes/pair_verify.py` in a Lean 4.33.1 mathlib environment with `LEAN_PATH` set. The [rebuild receipt](disjoint-boxes/pair-checks.json) records the examined sources. The [finite and tail certificate](PAIR-CERTIFICATES.md) specifies the separate exact arithmetic argument.
