# How much local information can a sharp pair bound miss?

Let $G=(\mathbb Z/7)^n$, let $\tau=7\cos(\pi/7)/(1+\cos(\pi/7))$ be the Lovász number of the seven-cycle, and put $p=\tau/7$. A difference is **near** if every coordinate is $0,1$ or $-1$, and **far** otherwise. In a code, distinct words must have far differences. For a nonempty code $C$ put

$$
 f(x)=\#\{c\in C:c+x\in C\}/|C|.
$$

Consider all **real** even functions satisfying the following necessary conditions on this table.

* $f(0)=1$, $f\ge0$, and $f$ vanishes on all other near differences.
* $F_{xy}=f(x-y)$ is positive semidefinite. Its row sum $M=\sum_x f(x)$ is the objective.
* For every $A$ of size at most $t$ and value $v$ on $A$, $\sum_{x:x_A=v} f(x)=M/7^{|A|}$.

The last condition applies to codes uniform on those projections. The [translation construction](UNIFORM-TAGS.md) explains why this can be a useful restriction. Conversely even without any projection hypothesis every real code gives such a table for $t=0$.

**Theorem 1.** Suppose $n\ge2200$ and $22t\le7n$. The maximum is exactly $\tau^n$. It is attained by a table with

$$
                 \tfrac15 p^n\ \le f(x)\le\ \tfrac95 p^n
                 \qquad\text{at every far }x.
$$

**Theorem 2.** For the same $n,t$, prescribe an arbitrary even function with values in $[0,9p^n/5]$ on any symmetric set $S$ of far differences with $|S|p^n\le1/256$. The maximum remains $\tau^n$ and can be attained with $p^n/10\le f(x)\le19p^n/10$ everywhere else on the far set. In particular one may simultaneously **delete all nonzero differences of Hamming weight at most $33n/200$**, counting even the coordinates that differ by one.

**Theorem 3.** At objective $\tau^n$ even a weak three-point condition forces the absence of all single-position differences and of all differences of type $(3,1,0,\ldots,0)$ up to signs and permutations. Consequently **none** of the tables with the full lower bound in Theorem 1 has such an extension. Deleting just these entries cannot improve the pair bound, by Theorem 2. Whether a *different* optimal table extends is a separate question.

[Lean proofs and replay](#verification) cover all three theorems. The [integer version](FLAT-INTEGERS.md) concerns a slightly smaller score, exact counts, consistent samples of many messages and the translation construction. These results leave the [strict Shannon capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) open. In particular the existence of pair weights says nothing by itself about a matching code.

## Making the table nearly constant

All positivity statements below concern matrices of differences. Write $a=2\cos(\pi/7)-1$, $b=1-a^2$ and let

$$
 D=(1,0,a,b,b,a,0),\quad T=7\delta_0-1,\quad
 H=T-7(D-p),\quad L=\tau-1.
$$

In Lean the letter $p$ of this note is `PairSeed.u`. The two centered functions $T,H$ have zero sum. On near letters $H=L$, and on every letter $|H|\le3L/2$. The function $K=(1+H)/7$ equals $p$ on near letters and has magnitude at most $0.7p$ on far letters.

For $A\subseteq[n]$ abbreviate coordinate products by $T_A,H_A$ and set $\Delta_A=T_A-H_A$. The basic table is

$$
 f_0(x)=7^{-n}\left(\tau^n+\sum_A\Delta_A(x)\right)
       =p^n+\mathbf1_{x=0}-\prod_i K(x_i).
$$

It has the right values on near words and differs from $p^n$ by at most $0.7^j p^n$ at words with $j\ge1$ far letters. It has score $\tau^n$.

To check positive semidefiniteness, both $T-H$ and $(6/7)T+H$ are positive semidefinite. Indeed $D-p$ is a positive multiple of the cosine kernel at frequency three, and
$(7-\tau)T(x)=14\sum_{j=1}^3 (D(jx)-p)$.
The two inequalities persist for products $T_A,H_A$ by the Schur product theorem. More precisely, writing $L_A=(6/7)T_A+H_A$, for disjoint $A,B$ one has

$$
 7\Delta_{A\cup B}-\Delta_A T_B
  =\tfrac{49}{13}L_A\Delta_B+\tfrac{42}{13}\Delta_A L_B\succeq0.
$$

Adding $\Delta_A(T_B+H_B)$ gives $7\Delta_{A\cup B}+\Delta_A H_B\succeq0$.

## Enforcing the marginals

Put $\ell=t+5$. For each $k\le t$, inject the $k$-sets $A$ into $\ell$-sets $B(A)$ containing them. For each fixed $k$ the containment graph has left degree $\binom{n-k}{\ell-k}$ at least its right degree $\binom{\ell}{k}$, since $k+\ell\le n$. Hall's theorem applies. Replace $\Delta_A$ by

$$
          \Delta_A H_{B(A)\setminus A} / L^{\ell-k}.
$$

On all near words this has exactly the original value. Every surviving product contains centered factors on more than $t$ positions, hence sums to zero on every requested fiber. The constant supplies each marginal. At any $\ell$-set the total amount of $\Delta_B$ needed to maintain positivity is bounded by $\sum_{k=0}^t 7/L^{\ell-k}\le 7/16$. In particular the resulting table $f$ satisfies

$$
  7^n f\succeq R/2,\qquad R=\sum_{|A|>t}\Delta_A.
$$

Here and below the comparison is in positive semidefinite order. The pointwise error in the unnormalized table is bounded using $|\Delta_A|\le2\cdot6^{|A|}$. With $z=90/7$, it is at most

$$
  32\sum_{k\le t}\binom nk 6^k z^{t-k}
    \le 32 z^t(22/15)^n\le (32/400)\tau^n.
$$

The last step follows from $z^7(22/15)^{22}\le0.93\tau^{22}$ and $400(0.93)^{100}<1$. This proves the stated bounds on $f$. The upper bound is the usual Lovász test, applied to the difference matrix as in [FlatMaximum](disjoint-boxes/FlatMaximum.lean).

## Prescribing values on separated differences

For any position $i$ use the centered correction

$$
 J_i(x)=7^{-n}(1+T(x_i))\sum_{\substack{i\notin A\\|A|>t}}\Delta_A(x).
$$

This function is supported on $x_i=0$. It and its translates have zero sum on every requested fiber. Moreover $0\preceq 7^n J_i\preceq7R$. For each $A$ the term $T(x_i)\Delta_A$ costs at most $7\Delta_{A\cup\{i\}}$ by the product identity. The terms without $i$ and with $i$ use disjoint sets. It follows that $J_i\preceq14 f$.

Pointwise, $|J_i(x)-\mathbf1_{x=0}|\le3p^n$. On the slice $x_i=0$ the full subset sum on the other positions is a point mass of height $7^{n-1}$ minus $\prod_{j\ne i}(1+H(x_j))$, whose magnitude is at most $\tau^{n-1}$. Removing the small subsets costs at most $\tau^n/200$ by the same binomial bound. Multiply by $7/7^n$. Off the slice both terms vanish.

For each $z\in S$ choose a position $i(z)$ with $z_{i(z)}$ far. Write $h$ for the prescribed data. Solve

$$
      \sum_{z\in S} J_{i(z)}(x-z)c_z=f(x)-h(x),\qquad x\in S.
$$

In maximum row-sum norm the matrix is within $3|S|p^n$ of the identity. Its kernel is zero and $|c_z|\le2p^n$. To preserve evenness, subtract from $f$ the function

$$
       \tfrac12\sum_{z\in S}c_z(J_{i(z)}(x-z)+J_{i(z)}(x+z)).
$$

It agrees with $f-h$ on $S$ because the data and set are symmetric. It vanishes on all near words by the choice of $i(z)$. The cost outside $S$ is at most $6|S|p^{2n}$. For each positive semidefinite $J$, its averaged pair of opposite translates lies between $-J$ and $J$ in positive semidefinite order. This follows by applying the original quadratic form to the sum or difference of a vector and its translate. The total cost is therefore at most $14\sum_z |c_z|$ copies of $f$, less than one. This proves the interpolation assertion.

For the Hamming ball of radius $r$ use $\sum_{k\le r}\binom nk 6^k\le30^r(6/5)^n$. Since $30^{33}((6/5)p)^{200}<0.54$ and $0.54^{11}<1/256$, its far portion fits the budget. Other nonzero differences in the ball already have value zero.
## Why including three messages changes the test

For a code the matrix

$$
 A_{xy}=\frac1{|C|}\sum_{c\in C}\mathbf1_{c+x\in C}\mathbf1_{c+y\in C}
$$

satisfies $0\preceq A\preceq F$, entrywise $A\ge0$, $A_{xx}=A_{x0}=f(x)$, and $A_{xy}=0$ for nonzero near $y$. Indeed summing the outer products over all origins with the same divisor gives $F$, so the omitted origins give $F-A$. These are the only extra hypotheses used here.

Set $\beta=1/(a+1)$ and $G(y)=\prod_i g(y_i)$ for $g=(1,\beta,0,0,0,0,\beta)$. The standard Lovász dual $Y_{xy}=\tau^nG(x-y)-1$ is positive semidefinite. Since $f$ is zero at nonzero near differences, $\operatorname{tr}(FY)=7^n(\tau^n-M)$. At equality the traces for $A$ and $F-A$ must both be zero. Consequently $AY=0$, by factoring positive semidefinite matrices into Gram matrices. Evaluating the result first at the zero column and then at an arbitrary column gives

$$
                \sum_z A_{xz}G(z-y)=f(x) \qquad\text{for all }x,y .
$$

Fix $i$ and sum $A_{xz}\prod_{k\ne i}g(z_k)$ over $z_i=j$ to form $r_j$. Then $r_0=f(x)$ and $r_{\pm1}=0$. Testing $y$ supported at $i$ gives $r_j+\beta(r_{j-1}+r_{j+1})=f(x)$. Thus $r_2=af(x)$ and $r_3=bf(x)$. In the row with $j=x_i$, the term $z=x$ contributes $f(x)\prod_{k\ne i}g(x_k)$. Since $a<1$ and $b<\beta<1$, the conclusions of Theorem 3 follow, using evenness for negative signs.

## Local weighted inequalities

One can impose much more than bounds for a single small region. Here is a further consequence for $n\ge200000$, using the estimates checked in [flat_bounds.py](disjoint-boxes/flat_bounds.py). Let $B$ be a union of at most $1.00036^n$ regions. Each region may use a different projection onto $d\le0.741n$ coordinates with at most $2^{n-d}$ points in each fiber. For **every** real weight function $w$ on $B$, a single independent $D\subset B$ consisting entirely of far words satisfies

$$
             \sum_{x\in B\setminus\{0\}}w(x)f(x)\le\sum_{x\in D} w(x).
$$

One may adjoin zero to $D$. This says that the marginals on $B$ lie in the convex hull of the restricted code indicators with an origin. The code may depend on the weights and region. The assertion also holds for the modified tables from Theorem 2.

For a region label each fiber injectively with $2^{n-d}$ labels. Choose a uniform label and a random translate of a code of size $m_d$ in the projected space. Keeping words with that label in the translated code selects an independent set and covers each point with probability $1/R_j$, where $R_j=2^{n-d}7^d/m_d$. For $d=5k+r$ use $k$ copies of the [367-word code](disjoint-boxes/pair-five.txt) of [Polak and Schrijver](https://arxiv.org/abs/1808.07438) and one code of size $1,3,10,30,100$ according to the remainder. Then $m_d\ge(4/5)367^{d/5}$. For $R=\sum_j R_j$, the worst ratio occurs at the largest $d$. One has

$$
 R p^n\le \tfrac54\big[1.00036(2p)^{0.259}(\tau/367^{1/5})^{0.741}\big]^n<1/25.
$$

The bracket raised to 5,000 is below $0.914$. Choose a region in proportion to $R_j$ and use its random set. Every point has probability at least $1/R$. Discard near words and negative weights. Taking the mean proves the inequality, since $f\le 1.9p^n$ on the far set. [FlatCover](disjoint-boxes/FlatCover.lean) proves the general covering and weighted steps for the original table.

For edge cylinders, where $s=n-d\ge1$ positions are constrained to prescribed adjacent pairs, this also handles all small $d$. If $d>0.741n$, take $t=\lfloor 7n/22\rfloor$. Then $s\le t$, so the sum is exactly $(2/7)^s\tau^n=(2p)^s\tau^d\le\lfloor\tau^d\rfloor$. This last statement gives the scalar Lovász cap on a large cylinder.

## Verification

With Python 3.11 or later, Lean 4.33.1 and the corresponding mathlib environment, run from the research directory

```sh
python3 -I disjoint-boxes/flat_bounds.py > flat-arithmetic.json
cmp flat-arithmetic.json disjoint-boxes/flat-bounds.json
lake env python3 -I disjoint-boxes/flat_verify.py > flat-rebuilt.json
cmp flat-rebuilt.json disjoint-boxes/flat-checks.json
```

The [replay](disjoint-boxes/flat_verify.py) rebuilds 27 modules in a fresh directory, checking source hashes, dependencies and the axiom audit of 246 declarations, including 86 prior ones. The [receipt](disjoint-boxes/flat-checks.json) includes the hashes for the separate numerical checks. The Lean entry points are [optimum](disjoint-boxes/FlatMaximum.lean), [interpolate and eliminate](disjoint-boxes/FlatSparse.lean), [ball](disjoint-boxes/FlatDistance.lean), [the three-point constraints for codes](disjoint-boxes/FlatActual.lean), [contact](disjoint-boxes/FlatDual.lean), and [the obstruction](disjoint-boxes/FlatCross.lean). The probabilistic arguments about integer tables and the large-region specializations are analytic arguments with arithmetic checks outside Lean.
