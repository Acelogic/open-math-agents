# What three-message tables can certify for the seven-cycle

A code is a set of words over $\mathbb Z/7$ in which two different words must differ by $\pm2$ or $\pm3$ somewhere. Put
$$
  \tau=\vartheta(C_7)=\frac{7\cos(\pi/7)}{1+\cos(\pi/7)},\qquad p=\tau/7 .
$$

The [Left to Solve reduction](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) asks for a fixed base $0<b<\tau$ bounding codes at arbitrarily large lengths $n=7j!$ with every symbol used $j!$ times in each word. We prove an obstruction to doing this with the three-point conditions below. The capacity question remains open in this work.

**Result in Lean.** On all words of length $n\ge21$, the real three-point test has a feasible score at least $\tau^n/100$. On distinct balanced words at length $n=7m$, $m\ge20$, it has a feasible score at least
$$
                      \frac{\tau^n}{100(n+1)^7}.
$$
Every feasible score is at most $\tau^n$. For every $0<b<\tau$ the balanced test therefore admits a score **above** $b^{7j!}$ for **all** sufficiently large $j$. Every nonempty balanced code satisfies the test with its actual size. Both statements are checked in Lean. Replacing codes by these tables loses essential information even along the particular sequence in the reduction.

The [stronger arithmetic construction](THREE-INTEGERS.md) approaches the full unbalanced score in **relative** terms. Its pair counts are integral and its triple entries are rational. That argument is outside Lean. Neither construction supplies a code at its stated score.

## The test

For a word domain $V$ use real arrays $X_{ij}$ and $Y_{ijk}$, symmetric under all permutations of their indices, and a real score $M$. Write $Y_i$ for the matrix with entries $Y_{ijk}$ at row $j$, column $k$. Impose all of the following.

* $X_{ii}=1$, $X_{ij}\ge0$ and $X_{ij}=0$ for different words with only $0,\pm1$ differences.
* $Y_{ijj}=X_{ij}$ and $\max(0,X_{ij}+X_{ik}-1)\le Y_{ijk}\le X_{ij}$. In particular all triples containing a zero pair have zero weight.
* $\sum_j X_{ij}=M$ and $\sum_k Y_{ijk}=M X_{ij}$.
* $Y_i\succeq0$ and $X-Y_i\succeq0$ for every $i$. Adding gives $X\succeq0$.

These are [Law](disjoint-boxes/ThreeMoment.lean). They are related to three-point semidefinite methods in coding theory, such as the [nonbinary version of Gijswijt, Schrijver and Tanaka](https://diamhomes.ewi.tudelft.nl/~dgijswijt/papers/nonbinarycodes.pdf). The scope is the displayed list. In particular there is no assumption that every triple entry counts whole occurrences or that fourth moments exist.

For a nonempty code, apply a uniform translation on the full space or a uniform coordinate permutation on the balanced class. Each vertex has the same inclusion probability $d>0$. With $Z_i$ the inclusion indicators take
$$
  X_{ij}=\mathbb E[Z_i Z_j]/d,\qquad Y_{ijk}=\mathbb E[Z_i Z_j Z_k]/d .
$$
The matrix conditions follow by weighting $ZZ^\top$ by $Z_i$ and $1-Z_i$. The two sums use the exact size and all other conditions follow from the binary entries and separation. See [the regular-family lemma](disjoint-boxes/ThreeDistribution.lean) and [its balanced application](disjoint-boxes/ThreeCodes.lean). Symmetry of the ambient space can also be imposed on a feasible table by averaging over its automorphisms, since $M$ stays fixed.

## Constructing the tables

First allow repeated words. Index them by a finite group $W$ of order $N$, written additively and possibly noncommutative. Let $r:W\to(\mathbb Z/7)^n$ have fibers of size at most $k$, with $k\ge1$. Use the [one-letter kernel](disjoint-boxes/ThreeKernel.lean)
$$
 K=p+\mathbf1_0-D,\qquad D=(1,0,a_0,b_0,b_0,a_0,0),
 \quad a_0=2\cos(\pi/7)-1,\quad b_0=1-a_0^2 .
$$
Assume $\prod_i(K/p)(r(x)_i-r(y)_i)$ depends only on $x-y$, and write it as $h(x-y)$. Let $g=1-h$, $L=k/p^n$, $d=\sum_x h(x)$. Suppose $N\ge1000 k 5^n$.

Use counting measure throughout this section. Let $C_f u(x)=\sum_y f(x-y)u(y)$ and $\check u(x)=u(-x)$. We have
$$
   g(0)=0,\quad 0\le g\le2,\quad g=\check g,\quad
   \|C_h\|\le L,\quad d\le L,\quad \sum h^2\le N/1000,\quad 1000L\le N.
$$
Indeed $K/p=1$ on near letters $0,\pm1$, has magnitude at most $0.7$ otherwise and has squared sum at most five. The matrix of $K$ on differences lies between $-I$ and $I$ by [the two one-letter inequalities](disjoint-boxes/FlatPair.lean). Tensoring preserves this interval. Pulling back along $r$ costs at most $k$ in operator norm by Cauchy–Schwarz on each fiber. The same fiber count gives the bound on $\sum h^2$. See [pullback](disjoint-boxes/ThreePull.lean) and [the resulting estimates](disjoint-boxes/ThreeContract.lean).

### Fixing the row totals

The product $g(x)g(y)g(x-y)$ has the right zeros and symmetries but its row sum is $g(x)(N-2d+C_hh(x))$. Remove the last term with a single function $v$, solving
$$
   (C_g g)(x)v(x)+C_g(gv)(x)+C_g(\check{gv})(-x)=-C_hh(x) .
$$
Keeping both convolution terms is important on a noncommutative group.

Write $T$ for the linear operator on the left. Since $|C_hh(x)|\le\sum h^2$, the multiplier $C_g g$ is at least $3N/4$. Each convolution contributes at least $-L\sum(gv)^2$ when paired with $gv$, using reflection for the second one. Thus
$$
       \langle gv,Tv\rangle\ge (N/2)\sum g v^2 .
$$
A vector in the kernel has $gv=0$ and then $v=0$ by the strictly positive multiplier. Finite dimensionality gives a unique solution, and reflection makes it even. Pair the equation with $gv$ and use $\|C_h h\|_2\le L\sqrt N$, $\sum(gv)^2\le2\sum gv^2$, to obtain $N\sum gv^2\le8L^2$. In particular $\sum g|v|\le4L$. Each convolution term is at most $8L$ in absolute value, so the equation gives $|v|\le1/10$. See [invertibility](disjoint-boxes/ThreeLinear.lean) and [the estimates](disjoint-boxes/ThreeEstimates.lean).

We now have nonnegative triangle weights
$$
  D_{xy}=g(x)g(y)g(x-y)\left(1+v(x)+v(y)+v(x-y)\right),
  \qquad \sum_y D_{xy}=(N-2d)g(x).
$$
Here $D_{xy}$ denotes a matrix on the group, separate from the seven-letter vector $D$. It is invariant under swapping $x,y$ and replacing $(x,y)$ by $(-x,y-x)$. See [the triangle identities](disjoint-boxes/ThreeWeights.lean).
### Both matrix conditions

Set
$$
 a=\frac1{100L},\quad m'=a(N-d),\quad M=1+m',\quad
 b=\frac{a(m'-1)}{N-2d},\quad f=\mathbf1_0+ag .
$$
Then $0\le b\le2a^2$ and $M\ge N/(100L)$. With $F_{xy}=f(x-y)$ use
$$
   C=a\,\mathrm{diag}(g)+bD-a^2 gg^\top,\qquad A=ff^\top+C .
$$
The matrix $C$ has zero row sums and vanishes at row and column zero. On a triple of distinct vertices $0,x,y$, $A_{xy}=bD_{xy}$. Repeated entries are determined by $f$. The elementary bounds $D_{xy}\le6g(x)$ and $6b\le a$ give the entry inequalities together with symmetry and $f(x)\le1/2$ off zero. The pair and triple arrays are $X_{xy}=F_{xy}$ and $Y_{xyz}=A_{y-x,z-x}$.

For $w$ with $\sum g w=0$, put $u=gw$. Then
$$
 w^\top D w=\langle u,C_g u\rangle+2\langle vu,C_g u\rangle
                  +\langle u,C_{gv}u\rangle .
$$
Here $C_g u=-C_h u$ and $\|C_{gv}\|\le\sum g|v|\le4L$. Consequently $|w^\top D w|\le 7L\sum u^2\le14L\sum g w^2$. This yields $0\le w^\top Cw\le 2a\sum gw^2$. Subtracting the $g$-weighted mean preserves the left quadratic form and can only reduce the sum of weighted squares. Hence $0\preceq C\preceq 2a\,\mathrm{diag}(g)\preceq4aI$ on every vector. In particular $A\succeq0$.

For $F-A$, subtract $(f^\top w)e_0$ from any test vector. The quadratic form is unchanged since the two matrices have the same column at zero. On the new vector the rank-one term vanishes. The bound $F=I+a(\mathbf1\mathbf1^\top-C_h)\succeq(1-aL)I$ now suffices. See [the centered calculation](disjoint-boxes/ThreeQuad.lean), [the covariance estimate](disjoint-boxes/ThreeMatrix.lean), [the split](disjoint-boxes/ThreePositive.lean) and [the assembly](disjoint-boxes/ThreeTest.lean).

### Removing repeated vertices

On the full space take $W=(\mathbb Z/7)^n$ with $r$ the identity. Then $N=7^n$ and $k=1$, so $n\ge21$ suffices by [ThreeWhole](disjoint-boxes/ThreeWhole.lean).

On balanced words fix one balanced $x$ and take $W$ to be the permutation group of the coordinates, $r(w)=x\circ w$. The relative product condition follows by changing coordinates. Every balanced word occurs exactly $k$ times for the same $k\ge1$. The number of distinct balanced words is $N/k\ge 7^n/(n+1)^7$, by [maximality of the balanced class](disjoint-boxes/PairBalanced.lean). This is at least $1000\cdot5^n$ for $n\ge140$. See [the orbit calculation](disjoint-boxes/ThreeOrbit.lean) and [the size estimates](disjoint-boxes/ThreeBalanced.lean).

For each distinct word $i$ let $S_i$ be its fiber and let $B$ be the incidence matrix of the fibers. Use
$$
      X'=B^\top X B/k,\qquad Y'_i=B^\top\left(\sum_{x\in S_i}Y_x\right)B/k .
$$
All divisors are $k$. Inside a fiber $X$ is the identity. A nonzero triple cannot contain two distinct copies of the same word. This gives the repeated entries, and partitioning the sums gives both row identities. For distinct indices we use $kX_{xy}\le1/2$ and $kY_{xyz}\le X_{xy}$ before aggregation, so $X'_{ij}\le1/2$ and $Y'_{ijl}\le X'_{ij}$ afterward.

The important extra step is proving $R=X-\sum_{x\in S_i}Y_x\succeq0$. Each column indexed by $S_i$ is zero in $R$. For an arbitrary $u$ subtract $\sum_{x\in S_i}(Xu)_x e_x$ to obtain $w$, preserving the quadratic form of $R$. Since $X$ is the identity within that fiber, $(Xw)_x=0$ for all $x\in S_i$. Thus the rank-one part of each $Y_x$ contributes zero and
$$
           k w^\top Y_x w\le\tfrac12\|w\|^2\le w^\top X w ,
$$
by the same estimates above and $k\le L$. Sum over $x\in S_i$ and divide by $k$. This proves the missing matrix condition. See [the estimates for copies](disjoint-boxes/ThreeSmall.lean), [the whole-block proof](disjoint-boxes/ThreeBlock.lean) and [the result on distinct words](disjoint-boxes/ThreeDistinct.lean).

Finally, $X\succeq0$ and its diagonal and zeros give $M\le\tau^n$ by the [tensor upper certificate](disjoint-boxes/PairTheta.lean). For $0<b<\tau$, $(\tau/b)^n$ eventually dominates $100(n+1)^7$. [ThreeCofinal.obstruction](disjoint-boxes/ThreeCofinal.lean) states the failure of the proposed bound with exactly the factorial quantifiers for this test.

## An extra condition that rejects the construction

For any real function $c$ on a finite abelian group put
$$
   P(x)=\sum_z c(z)c(z+x),\qquad
   R(x,y)=\sum_z c(z)c(z+x)c(z+y).
$$
Then for **every pair of shifts** $u,v$,
$$
  \sum_{x,y}R(x,y)R(x+u,y+v)=\sum_z P(z)P(z+u)P(z+v).
$$
Expand the two sums defining $R$ and group the two origins by their difference $z$. The independent sums over $x,y$ give $P(z+u),P(z+v)$, and the origins contribute $P(z)$. See [ThreeCollision.shifted](disjoint-boxes/ThreeCollision.lean). The zero-shift case is a familiar higher additive energy identity, related to [Schoen and Shkredov](https://arxiv.org/abs/1110.2986).

In a code of size $M>0$ use its indicator $c$ and the table from uniform translations, $f=P/M$, $A=R/M$. In particular
$$
         \sum_{x,y} A_{xy}^2=M\sum_x f(x)^3\ \ge M .
$$
This equality uses the **same** code throughout. Further averaging over unrelated codes or rotations can lose it.

Suppose instead that $n\ge21$, $4\le M\le\tau^n$, $t=p^n$, $f(x)\le2t$ off zero and $A_{xy}\le16t^2$ for distinct $0,x,y$. In row zero the sum of squares is at most $1+2tM$. In row $x\ne0$ the two repeated entries contribute $2f(x)^2\le4tf(x)$, and the rest contribute at most $16t^2 M f(x)$. Consequently
$$
  \sum_{x,y} A_{xy}^2\le1+(6t+16t^2M)M\le1+M/2<M .
$$
Indeed $t\le2^{-n}$ and $t^2 M\le(5/6)^n$. [ThreeLoss](disjoint-boxes/ThreeLoss.lean) checks this estimate. [ThreeReject.witness](disjoint-boxes/ThreeReject.lean) gives full-space tables at the claimed rate violating the identity for every $n\ge21$. The [integer-pair construction](THREE-INTEGERS.md) fails it too, since $f(x)\le1.8t$ and $A_{xy}\le 4\cdot1.8t^2$ on the respective entries. This identifies missing information. Whether enforcing the identities rules out all high scores is a different question.

## Verification

From `disjoint-boxes` in a Lean 4.33.1 environment with the matching mathlib on `LEAN_PATH` run

```sh
python3 -I three_verify.py > replayed-three-checks.json
cmp replayed-three-checks.json three-checks.json
```

The [rebuild](disjoint-boxes/three_verify.py) checks 366 declarations across 45 files, including 203 in 29 new files. It compiles from source into an empty directory, checks hashes and compares all printed axiom lists against the records. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. [Recorded output](disjoint-boxes/three-checks.json).

The [independent rational example](disjoint-boxes/three_example.py) takes a rational one-letter approximation at length two and solves the marginal equations on all ten signed permutation classes. At score 8, full rational elimination on 49 vertices gives ranks 49, 40 and 48 for the pair, included and excluded matrices. This small calculation checks the construction separately from the large-length argument. [Output](disjoint-boxes/three-example.json).
