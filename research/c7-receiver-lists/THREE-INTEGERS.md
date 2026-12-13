# Almost the full Lovász score with integer pairs and consistent triples

This is a paper argument with [exact rational checks of the constants](disjoint-boxes/three_tilt.py). The [separate Lean theorem](THREE-POINTS.md) proves the exponential-rate obstruction on the full space and on distinct balanced words. The improvement here is on the **full** space and includes additional constraints.

Let $G=(\mathbb Z/7)^n$, $\tau=\vartheta(C_7)$, $N=7^n$, $U=\tau^n$, $p=\tau/7$, $t=p^n$. Take $n\ge200000$ and any integer
$$
              U/14\le M\le (1-\sigma)U,\qquad \sigma=0.9999^n .
$$
Use either row of the table.

| Deleted Hamming radius | Number $q$ of labels | $\eta$ |
|:--|:--|:--|
| $33n/200$ | $\lfloor1.001^n\rfloor$ | $0.997$ |
| $7n/50$ | $\lfloor1.03^n\rfloor$ | $0.915$ |

Call a difference permitted if some coordinate is $\pm2,\pm3$ and its Hamming weight exceeds the chosen radius. We construct all of the following together.

1. A translation-invariant rational solution of the [three-point conditions](THREE-POINTS.md#the-test) with score exactly $M$. Its pairs vanish at all nonzero forbidden differences. Its ordered pair counts $M X_{0x}$ are integers.
2. An exchangeable, translation-invariant joint law on $q$ labeled words with every pairwise difference permitted. Its restrictions give consistent samples of all smaller sizes. The two- and three-label difference distributions are exactly the normalized pair and triple entries of the same solution.
3. All proper edge cylinder caps $\sum_{x\in B} X_{0x}\le\lfloor\tau^D\rfloor$, where $D$ coordinates are free. The integer realizations on [the small unions of regions](FLAT-INTEGERS.md#integer-realizations-on-regions) hold as well.

The triples here are rational. In a code their ordered counts $M Y_{0xy}$ would have to be integers too. The joint law on $q$ labels does not give a joint law on $M$ labels. The result gives no lower bound on code size.

## A correction with small Fourier coefficients

Write $K=p+\mathbf1_0-D$ as in [the real construction](THREE-POINTS.md#constructing-the-tables), and $h=K/p$ on one letter. In this section the same letter $K$ also denotes its $7\times7$ matrix of differences. Set $P=K^{\otimes n}$, so $\|P\|\le1$ and $P_{xy}=t\prod_i h(x_i-y_i)$. Write $C_u=(u(x-y))_{x,y\in G}$, using **unnormalized** Fourier coefficients and the Euclidean operator norm.

The challenge is that the multiplier $1-\prod h$ can exceed one. A crude bound by its maximum costs too much in the matrix for triples through the origin. We modify it where that excess matters to the operator.

List even one-letter functions by their values at $0,1,2,3$. Use
$$
 L=(1,0,-0.408,-0.092),\qquad J=(0,1,0.037,0.411).
$$
For $b=0$ or $h$ define $R_b$ to be zero on $0,\pm1$ and $b-L-J$ on the remaining letters. For each word $x$ form the polynomial
$$
   H_b(x;z,w)=\prod_i \big(L(x_i)+zJ(x_i)+wR_b(x_i)\big).
$$
Define $h_*(x)$ as $\prod h(x_i)$ plus the sum of the coefficients of $H_0-H_h$ with $z$-degree at most $0.42n$ and $w$-degree at most $0.001n$. All cutoffs are rounded down.

For every character $\xi$ of one letter, direct substitution gives
$$
 |\widehat L(\xi)|+0.56|\widehat J(\xi)|\le1.623,\qquad
 |\widehat R_b(\xi)|\le2 .
$$
The four possible values in the first comparison are below $1.62177,1.62172,1.62093,1.61787$, respectively. Taking absolute values of coefficients in Fourier space with weights $0.56$ and $0.001$ gives
$$
 \|tC_{h_*}-P\|
 \le2\left[p\cdot0.56^{-0.42}1000^{0.001}(1.623+0.002)\right]^n
 \le 2\cdot0.99^n .                                      \tag{1}
$$

Let $j$ count far letters $\pm2,\pm3$ and $k$ count $\pm1$. The following spatial estimates are useful.
* If $j=0$, then $h_*=1$. If $1\le j\le0.001n$ and $k+j\le0.42n$, then $h_*=0$.
* For every $j\ge1$, $|h_*|\le0.76$, and also $|h_*|\le3\cdot0.83^j$.
* For $j\ge n/4$, $|h_*|\le0.7^{n/4}+2\cdot0.85^n$.

For the first two estimates, the sums of absolute one-letter coefficients on far letters are at most $0.83$ for $H_0$ and $0.77$ for $H_h$. This proves the geometric bound and handles $j>0.001n$ directly. For smaller $j>0$ take $w=1$. The near factors contribute $z^k$ and the far factors are $(z-1)J$ or $h+(z-1)J$. Thus if $k>0.42n$ the original product remains. Otherwise $h_*$ equals the tail of the far polynomial for $h$ minus that for zero, in degrees above $\lfloor0.42n\rfloor-k$. The tail vanishes when this cutoff is at least $j$. For $j=1$ the positive powers cancel. For $j\ge2$ with at least one $\pm2$ the bound is $0.77^j+0.074\cdot0.822^{j-1}$. If all far letters are $\pm3$ and $j\ge3$ use $0.576^j+0.822^j$. For two such letters the only possible nonzero tail has size $2|h(3)|J(3)$. These bounds give the claimed $0.76$. For the last estimate use $|L|+|J|\le0.503$ and $|R_b|\le1$ on each far letter. The truncation contributes at most $2\cdot1000^{0.001n}0.504^j$.

## Controlling the excess in the matrix norm

Write $e=\max(0,-h_*)$ and $W=\mathrm{diag}(1+e)$. Only the negative part of $h_*$ is used. For
$$
     V=\mathrm{diag}(1,1.01,0.85,0.85,0.85,0.85,1.01)
$$
we have $K V K\preceq1.00396 I$. For an exact check, use $a_0=0.8019377$, $b_0=1-a_0^2$, $p_0=3.317667/7$ as rational approximations in $K_0$. The [one-letter enclosures](disjoint-boxes/PairSeed.lean) give $\|K-K_0\|<0.000003$ by the absolute row sum. Every pivot of $1.00395I-K_0 V K_0$ is positive by rational elimination. The perturbation costs less than $0.00001$. See [the pivots and Fourier bounds](disjoint-boxes/three-tilt.json).

If $e(x)>0$ and $j\le0.001n$, then $k>0.419n$. Otherwise the geometric bound for $j>0.001n$ suffices. Hence
$$
 \mathrm{diag}(e)\preceq3\cdot0.83^{0.001n}I+
                   3\cdot1.01^{-0.419n} V^{\otimes n},
 \quad
 \|P\,\mathrm{diag}(e)P\|\le6\cdot0.99984^n .
$$
Put $\epsilon=6\cdot0.99984^n$. Squaring $\sqrt W P\sqrt W$ gives
$\sqrt W P^2\sqrt W+\sqrt W P\,\mathrm{diag}(e)P\sqrt W$.
The first summand has norm $\|PWP\|\le1+\epsilon$ by equality of the two squared singular norms. The second has norm at most $2\epsilon$. Consequently, for any diagonal $0\le Q\le(1+\gamma)W$ with $\gamma\ge0$,
$$
              \|\sqrt Q P\sqrt Q\|\le(1+\gamma)(1+3\epsilon).       \tag{2}
$$
This uses multiplication on both sides by the diagonal contraction from $(1+\gamma)W$ to $Q$. The constants leave room since $(0.99984/0.9999)^n<10^{-5}$.
## Integer pair counts

Use $g_0=1-h_*$ on the permitted differences and zero elsewhere. The extra deleted set $S$ of far words in the Hamming ball satisfies $t|S|\le\eta^n$ by the binomial estimate in [the integer-pair proof](FLAT-INTEGERS.md#start-from-a-real-table-with-holes). Denote by $\mathbf J$ the all-ones matrix. From (1),
$$
 \|t(C_{g_0}-\mathbf J)+P\|\le 2\cdot0.99^n+2\eta^n .
$$
The constant direction gives $|\lambda-1|\le2/U$ for $\lambda=N^{-1}\sum_x g_0(x)$. In particular $g_0/\lambda$ has mean one and the same zeros.

Set $A(0)=M$ and start the remaining integer counts at the real values
$M(M-1)g_0(x)/(N\lambda)$. Round using [the reflected scheme](FLAT-INTEGERS.md#rounding-exactly). In detail, take floors on representatives of the nonzero opposite pairs, use the integer leftover on those representatives as the number of independent draws proportional to the remainders, then reflect. Zero leftover requires no draws. Require the **two-sided** Fourier error to be at most $0.01 M\cdot 0.81^n$ and the entry error to be at most $n+1$. The [bounded-draw estimate](https://doi.org/10.1080/01621459.1963.10500830) with both tails and the falling-factorial bound give total failure probability at most $2N e^{-10n}+N/n!<1$, using exactly the same lower bound $M\ge U/14$. The [rational checks](disjoint-boxes/flat_bounds.py) for those estimates apply here. Thus $A$ is even and nonnegative, has sum $M^2$, and preserves every prescribed zero.

Put
$$
 a=(M-1)/N,\qquad g(0)=0,\qquad
 g(x)=N A(x)/(M(M-1))\quad (x\ne0),\qquad f=\mathbf1_0+a g .
$$
Thus $f=A/M$ and $\bar g=1$, where bars denote uniform means. The pointwise rounding error in $g$ relative to $g_0/\lambda$ is at most $392(n+1)(7/\tau^2)^n\le0.915^n$. The normalization costs at most $5/U$. We obtain
$$
   1/5\le g\le1.8\ \text{on permitted differences},\qquad
   |g-1|\le10\eta^n\ \text{when }j\ge n/4,\qquad
   Q=\mathrm{diag}(g)\preceq(1+10\eta^n)W .
$$
Write $B=C_g-\mathbf J$, $c=(M-1)/U$. On the orthogonal complement of the constant vector the two-sided Fourier bound gives
$$
               aB=-c P+E,\qquad
               \|E\|\le 10\max(0.99,\eta)^n .                       \tag{3}
$$
Indeed, before rounding divide the estimate for $g_0$ by $\lambda$ and multiply by $c$, retaining an error $c|1-1/\lambda|$ on $P$. Rounding adds at most $0.01\cdot0.81^n$. In particular $a\|B\|\le1$, since $B$ kills constants. The pair matrix $F=C_f=I+a C_g$ has eigenvalue $M$ on constants and satisfies $F\succeq(\sigma/2)I$ everywhere.

## Getting the exact third marginal

Here $u*v$ denotes convolution with **uniform averaging**, so the operator $g*$ is $C_g/N$. Norms on functions in this section are normalized by the uniform probability measure. A uniformly chosen word has $j<n/4$ with probability at most
$\varepsilon=0.81^n$ by $4^{n/4}\mathbb E4^{-j}=(4^{1/4}4/7)^n$.
All forbidden differences belong to this exceptional set. Thus
$$
 \|g-1\|_2\le\delta=11\eta^n,\qquad r=g*g,\qquad
 \|r-1\|_\infty\le\delta^2,\qquad
 \|r-1\|_2\le\delta/(M-1).
$$
For the last two estimates use $r-1=(g-1)*(g-1)$, Cauchy–Schwarz and $a\|B\|\le1$.

Solve the rational linear system
$$
 T\phi=r\phi+2g*(g\phi)=1-r .
$$
For $T_0 u=u+2\overline{gu}$ the inverse is $u\mapsto u-\tfrac23\overline{gu}$. It has norm at most two on both $L^\infty$ and $L^2$, since $\|g\|_2\le\sqrt{1+\delta^2}$. In both norms $\|T-T_0\|\le\delta^2+3.6\delta\le5\delta$ by the convolution inequality. The geometric series for the inverse gives a unique rational solution, even by reflection, with
$$
           \|\phi\|_\infty\le3\delta^2,\qquad
           \|\phi\|_2\le 3\delta/(M-1) .
$$
Then the symmetric, translation-invariant three-label density at $(0,x,y)$ is
$$
   H(x,y)=g(x)g(y)g(x-y)(1+\phi(x)+\phi(y)+\phi(x-y)).
$$
Indeed averaging in $y$ gives exactly $g(x)$ by the equation. It is positive on every permitted triple and zero elsewhere.
## The two positive semidefinite matrices

Use $X_{xy}=f(x-y)$ and $Y_{zxy}=T_{x-z,y-z}$ with
$$
 T_{xx}=T_{0x}=T_{x0}=f(x),\qquad
 T_{xy}=b H(x,y)\ \text{otherwise},\qquad b=(M-1)(M-2)/N^2 .
$$
The notation $T_{xy}$ now refers to this moment matrix. Symmetry and the two exact row sums follow immediately, since $2f(x)+bN g(x)=M f(x)$ off zero. The entry bounds on distinct triples use $H(x,y)\le4g(x)$, $4b\le a$, and $2\cdot1.8a<1$. Repeated entries satisfy the bounds directly.

The covariance $C=T-ff^\top$ vanishes in row and column zero and has zero row sums. For a vector $w$ with $\sum gw=0$ put $v=gw$ and $D=a\sum g w^2$. Return to counting measure. Since $C=aQ+bH-a^2gg^\top$ as matrices,
$$
 w^\top Cw=D+b\big[v^\top C_g v+
       2\langle\phi v,C_g v\rangle+v^\top C_{g\phi}v\big].
$$
The leading term in brackets is the important one. Set $u=\sqrt Q w$ so $v=\sqrt Q u$. By (2), (3), $\sum v=0$ and $b/a^2\le1$,
$$
 |b v^\top C_g v|\le
  \left[c(1+10\eta^n)(1+3\epsilon)+1.8\|E\|\right]D
 \le (1-\sigma/2)D .
$$
Here $c\le1-\sigma$, $\epsilon/\sigma<6\cdot10^{-5}$, and $\max(0.99,\eta)^n/\sigma<10^{-80}$. For the remaining terms use $\|v\|^2\le1.8D/a$, $\|C_g v\|\le\|v\|/a$ and $\|C_{g\phi}\|\le\sum g|\phi|\le6\delta/a$. Their total absolute contribution is at most $1.8(6\delta^2+6\delta)D<(\sigma/4)D$.

Subtracting the $g$-weighted mean from an arbitrary $w$ preserves $w^\top Cw$ and can only decrease $D$. Thus $0\preceq C\preceq2aQ\preceq4aI$, proving $T\succeq0$. To check $F-T$, replace $w$ by $w-(f^\top w)e_0$ without changing its quadratic form. The rank-one part vanishes on the new vector. Now use $F\succeq(\sigma/2)I$ and $4a\le4p^n<\sigma/2$.

For the edge cylinders let $s=n-D\ge1$, with $s$ prescribed pairs of adjacent letters and $D$ unrestricted positions. For $D\le0.741n$ use the [local integer construction](FLAT-INTEGERS.md#integer-realizations-on-regions), which requires only the pointwise cap $A(z)\le2Mp^n$ off zero, zero on forbidden differences and the lower bound on $M$. For $D>0.741n$, use $a\|B\|\le1$ to obtain
$$
 \sum_{x\in B_{\rm cyl}} f(x)
   \le 1+a\,2^s7^D+\sqrt{2^s7^D}
   \le 1+\big((2p)^s+0.94^n\big)\tau^D
   \le \lfloor\tau^D\rfloor .
$$
The second inequality uses $2^{259}(7/\tau^2)^{741}<0.94^{2000}$, and the last uses $2p<0.95$ and $\tau^D>1000$.
## A single law on many message labels

It remains to show that the triples come from a law on $q$ labeled words. Use independent uniform $X_1,\ldots,X_q$ as a reference measure. Regard $H$ as a function on triples by taking differences from the first point. For any symmetric, translation-invariant function $u$ on triples supported on permitted triples, let $m_u$ be its mean and $g_{u,ij}$ its conditional mean given $X_i,X_j$. Put $u_{ijk}=u(X_i,X_j,X_k)$. Its conditional expectation given any single point is constant. Define
$$
 W_u=m_u+\sum_{i<j}(g_{u,ij}-m_u)
    +\sum_{i<j<k}(u_{ijk}-g_{u,ij}-g_{u,ik}-g_{u,jk}+2m_u).
$$
Averaging the triple summand over any one of its variables gives zero. Thus
$\mathbb E[W_u\mid X_1,X_2,X_3]=u_{123}$ and
$\|W_u\|_\infty\le3q^3\|u\|_\infty$.

Call a pair exceptional when its difference has fewer than $n/4$ far letters. Retain tuples with every pair permitted and all exceptional edges contained in some single set of three labels. Conditional on the first three words making a permitted triple, every discard requires an exceptional edge outside those first three labels. Any pair with at least one new label has uniform difference under that conditioning. The conditional probability of discard is at most $q^2\varepsilon$.

Let $Ru$ be the conditional expectation of $W_u$ times the discard indicator given the first three points, set to zero on forbidden triples. This is an operator on the same space of symmetric functions and
$\|R\|_\infty\le3q^5\varepsilon<1/2$. We will use $W_u$ on retained tuples and zero on the others, solving
$$
                           u=H+Ru .
$$
This gives the correct marginal on permitted triples, and the retention rule ensures zero on all other triples.

For the error estimate we need the sharper $\|RH\|_\infty\le200q^3\varepsilon$. In $W_H$ we have $m_H=1$ and $g_{H,ij}=g(X_i-X_j)$. Let $z=\eta^n$. For a triple with at most one exceptional edge, the summand
$$
           H_{ijk}-g_{ij}-g_{ik}-g_{jk}+2
$$
has magnitude at most $100z$. If all three edges are ordinary the bound is $10000z^2$. To see this, expand $\prod g$ around one. After subtraction only products of two or three errors remain. Each ordinary error is at most $10z$, any other error is at most one, and the terms involving $\phi$ cost at most $1.8^3\cdot9\delta^2$. With two or more exceptional edges use the bound 16.

Writing $E_1$ for the number of exceptional edges and $E_2$ for the number of triples containing at least two such edges, this implies
$$
       |W_H|\le 1+10q^2 z+100q^3 z+E_1+16E_2.
$$
Here $q^3 z\le1$. In the conditional expectation on discarded tuples at most three internal edges and one internal triple cost their full bounds times $q^2\varepsilon$. Every other edge contributes at most $\varepsilon$ to the expected exceptional count. Every other triple with two exceptional edges requires at least one outside exceptional edge, so its contribution to the expected count is at most $3\varepsilon$. Adding gives the stated bound. Inverting $I-R$ now yields $\|u-H\|_\infty\le400q^3\varepsilon$ and
$\|W_u-W_H\|_\infty\le1200q^6\varepsilon$.

On a retained tuple choose a triple containing all exceptional edges. The terms of $W_H$ internal to it sum to its value of $H$, at least $(1/5)^3/2$. Every other pair is ordinary and at most $3q$ other triples have a single exceptional edge. Therefore
$$
 W_u\ge 1/250-10q^2z-300qz-10000q^3z^2-1200q^6\varepsilon>0 .
$$
Indeed $q^2z,q^6\varepsilon\le0.999^n<10^{-80}$ and $q^3z^2\le(q^2z)^2$. This completes the density construction. The required third marginal has mean one, so the total mass is exactly one. For distinct, nonzero $x,y$ the law gives
$$
 \Pr(X_2-X_1=x)=f(x)/(M-1),\quad
 \Pr(X_2-X_1=x,X_3-X_1=y)=T_{xy}/((M-1)(M-2)).
$$
All the linear systems have rational data after rounding. The integer counts and these rational samples therefore refer to a single, mutually consistent table.

## Reproduction and scope

Run in `disjoint-boxes` with assertions enabled.

```sh
python3 -I three_tilt.py > replayed-three-tilt.json
cmp replayed-three-tilt.json three-tilt.json
python3 -I three_example.py > replayed-three-example.json
cmp replayed-three-example.json three-example.json
```

[The first calculation](disjoint-boxes/three_tilt.py) checks the Fourier enclosures, the matrix comparison using rational elimination, the powers and numerical margins. [The second](disjoint-boxes/three_example.py) checks the label exponents and separately solves and verifies a small exact example. Neither enumerates the tables at length 200000. The [Lean replay](THREE-POINTS.md#verification) covers the rate statement there. The remaining step from a rational triple table to actual whole occurrences is substantive. For instance $M^3/N^2\le(\tau^3/49)^n$ tends to zero, so most ordered triples of differences would have to be absent from any single code of the stated size.
