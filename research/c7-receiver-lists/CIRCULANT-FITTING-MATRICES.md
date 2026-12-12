# Testing Schatten fitting matrices on the seven-cycle

Yinan Li’s December 9 preprint gives a family $O_p$ of upper bounds on entanglement-assisted and classical Shannon capacity. It beats the Lovász number on certain strongly regular graphs. For $C_7$ a certificate below $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))\approx3.3176672074$ would settle the strict-gap question. We derive an exact seven-block formulation for the unrestricted parameter, solve its scalar translation-invariant case on **every strong power**, and test the first matrix cases. [Li, sections III–V](https://arxiv.org/html/2612.15316v1) · [Seven-cycle target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1)

## An exact formulation with seven matrix blocks

The [direct Fourier argument](FOURIER-PINCHING.md) eliminates the auxiliary positive weights in the optimized objective. It also proves the exact lower limit of $7/2$ for positive semidefinite samples of any dimension.

Fix $1\le p<\infty$. The preprint takes the infimum, over Hermitian $S$ and projections $Q_i$, of $\|S\|_p^p/\min_i\|Q_iSQ_i\|_p^p$. The denominator is positive and $Q_i S Q_j=0$ whenever $i,j$ are distinct nonneighbors. Schatten norms here are unnormalized. Any feasible certificate on the cycle can be made cyclically covariant by taking seven direct sums with all vertex rotations. All compressed norms to the $p$th power then equal the sum of the original seven values, and the numerator is seven times its original value. The ratio can only decrease. The new $S$ commutes with the cyclic shift $U$ and $Q_i=U^i Q_0 U^{-i}$. [Definition and product theorem for the Schatten parameters](https://arxiv.org/html/2612.15316v1#S5)

Let $V$ isometrically embed the range of $Q_0$ in the ambient space, whose character spaces for $U$ are indexed by $k=0,\ldots,6$. Write $V_k,S_k$ for the corresponding blocks, $X_k=V_k^\dagger V_k$, and $H_k=7 V_k^\dagger S_k V_k$. Thus $\sum X_k=I$, $\operatorname{supp} H_k\subseteq\operatorname{supp} X_k$, and the seven Fourier coefficients of the list $H_k$ vanish except at displacements $0,\pm1$. In particular for $\omega=e^{2\pi i/7}$,
\[
 H_k=A+\omega^k B+\omega^{-k}B^\dagger,\qquad A=A^\dagger\ne0.
\]
The original diagonal compression in the basis of $V$ is $A$. Polar-decomposing $V_k$ gives a compression of $S_k$ equal, on the support, to $X_k^{-1/2}H_k X_k^{-1/2}/7$. A compression cannot increase the Schatten norm. Conversely, given the matrices above, use $V_k=X_k^{1/2}$ and take this compression as $S_k$ itself. This proves the equality
\[
 O_p(C_7)=\inf
 \frac{\displaystyle\sum_{k=0}^6
       \|X_k^{-1/2}H_kX_k^{-1/2}\|_p^p}
      {7^p\|A\|_p^p}.
\]
The inverse is on the support. The block size is arbitrary and $B$ is complex. The proof of the converse supplies literal projections $U^i VV^\dagger U^{-i}$, so any choice yielding a strict upper ratio is a certificate for the original problem.

One convenient feasible family avoids searching the $X_k$. Put $s=p/(p+1)$ and $T=\sum_k|H_k|^s$, restricting the internal space to its support. Use $V_k=|H_k|^{s/2}T^{-1/2}$ and $S_k=\operatorname{sgn}(H_k)|H_k|^{1-s}$. Then $V$ is an isometry, the diagonal compression becomes $7T^{-1/2}AT^{-1/2}$, and the objective is
\[
 \frac{\operatorname{Tr}T}{7^p\|T^{-1/2}AT^{-1/2}\|_p^p}.
\]

## All scalar translation-invariant fits, including correlated powers

Take the graph on $(\mathbb Z/7)^n$, with $N=7^n$. A scalar Hermitian translation-invariant fitting matrix with diagonal one has real Fourier eigenvalues $f(\xi)$, a trigonometric polynomial supported on $\{-1,0,1\}^n$ with mean one. Conversely every such polynomial fits the strong power. The best value from scalar character blocks with these eigenvalues is
\[
 B_p(f)=N\left(\mathbb E_\xi |f(\xi)|^s\right)^{p+1}.
\]
Indeed, if the squared components of the unit vector in the character spaces are $x_\xi$, their sum is one and the numerator costs at least $\sum_\xi |f(\xi)/(Nx_\xi)|^p$. Minimizing by scalar Hölder gives $x_\xi\propto |f(\xi)|^s$. Equality is attained with one-dimensional character spaces. This also bounds any rank-one certificate with a genuine unitary translation action and orbit projections: choose a unit vector in $Q_0$, transport it by the action, and compress each $S_\xi$ to the line of its component. A common negative diagonal can be reversed by changing the sign of $S$. For $p=1$ the formula agrees with Li’s square-root fitting-matrix bound. [Fitting-matrix construction](https://arxiv.org/html/2612.15316v1#S4)

For $0<s<1$ let $m_s$ be the minimum of the mean of $|1+a\cos(2\pi j/7)+b\sin(2\pi j/7)|^s$ over real $a,b$. A minimum exists since this mean tends to infinity when $\|(a,b)\|\to\infty$. Within each fixed-sign region it is strictly concave along every line on which at least one nonzero term varies. At a point lying on fewer than two zero lines there is a two-sided interval preserving the zero and all other signs, and some term varies. Such a point cannot minimize the mean. Two zero frequencies determine the normalized trigonometric polynomial. Translate them to $\pm j$ for $j=1,2,3$ using invertibility of two modulo seven. The sine term vanishes. Thus the only three candidate spectra, up to shifts, are
\[
 f_j(k)=1-\frac{\cos(2\pi k/7)}{\cos(2\pi j/7)}.
\]

For any one-coordinate slice, homogeneity gives $\mathbb E|f|^s\ge m_s|\mathbb E f|^s$, including a slice of zero or negative mean. Its conditional mean remains a polynomial with the same frequency restriction on the other coordinates. Iterating gives $\mathbb E|f|^s\ge m_s^n$ for any normalized, possibly correlated, $n$-site fit. Products of one-site minimizers give equality. Hence the optimal per-site scalar value is exactly the minimum of $B_p(f_1),B_p(f_2),B_p(f_3)$ for every $p\ge1$.

For the infimum over $p$, put $L_j=\sum_k|f_j(k)|$ and $P_j(k)=|f_j(k)|/L_j$. The one-site value is $(L_j/7)^p\exp H_s(P_j)$, with $H_s$ the Rényi entropy in nats. Since $L_j\ge7$, $p\ge1$ and $s<1$, a uniform lower bound is $(L_j/7)\exp H(P_j)$. The entropy inequality follows from Jensen applied to $\log\mathbb E_{P_j}\exp[(1-s)(-\log P_j)]$. The zero-probability terms are omitted.

| Zero pair | Value at $p=1$ | Uniform lower bound over $p\ge1$ |
| --- | ---: | ---: |
| $\pm1$ | 5.55206745 | 5.30036090 |
| $\pm2$ | 13.54099884 | 13.36582445 |
| $\pm3$ | 4.78856915 | 4.60728057 |

The displayed numbers are rounded. The third spectrum is nonnegative, so $L_3=7$, and $H_s(P_3)$ tends to $H(P_3)$ as $p\to\infty$. This proves that $4.6072805695\ldots$ is the exact infimum per site across all scalar translation-invariant fits, all powers and all $p\ge1$. The $p=1$ infimum is approximately $4.7885691471$. Both infima refer to the scalar certificate family.

## Testing two-dimensional matrices

The larger family already reaches $7/2$ for every $p$. Take $A=I_2$ and $H_k$ with diagonal ones and upper-right entry $\omega^k$. Its eigenvalues are $0,2$, and $T=7\cdot2^{s-1}I_2$. Equivalently take $S=I_7$ and project vertex $i$ onto the two ordinary cycle edges containing it. Nonneighbor projections are orthogonal and every compressed operator has two nonzero eigenvalues, both equal to one.

There is a lower bound valid for **every choice of the positive weights** for a given pencil. For any density matrix $D$, put $C_k=X_k^{-1/2}H_k X_k^{-1/2}$ and $W_k=X_k^{1/2}D^{1/2}$. Then $D^{1/2}H_kD^{1/2}=W_k^\dagger C_k W_k$. The Schatten product inequality with $1/s=1/2+1/p+1/2$ gives $\|W_k^\dagger C_k W_k\|_s\le(\operatorname{Tr}D X_k)\|C_k\|_p$. The inequality for positive exponents follows by taking exterior powers to bound each product of the largest singular values of a product, passing from weak log-majorization to sums of their $s$th powers, and applying scalar Hölder. Since $\sum_k\operatorname{Tr}D X_k=1$, scalar Hölder over $k$ now gives the certificate lower bound
\[
 \frac{\left(\sum_k\operatorname{Tr}|D^{1/2}H_kD^{1/2}|^s\right)^{p+1}}
 {7^p\|A\|_p^p}.
\]
This test permits singular $D$, including projections onto one internal direction. [Singular-value product inequality and weak log-majorization](https://userpages.umbc.edu/~gowda/papers/trGOW20-02.pdf)

We tested the following 243 two-dimensional Hermitian pencils:
\[
 H_k=\begin{pmatrix}
  1+b\cos(2\pi k/7) & x\omega^k+y\omega^{-k}\\
  x\omega^{-k}+y\omega^k & d+e\cos(2\pi k/7)
 \end{pmatrix}.
\]
Here $d$ ranges over $1,-1,1/2$, $b,e,y$ over $-1,0,1$, and $x$ over $1/2,1,3/2$. This includes indefinite matrices and noncommuting Fourier coefficients. **The minimum over these pencils, all admissible weights $X_k$, and all real $p\ge1$ is exactly $7/2$.** It is attained at $(d,b,e,x,y)=(1,0,0,1,0)$.

To verify the lower bound, first use $D=I_2/2$. Let $L$ be the sum of all fourteen absolute eigenvalues of the $H_k$, and $P$ these values normalized by $L$. The bound becomes $(L/14)^p\exp H_s(P)/(1+|d|^p)$. If $|d|=1$ then $L\ge7\|A\|_1=14$ by the triangle inequality. The lower bound for all $p$ is therefore $(L/14)\exp H(P)/2$. For $d=1/2$ and $1\le p\le2$, use $\min(L/14,(L/14)^2)\exp H(P)/(1+|d|)$. For $d=1/2$, $p\ge2$, the projection $D$ onto the first coordinate gives a scalar pencil with mean one. Its lower bound divided by $1+2^{-p}$ exceeds $4.607280569/(1+1/4)>7/2$. Rational intervals certify that the appropriate entropy bounds strictly exceed $7/2$ for every pencil except the stated minimizer, whose nonzero eigenvalues are all two. The replay also evaluates the feasible $T$ construction at $p=1$. The free matrix $B$, arbitrary block dimension, and the full positive weights in the seven-block formula give the remaining search space. A ratio strictly below the exact $\theta$ would prove the gap.

The reproducible calculation isolates the three cosine roots of $8z^3+4z^2-4z-1$ and bounds every logarithm and square root by rationals. It also checks 3,969 values of correlated two-site polynomials. Six extremal slices are recognized exactly in the seventh cyclotomic field. Four Lean lemmas check finite slice composition, the strict-concavity endpoint step, product moments and the flat-diagonal identity. The Fourier argument and the variational equivalence are proved above. [Exact replay](disjoint-boxes/circulant_fitting.py) · [Output](disjoint-boxes/circulant-fitting-replay.json) · [Lean lemmas](disjoint-boxes/CirculantFitting.lean) · [Compiler receipt](circulant-fitting-verification.json)
