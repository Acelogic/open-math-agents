# Many partners with the same separating positions in a seven-cycle code

A pair of words in $(\mathbb Z/7)^n$ is **separated** at a position if the two letters have cyclic distance two or three. Write $S(x,y)$ for the set of all such positions, also viewed as a binary vector. Let $C$ be a nonempty code such that distinct words have nonempty $S(x,y)$. Put
\[
 M=|C|,\quad c=\cos(\pi/7),\quad \beta=1/(2c),\quad
 \kappa=1+2\beta,\quad \theta=7/\kappa,\quad A=M/\theta^n.
\]

**Result.** Suppose $n\ge400000$ and $M\ge 7^{53n/86}$. Partition the code arbitrarily into classes of size at most $3.316^n$. Choose any rank-$k$ binary linear map $\Phi:\mathbb F_2^n\to\mathbb F_2^k$ with $k\ge n/500$ and any two functions $F,G:C\to\mathbb F_2^k$. Make all these choices before selecting the set of positions.

For at least $2^n A/4$ different sets $S$ there is a subset $U_S$ of at least $MA/4$ words. **Each** $x\in U_S$ has at least $1.419^n$ distinct partners $y\in U_S$ satisfying all of the following.

* The separating positions are **exactly** $S$.
* The two words belong to different classes.
* Both $\Phi S\ne F(x)+G(y)$ and $\Phi S\ne F(y)+G(x)$ hold.

An inequality below gives the tradeoff for other rates and thresholds. The result applies without maximality or a prescribed composition. It is a necessary condition. It leaves the [strict capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) open. The number $7^{53/86}\approx3.317540505$ is a **hypothesis** on the rate.

For comparison, in a largest code the existence of a single partner for every word and every $S$ follows by exchange. Translate the code by $3$ on $S$. The bipartite relation of being equal or adjacent in every coordinate matches the translate to the original code. Indeed any subset of the translate with fewer neighbors could replace its neighbors to enlarge the code. The resulting matching realizes exactly $S$. Even $\{0,2\}^n$ realizes all patterns with one partner per word. The question here is multiplicity after removing edges.

A [companion result](SEPARATOR-WALKS.md) gives a test using short closed walks and an example showing why counting partners alone is insufficient.

## Kernel and a count verified in Lean

Use $K(0)=1$, $K(\pm1)=\beta$ and $K=0$ elsewhere. Take Fourier multipliers of convolution to be unnormalized character sums, and use normalized counting measure for function norms and Fourier coefficients. The multipliers of $W=K/\kappa$ are
\[
 w_j=(c+\cos(2\pi j/7))/(1+c).
\]
They are nonnegative with $w_{\pm3}=0$. The matrix $K^{\otimes n}(x-y)$ has an orthonormal restriction to the code, meaning that its principal submatrix on $C$ is the identity. The constant Fourier mode gives $M^2/\theta^n\le M$.

For binary masks $a,b$, let $E_{a,b}$ consist of the words of $C$ having a partner in $C$ with separating set $a+b$. Use the Gram vectors for $K^{\otimes n}$ and add them over $C+3a$ to make $v_a$. A nonzero inner product between vectors for $x+3a$ and $y+3b$ requires $S(x,y)=a+b$. Thus both sums in $\langle v_a,v_b\rangle$ can be restricted to $E_{a,b}$, giving an upper bound of $|E_{a,b}|$ by Cauchy-Schwarz. Apply the constant mode to the sum over any nonempty mask family $\mathcal D$ to obtain
\[
 (M|\mathcal D|)^2\le\theta^n\sum_{a,b\in\mathcal D}|E_{a,b}|.
\]
If each word of $E\subseteq C$ realizes at most a fraction $p$ of the ordered mask pairs in $\mathcal D^2$ with partners anywhere in $C$, the same inequality on $E$ implies $|E|\le p\theta^n$. Each word may miss a different collection of patterns. See the Lean theorems **total** and **exceptional**.

## A smoothing inequality for any input law

Write $\ell(j)=\min(j\bmod 7,-j\bmod 7)$. For a probability $V$ on the letters assume that for some nonzero $a\bmod7$ and $0<\rho<1$,
\[
 |\widehat V(j)|^2\le w_j\rho^{\ell(aj)}.
\]
Here $\widehat V$ denotes the convolution multiplier. For any weights $f$ on $C$, let
\[
 g_f(y)=\kappa^n\sum_{x\in C} f(x)V^{\otimes n}(y-x),\qquad q=1+1/\rho .
\]
Then
\[
 \mathbb E g_f=\theta^{-n}\sum_C f,\qquad
 \boxed{\|g_f\|_q^2\le\theta^{-n}\sum_C |f|^2.} \tag{1}
\]

Indeed set $w_s=\prod_i w_{s_i}$ for a frequency vector $s$. The coefficients
\[
 T_s=\theta^{-n}\sqrt{w_s}\sum_{x\in C}f(x)\overline{\chi_s(x)}
\]
have squared sum $\theta^{-n}\sum_C|f|^2$ by Fourier inversion and the identity submatrix. Multiply $T_s$ by
$\prod_i\widehat V(s_i)/\sqrt{w_s}$ on $w_s>0$, setting all other coefficients to zero. This gives the Fourier coefficients of $g_f$. The multiplier factors through an $L^2$ contraction followed by the product of one-coordinate multipliers $\rho^{\ell(aj)/2}$. The latter map $L^2$ to $L^q$ with norm one by the sharp cyclic Poisson inequality of [Gan Yao](https://arxiv.org/abs/2605.30867), also proved by [Xinyuan Xie and Haonan Zhang](https://arxiv.org/abs/2606.02847). Relabeling by $a$ preserves both norms. For tensorization, apply a one-coordinate bound with the other coordinates fixed and interchange the mixed $L^q(L^2)$ and $L^2(L^q)$ norms using Minkowski with exponent $q/2$. Repeat over the coordinates. This proves (1).

For a joint law $(X,Y)$ on the code and receiver space, put
$\Delta=n\log\theta-H(X)$, $\Delta_Y=n\log7-H(Y)$ and
$D=\mathbb E_X D_{\rm KL}(P_{Y|X}\Vert V^{\otimes n}(\cdot-X))$.
Then
\[
 \Delta_Y\le\tfrac{1+\rho}2\Delta+(1+\rho)D. \tag{2}
\]
In fact, take the reference mass $\mu(x,y)=\theta^{-n}V^{\otimes n}(y-x)$, which has total $A$. By (1) and Hölder with $q'=1+\rho$, the mass $\mu f h$ has total at most one for $f(x)=(\theta^nP_X(x))^{1/2}$ and $h(y)=(7^nP_Y(y))^{1/q'}$. Comparing the joint law with this mass by the log-sum inequality gives $\Delta+D\ge\Delta/2+\Delta_Y/q'$. Infinite $D$ is harmless.

For independent $W$ noise, use $a=1$ and $\rho=w_1=2c-1$ since $0<w_2<w_1^2$. If a label $U$ is chosen before the noise, apply (2) separately to each conditional input law to get
\[
 I(U;Y)+\Delta_Y\le c\big(I(U;X)+\Delta\big).
\]
For instance, split the uniform code into $N$ equal classes. A decoder listing at most $l$ classes per output with success probability $p$ must have $l\ge A^c N^{1-c}p^{2c}$. Indeed for each class $i$, use (1) on its indicator and Hölder on the output set where $i$ is listed. If that set has uniform mass $u_i$, then $Ap\le\sqrt{A/N}\sum_i u_i^{1/(2c)}$ and $\sum_i u_i\le l$. Concavity gives the claim.

## Weight on each exact separating set

Define $L(d)=(K(d-3)+K(d+3))/2$ and $H=(K+L)/2$. The supports of $K,L$ split the alphabet. Write $H_S$ for the product with $L$ on $S$ and $K$ elsewhere. Thus
\[
 H^{\otimes n}(x-y)=2^{-n}H_{S(x,y)}(x-y).
\]
For every $E\subseteq C$ and every $S$,
\[
 \sum_{x,y\in E}H_S(x-y)\le |E|. \tag{3}
\]
Indeed average over translations of $E$ by signs of $3$ on $S$ and compare the Gram sums of the original and translated sets by Cauchy-Schwarz. Each sum has squared norm $|E|$.

The multipliers of $H$ are $\kappa w_j\cos^2(3\pi j/7)$. Thus $H$ is positive semidefinite and the constant mode gives
\[
 \sum_{x,y\in C}H^{\otimes n}(x-y)\ge MA. \tag{4}
\]
We bound the losses from three ways of discarding pairs. All weights below refer to $H^{\otimes n}$.

### Pairs in the same class

Let $g=-\cos(4\pi/7)$, let $P$ have mass $g/(1+g)$ at zero and $1/(2(1+g))$ at each of $\pm3$, and let $V=(1-t)U_7+tP$, with $U_7$ uniform. Choose
\[
 \rho=c^2,\qquad t=\sqrt{\rho w_2}/\widehat P(2).
\]
Here $\widehat P(j)=(g+\cos(6\pi j/7))/(1+g)$, so $\widehat P(3)=0$, $\widehat P(2)>0$ and $0<t<1$. At frequency 2 the ratio $|\widehat V(2)|^2/w_2$ equals $\rho=\cos^2(6\pi/7)$. At frequency 1,
\[
 \cos^2(3\pi/7)=g^2<|\widehat V(1)|^2/w_1<\rho^3 .
\]
Consequently (1) applies with $a=3$, and $\widehat H(j)\le\kappa|\widehat V(j)|^2$ at every frequency. For $E\subseteq C$, $u=|E|/\theta^n$ and $h=g_{\mathbf 1_E}$, Parseval followed by interpolation gives
\[
 \theta^{-n}\sum_{x,y\in E}H^{\otimes n}(x-y)
 \le \mathbb E h^2
 \le (\mathbb E h)^{(q-2)/(q-1)}(\mathbb E h^q)^{1/(q-1)}
 \le u^{1+\delta},\qquad \delta=(1-c^2)/2 .
\]
Summing over classes of size at most $B^n$ bounds the weight of pairs in the same class by $M(B/\theta)^{\delta n}$.

### Parities predicted from the two words

The weight of ordered pairs satisfying $\Phi S(x,y)=F(x)+G(y)$ is at most $M((3+c)/4)^k$. Expand the equality indicator in binary characters indexed by $\lambda\in\mathbb F_2^k$. In the term for $\lambda$, the sign at the words is the product of the two signs from their labels. The remaining sign replaces $H$ by $(K-L)/2$ at each position of $\Phi^\mathsf T\lambda$. The new kernel has nonnegative multipliers $\kappa w_j\sin^2(3\pi j/7)$ bounded by $\tau\kappa w_j$, where $\tau=(1+c)/2$. Unchanged positions have multipliers bounded by those of $K$. Hence the signed product kernel restricted to $C$ is positive semidefinite and bounded above by $\tau^{|\Phi^\mathsf T\lambda|} I$ in quadratic form order. Pairing the label signs gives at most $M\tau^{|\Phi^\mathsf T\lambda|}$. Restrict to $k$ independent columns of $\Phi$ to bound the sum of these powers by $(1+\tau)^k$. Divide by $2^k$. The reverse prediction has the same bound.

### Removing vertices with few partners

In absolute distance order $0,1,2,3$, set
\[
 R=2H=(1,\beta,\beta/2,(1+\beta)/2),\qquad D_0=0.99413430.
\]
Use an even kernel $J$ with
\[
 J_0=1/2,\quad J_2=0.135806554845,\quad J_3=0.387112195718,\quad
 J_1=\frac{J_0+2\cos(2\pi/7)J_2+2\cos(4\pi/7)J_3}{2c}.
\]
It satisfies $(2J_i)^{60}\ge R_i^{61}$ and $0\le\widehat J(j)\le D_0\widehat K(j)$. The formula for $J_1$ makes $\widehat J(3)$ vanish identically. The other three multiplier ratios lie respectively in $(0.99413,0.99413430)$, $(0.0508,0.0509)$ and $(0.8170,0.8171)$. Tensoring and using the identity submatrix bounds the sum of $J^{\otimes n}$ on $C^2$ by $MD_0^n$.

For any collection $\mathcal P$ of ordered pairs with at most $Md$ pairs per mask, apply Hölder to get
\[
 \sum_{\mathcal P}H^{\otimes n}(x-y)
 \le (2^{-n}|\mathcal P|)^{1/61}
       \left(\sum_{\mathcal P}J^{\otimes n}(x-y)\right)^{60/61}
 \le M(dD_0^{60n})^{1/61}. \tag{5}
\]
The finite sum inequality used here is the Lean theorem **sparse_charge**.

After deleting same-class pairs and both prediction directions, make one undirected graph per mask. No loops remain. In each graph repeatedly remove any vertex with fewer than $d$ remaining neighbors. Orient each edge lost at this stage away from the endpoint removed first. This gives at most $Md$ oriented edges per mask. Use (5) once on these edges and double the result for ordered pairs. Let $U_S$ be the final set of vertices for mask $S$. Applying (3) to the retained mass and subtracting the losses from (4) gives
\[
 \boxed{\frac{\sum_S|U_S|}{2^n M}\ \ge\
 A-(B/\theta)^{\delta n}-2((3+c)/4)^k-2(dD_0^{60n})^{1/61}.} \tag{6}
\]

## Exact constants and scope

Take $B=3.316$, $d=1.419^n$, $r=0.9999618$, $z=0.999992$. The following comparisons use only integer powers and the root $c$ of $8c^3-4c^2-4c+1=0$ in $(3/4,1)$.
\[
 r\theta<7^{53/86}<\theta,\quad
 \delta>94/1000,\quad (B/\theta)^{94}<(rz)^{1000},\quad
 (3+c)/4<(rz)^{500},\quad 1.419D_0^{60}<(rz)^{61}.
\]
Under the stated hypotheses $A\ge r^n$ and $5z^n<1/2$. Thus (6) gives an average of at least $A/2$. Each summand $|U_S|/M$ is at most one, so at least a fraction $A/4$ of them are at least $A/4$. This proves the result.

Ruling out this conclusion for every code of the indicated size at arbitrarily large lengths would imply $\Theta(C_7)\le7^{53/86}$ by supermultiplicativity. It would also suffice to exclude the conclusion for balanced codes on an unbounded subsequence of lengths $7j!$ for the upstream step. No such exclusion is established here.

The [Lean source](disjoint-boxes/ExactSeparators.lean) and [axiom audit](exact-separators-verification.json) cover the binary shift count, the exceptional set and the finite Hölder step. The smoothing argument, kernel comparisons, graph argument and final theorem are written proofs. The [replay](disjoint-boxes/exact_separators.py) checks the numerical inequalities by rational intervals and processes all 134,689 ordered pairs of the [367-word code](phase-patterns/seed367.json). It uses the first letter as the class and three independent parities. At length five, 12 of 32 masks retain a nonempty subgraph of minimum degree six. This example exercises both removal and retention. It falls outside the asymptotic hypotheses.

From this directory run `python3 -I disjoint-boxes/exact_separators.py` and compare its output with the [recorded result](disjoint-boxes/exact-separators-replay.json).
