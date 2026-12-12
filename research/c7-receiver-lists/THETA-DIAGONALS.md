# The affine hull of optimal diagonals on every strong power of the seven-cycle

Let $G=C_7^{\boxtimes k}$ for $k\ge1$, $N=7^k$, $c=\cos(\pi/7)$, $a=c/(1+c)$, $\theta=7a$, $T=\theta^k$. Consider the Lovász program maximizing $\langle J,X\rangle$ over real symmetric positive semidefinite matrices of trace one, with $X_{xy}=0$ for adjacent words. Here $J$ is all ones. Call the diagonal of an optimum $p$. It is a probability vector. This note determines the affine hull of such vectors, even if all entries of $X$ must also be nonnegative.

Use characters $\chi_s(x)=e^{2\pi i s\cdot x/7}$. Call a frequency high if it has at least one component in $\{\pm3\}$. Write $\mathcal D$ for the high frequencies together with zero.

**Theorem.** The affine hull consists exactly of the real vectors of sum one for which every nonconstant Fourier mode vanishes except possibly high frequencies with **at least two nonzero components**. Its real dimension is
\[
 7^k-5^k-2k.
\]
The uniform vector has a relative neighborhood in this affine hull consisting of actual optimal diagonals. The neighborhood may depend on $k$. The dimension is zero in one position, 20 in two positions and 212 in three positions. This statement does not identify all boundary points of the convex set or assert their realization by independent codes.

For **rational** optimal diagonals only modes using all three magnitudes $1,2,3$ can survive. All rational optimal diagonals in two positions are uniform. In three positions sufficiently small rational perturbations by a bias toward $x_1+2x_2+3x_3=0$ survive, while full concentration on that equation is forbidden by the [section bound](PARITY-SECTIONS.md).

## Necessary modes

Use $K(0)=1$, $K(\pm1)=1/(2c)$, zero elsewhere. In matrix notation $K^{\otimes k}-J/T$ is positive semidefinite with kernel precisely the Fourier span of $\mathcal D$. This follows from the [odd-cycle representation](https://doi.org/10.1109/TIT.1979.1055985). At the optimum its inner product with $X$ is $1-T/T=0$. Thus $X$ is supported on this span in both indices. Also $X K^{\otimes k}=XJ/T$, and taking diagonals gives $X{\bf1}=Tp$ by the edge zeros. Hence $p$ has Fourier support in $\mathcal D$.

In a single position the only possible row and column frequencies of $X$ are $0,3,-3$. Write its expansion in terms $\chi_u(x)\overline{\chi_v(y)}$. For the difference $u-v=3$ only the pairs $(3,0),(0,-3)$ occur. The coefficient of frequency 3 in $X(x,x+d)$ vanishes at $d=1,-1$. Those two pairs produce a constant and $\chi_3(d)$, respectively, so both coefficients vanish. Conjugation gives the same result at $-3$. Thus the one-letter diagonal is uniform.

Every one-coordinate marginal of $p$ is itself an optimal one-letter diagonal. For example set
\[
 Y_{ij}=\sum_{x,z} X_{(i,x),(j,z)} K^{\otimes(k-1)}(x,z).
\]
This is positive semidefinite by factoring $K^{\otimes(k-1)}$ into Gram vectors. The edge zeros give the claimed diagonal and the required zeros of $Y$. Moreover $\langle J,Y\rangle\ge T/\theta^{k-1}=\theta$ by the constant mode bound on the other coordinates. This proves necessity.

## An optimum with room to perturb

We construct a function $F_k$ with $F_k(0)=1$, zero on all other confusable differences, strictly positive elsewhere, whose normalized Fourier coefficients are positive on $\mathcal D$ and zero outside, with mean $a^k$. Then $X^0_{xy}=F_k(x-y)/N$ is optimal, positive definite on the required Fourier span and entrywise strictly positive away from the prescribed zeros.

Set $R(x)=a(1+\cos(6\pi x/7)/c)$ and $F_1=R$. In a split into a first letter and $k-1$ others write $F=F_{k-1}$ and use $\delta$ for the indicator of the zero word of the relevant length. Put
\[
 F_k=R\otimes F
 +\tfrac14(a{\bf1}-R)\otimes(F-\delta)
 +\tfrac14(R-\delta)\otimes(a^{k-1}{\bf1}-F).
\]
The corrections have zero mean and only high frequencies. Expanding gives
\[
 \tfrac12R\otimes F+\tfrac14R\otimes\delta+\tfrac14\delta\otimes F
 +\tfrac a4{\bf1}\otimes(F-\delta)
 +\tfrac{a^{k-1}}4(R-\delta)\otimes{\bf1}.
\]
These five terms are pointwise nonnegative. The last two cover every far difference. Substitution at the near differences gives the required delta. When both frequencies are nonzero, only the first three terms contribute and at least one is strictly positive at every high frequency. When just the first frequency is nonzero, the negative delta contribution in the last term cancels the third term. The remaining coefficient is a positive multiple of the corresponding coefficient of $R$. The analogous cancellation holds when just the second frequency is nonzero. This completes the induction.

## All remaining directions are possible

Take a high $s$ of weight at least two. We seek a complex function $h$ with frequencies in $\mathcal D\cap(s+\mathcal D)$ such that $h(d)=\delta(d)$ on $D^k$, where $D=\{0,1,-1\}$. Then the matrix
\[
 B_{xy}=\chi_s(x)\,h(y-x)
\]
is supported on the required Fourier span in both indices, is zero on edges and has diagonal $\chi_s$. Each summand with frequency $t$ in $h$ has frequencies $s-t$ and $t$ in $x$ and $y$. Both are in $\mathcal D$ by symmetry. Take the symmetric part under ordinary transpose and then the real or imaginary part to get both real perturbations. They have trace and total sum zero. Sufficiently small perturbations of $X^0$ remain positive semidefinite on the same span and positive away from edges, proving the neighborhood assertion by a finite basis.

First interpolate on two positions where $s_1=\pm3$ and $s_2\ne0$. The extension to all other positions will depend on the frequency of each term.

On $D$ let $e_j$ be the restriction of $\chi_j$. Any three distinct $e_j$ are independent by Vandermonde. Write $U=\operatorname{span}(e_3,e_{-3})$ and $V_i=\operatorname{span}(e_{s_i+3},e_{s_i-3})$. These are distinct planes for each $i$. The space
\[
 U\otimes V_2+V_1\otimes U
\]
has dimension seven. The summands have dimensions four each and intersection $(U\cap V_1)\otimes(V_2\cap U)$ of dimension one, as is seen by choosing bases adapted to the intersections. Every generator meets both high requirements. Two independent linear functionals annihilating the sum are the tensor products of annihilators of $U,U$ and of $V_1,V_2$. On the two extra vectors $e_0\otimes e_0$ and $e_{s_1}\otimes e_{s_2}$ the evaluation matrix is diagonal with nonzero diagonal. Indeed $e_0\in V_1$, $e_{s_1}\in U$, $e_0\notin U$ and $e_{s_i}\notin V_i$. The nine dimensions are therefore available.

For the extension to more positions, expand the two-site delta in this spanning set. For a cross term meeting both high requirements, tensor with the ordinary point delta in the remaining positions. For the constant term use an extension of the remaining delta supported on frequencies zero or high, obtained by tensoring the one-site interpolation in the basis $e_0,e_3,e_{-3}$. For the term indexed by $(s_1,s_2)$ use that same extension multiplied by the character of the remaining part of $s$. Its restriction is still the point delta on the near cube. These choices keep the entire frequency, or its difference from $s$, zero whenever it lacks a high component. They give $h$ with the claimed support.

For rational $p$, vanishing of a Fourier coefficient implies vanishing at every nonzero scalar multiple by cyclotomic conjugation. A frequency missing one magnitude can be rescaled to have no high coordinates. Conversely, a frequency using all three magnitudes retains a high coordinate under every nonzero scalar. The bias $\mathbf1_{\{s\cdot x=0\}}-1/7$ uses only such multiples when $s=(1,2,3)$. The neighborhood assertion proves the rational example.

## Implication for genuine high-rate codes

For a distribution $p$ on the $k$-letter block let $m(p)$ be the maximum of $p^\top A p$ over positive semidefinite $A$ with diagonal one and zeros at nonconfusable pairs. Then $m(p)\ge1/T$ by the fixed kernel. Equality holds precisely at diagonals of ordinary optimal theta matrices. In one direction $X\succeq Tpp^\top$ follows from $X{\bf1}=Tp$, while $\langle X,A\rangle=1$. In the other direction the dual program minimizes $\operatorname{tr}Y$ with $Y\succeq pp^\top$ and $Y$ zero on edges. The primal has the strictly feasible identity. At equality $X=TY$ is feasible with objective at least $T$, hence exactly $T$. Consequently $(Y-pp^\top){\bf1}=0$, so $X{\bf1}=Tp$ and its diagonal is $p$.

Partition a code of size $M$ into disjoint blocks of $k$ positions, allowing unused positions. Let $p_B$ be the actual input marginal on block $B$ and $\delta_B=Tm(p_B)-1$. Then
\[
 n\log\theta-\log M \ \ge\ \sum_B\frac{\delta_B^2}{4T^2}.
\]
Indeed factor a maximizing $A$ as the Gram matrix of unit vectors $v_x$ and use the unit handle in the direction $\sum_x p_B(x)v_x$. Its squared overlaps $b_x$ have average at least $m(p_B)$ by Jensen. Mix this handle test with the constant-score test $1/T$, with probability $t=\delta_B/(2T^2)$ for the new test. Its mean log gain over $1/T$ is at least $t\delta_B-t^2T^2$ by $\log(1+u)\ge u-u^2$ for $|u|\le1/2$. Here $u=t(Tb_x-1)$ and $0\le\delta_B\le T-1$. Independent choices of tests across blocks give product scores whose sum over the code is at most one by orthogonality, also after averaging. Use the constant test for unused positions and Jensen on the uniform codeword to obtain the display.

Thus on any sequence approaching $\theta$, all but $o(n)$ disjoint blocks of fixed size have marginals arbitrarily close to the optimal diagonal set by compactness. This does not upgrade approximate Fourier zeros on rational empirical laws into exact zeros as denominators grow. The [posterior masking construction](POSTERIOR-MASK.md) shows why even exact marginal uniformity can coexist with the hypothesized rate. The argument in this note is in prose.
