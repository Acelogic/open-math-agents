# A direct Fourier test for the seven-cycle

Let $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$. Here is a sufficient condition for $\Theta(C_7)<\theta$ involving three finite matrices and one real exponent. It eliminates the seven positive weights in the [previous formulation](CIRCULANT-FITTING-MATRICES.md). The condition works for every $0<s<1$ and has a direct proof for classical codes. For $1/2\le s<1$ optimizing this test gives exactly Li’s $O_{s/(1-s)}(C_7)$. We also prove a limitation in every matrix dimension. Positive semidefinite choices have optimal bound exactly $7/2$, too large for the desired gap. [Left to Solve target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) · [Li, sections III–V](https://arxiv.org/html/2612.15316v1)

## Three matrices give a bound at every length

Write $\omega=\exp(2\pi i/7)$ and $\Phi_s(M)=\sum_j\sigma_j(M)^s$, where $\sigma_j$ are singular values. Choose arbitrary complex matrices $A,B,C$ of the same finite size with $A\ne0$. Set
\[
 H_k=A+\omega^k B+\omega^{-k}C,\qquad
 r=\frac{\sum_{k=0}^6\Phi_s(H_k)}{7\Phi_s(A)}.
\]
Then every length-$n$ independent code $W$ satisfies
\[
 |W|\le (7r^{1/(1-s)})^n.
\]
In particular **it suffices to exhibit** $r<(\theta/7)^{1-s}$. For $s=1/2$ this threshold is between $0.6884420514$ and $0.6884420515$.

To prove it, use the character vectors $v_k(x)=\omega^{\sum_i k_i x_i}$ indexed by $x\in W$ for $k\in(\mathbb Z/7)^n$. By character orthogonality,
\[
 \sum_k v_k v_k^\dagger\otimes\bigotimes_{i=1}^n H_{k_i}
     = I_W\otimes(7A)^{\otimes n}.
\]
Indeed each diagonal word block gives $7A$ at every site. Two different codewords have a coordinate whose difference lies outside $0,\pm1$, making that site's sum zero. Each $v_kv_k^\dagger$ has one nonzero singular value $|W|$ for $W$ nonempty. Tensor products multiply $\Phi_s$. Applying the subadditivity $\Phi_s(X+Y)\le\Phi_s(X)+\Phi_s(Y)$ to the displayed identity gives
\[
 |W|(7^s\Phi_s(A))^n\le |W|^s\left(\sum_{k=0}^6\Phi_s(H_k)\right)^n.
\]
Rearranging proves the bound, including the empty case separately. It applies without a composition constraint, hence at all balanced factorial lengths of the upstream reduction. [Thompson, *Convex and concave functions of singular values of matrix sums*](https://msp.org/pjm/1976/66-1/pjm-v66-n1-p30-p.pdf)

The infimum $r_s$ over all matrix sizes is unchanged if the seven samples must be Hermitian. Replacing each $H_k$ by the Hermitian matrix with zero diagonal blocks and off-diagonal blocks $H_k,H_k^\dagger$ doubles numerator and denominator. It preserves the frequency set. With Hermitian samples one has $A=A^\dagger$ and $C=B^\dagger$.

The infimum also tensorizes **even if arbitrary correlations across frequencies are allowed**. For a matrix-valued polynomial on $(\mathbb Z/7)^n$ supported in $\{-1,0,1\}^n$, average over its last variable with all others fixed. The average of $\Phi_s$ is at least $r_s$ times $\Phi_s$ of the average. This includes zero means. The averaged polynomial has the required support in $n-1$ variables. Iteration gives $r_s^n$ as the lower bound on the ratio, attained in the limit by tensor products of near-minimizers.

## Eliminating the auxiliary weights

Fix $p=s/(1-s)$. For $p\ge1$ use the seven-block characterization of $O_p$ in the previous note. In that formula put $C_k=X_k^{-1/2}H_k X_k^{-1/2}$ on the support of $X_k$, where $X_k\succeq0$, $\sum X_k=I$ and $\operatorname{supp}H_k\subseteq\operatorname{supp}X_k$. For any density matrix $D$, write $W_k=X_k^{1/2}D^{1/2}$. The Schatten product inequality followed by scalar Hölder gives
\[
 \sum_k\Phi_s(D^{1/2}H_kD^{1/2})
 \le\sum_k(\operatorname{Tr}D X_k)^s \|C_k\|_p^s
 \le\left(\sum_k\|C_k\|_p^p\right)^{1-s}.
\]
This uses $1/s=1/2+1/p+1/2$ on $W_k^\dagger C_k W_k$. One proof for all positive exponents uses weak log-majorization of the singular values of a product and ordinary scalar Hölder. [Singular-value product inequality](https://userpages.umbc.edu/~gowda/papers/trGOW20-02.pdf)

Take $D=|A|^p/a$ with $a=\operatorname{Tr}|A|^p$. The mean of the transformed samples is $D^{1/2}AD^{1/2}$ with $\Phi_s$ equal to $a^{1-s}$. Thus $7r_s a^{1-s}\le(\sum_k\|C_k\|_p^p)^{1-s}$. Dividing after taking the $1/(1-s)$ power proves
\[
 O_p(C_7)\ge 7r_s^{1/(1-s)}.
\]

For the reverse direction, fix a finite block size and minimize $r$ over Hermitian samples with $\Phi_s(A)=1$. This minimum exists because a bounded objective bounds all seven matrices and the frequency and normalization constraints are closed. At a minimizer set $T=\sum_k|H_k|^s$. Congruence of all coefficients by the same $I+tL$, $L=L^\dagger$, preserves the allowed frequencies. The quotient is homogeneous, so it is stationary under every such variation. For any Hermitian $M$ the derivative at zero is
\[
 \frac{d}{dt}\Phi_s((I+tL)M(I+tL))\big|_{t=0}
       =2s\operatorname{Tr}(L|M|^s).
\]
This formula includes singular $M$. For small $t$ the rank is constant, so zero eigenvalues stay zero and the remaining spectrum stays away from zero. The ordinary trace derivative on this remaining spectrum applies. Equivalently replace $|x|^s$ near zero by a smooth function identically zero there, with the same values on all relevant spectra. Differentiating the quotient now yields $\operatorname{Tr}L(T-7r|A|^s)=0$ for every Hermitian $L$, hence $T=7r|A|^s$.

On the common support use $V_k=|H_k|^{s/2}T^{-1/2}$ and $S_k=\operatorname{sgn}(H_k)|H_k|^{1-s}$. The stacked $V_k$ form an isometry. Rotating it by the seven characters gives the required projection family because the nonneighbor Fourier coefficients are zero. The diagonal compression is $7T^{-1/2}AT^{-1/2}$, its $p$th Schatten moment is $r^{-p}$, and the numerator is $\operatorname{Tr}T=7r$. This proves the matching upper estimate in each size on using the minimizing pencil. Taking the infimum gives the exact formula
\[
 \boxed{O_p(C_7)=7r_{p/(1+p)}^{1+p}\quad(p\ge1).}
\]
The earlier direct classical bound also covers $0<s<1/2$.

## Positive matrices have a sharp obstruction in every dimension

Suppose $H_k\succeq0$ for all seven $k$. Restrict to the support of $A$ since $\sum H_k=7A$. Write
\[
 K_k=A^{-1/2}H_kA^{-1/2}=I+\omega^k L+\omega^{-k}L^\dagger.
\]
The block matrix with blocks $\frac17\sum_k\omega^{k(i-j)}K_k$ is positive by Fourier conjugation. Its diagonal blocks are $I$ and each vertex couples only to its two neighbors. Since the two neighbors are themselves nonadjacent, their mutual block is zero. Taking the Schur complement of their identity blocks in the three-vertex principal submatrix gives
\[
 LL^\dagger+L^\dagger L\preceq I,\qquad
 \mathbb E_k K_k^2=I+LL^\dagger+L^\dagger L\preceq2I .
\]
This uses the geometry of both neighbors at once.

For $x\ge0$ one has $x^s\ge(2-s)x-(1-s)x^2$. Indeed $x^s+x^{2-s}\ge 2x$ and $x^{1-s}\le1+(1-s)(x-1)$. Apply the minorant to the eigenvalues of $K_k/2$ and average. With $\mathbb E K_k=I$ and the second-moment inequality this gives $\mathbb E K_k^s\succeq2^{s-1}I$. The Araki–Lieb–Thirring trace inequality in its concave range now yields
\[
 \mathbb E_k\operatorname{Tr}H_k^s
 \ \ge\ \mathbb E_k\operatorname{Tr}(A^s K_k^s)
 \ \ge\ 2^{s-1}\operatorname{Tr}A^s .
\]
Consequently the capacity bound from every positive pencil is at least $7/2$. Equality holds for the two-dimensional matrices with diagonal ones and upper-right entry $\omega^k$. Their eigenvalues are $0,2$ and their mean is $I_2$. The same slicing argument as before applies to positive correlated polynomials at arbitrary lengths. [Araki–Lieb–Thirring inequality](https://arxiv.org/abs/math/0701129)

The obstruction is stable under a common shift. Let $H_k$ now be Hermitian and $E\succeq0$ satisfy $H_k+E\succeq0$ for every $k$. Put $u=\Phi_s(E)/\Phi_s(A)$ and $b=2^{s-1}$. Subadditivity gives $\Phi_s(A+E)\ge(1-u)\Phi_s(A)$ and $\mathbb E\Phi_s(H_k+E)\le(r+u)\Phi_s(A)$. Therefore $r\ge b-(1+b)u$. At $s=1/2$ a certificate that beats Lovász must require $u>0.01093354$ for **every** feasible such shift. One may apply the same test after any common left and right unitary transformations that make the samples Hermitian, since these preserve the original ratio.

## Verification and remaining question

The exact replay checks the 367-word five-site code and all 16,807 possible displacement vectors of its 11,744 distinct endpoint outputs. The character sum reduces exactly modulo $1+z+\cdots+z^6$. It also checks the second-moment inequality on two rational block Gram matrices and brackets the numerical thresholds. The Lean file verifies the tensor character identity from the one-site identities, its bound from explicit cost hypotheses, extraction of the exponential rate, the moment and shift inequalities, and auxiliary neighbor and slice estimates. The general singular-value inequalities, the stationary argument and the operator proof are mathematical arguments in this note. [Lean source](disjoint-boxes/FourierPinching.lean) · [Compiler receipt](fourier-pinching-verification.json) · [Exact replay](disjoint-boxes/fourier_pinching.py) · [Replay output](disjoint-boxes/fourier-pinching-replay.json)

**Update.** The [seven-point barrier](SEVEN-POINT-BARRIER.md) rules out this entire test, including indefinite matrices of arbitrary size and all exponents. In the range corresponding to Li’s parameters the certificate is at least $17/5$.
