# An obstruction for all matrix sizes on the seven-cycle

The [Fourier test](FOURIER-PINCHING.md) cannot prove the [strict gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1). This holds for indefinite and non-Hermitian matrices, with arbitrary matrix size and arbitrary correlations across strong powers. In the exponent range of [Li’s Schatten parameters, equation (22)](https://arxiv.org/html/2612.15316v1#S5) there is quantitative separation.

**Theorem.** Write $c=\cos(\pi/7)$ and $\theta=7c/(1+c)$. For $0<s<1$ let $\Phi_s(M)=\operatorname{Tr}|M|^s$ and take any finite matrices of the same size with $A\ne0$. Put
\[
 H_j=A+\omega^j B+\omega^{-j} C,\qquad
 \omega=e^{2\pi i/7},\qquad r=\frac{\mathbb E_j\Phi_s(H_j)}{\Phi_s(A)} .
\]
All expectations over the seven samples are uniform. Then
\[
 7r^{1/(1-s)}\ge\theta,\qquad
 7r^{1/(1-s)}\ge17/5\quad\text{if }s\ge1/2.
\]
In particular $17/5\le O_p(C_7)\le7/2$ for **every** $1\le p<\infty$. These inequalities bound the quality of this method. They give no new lower bound on the classical or entanglement-assisted capacity.

## Reduction to a stationary family

Hermitian dilation with off-diagonal blocks $H_j,H_j^\dagger$ preserves the frequency constraint and doubles both moments. In each fixed Hermitian size, minimize $r$ with $\Phi_s(A)=1$. A constant family shows feasibility. A bounded objective bounds every sample in norm. The Fourier coefficients are continuous in the samples, so compactness gives a minimizer.

At that minimizer we have the **matrix equality**
\[
 \mathbb E_j |H_j|^s=r|A|^s .
\]
Indeed for any Hermitian $L$ vary all coefficients by congruence with $I+uL$. Homogeneity allows renormalization. For each Hermitian $M$ the derivative of $\Phi_s((I+uL)M(I+uL))$ at zero is $2s\operatorname{Tr}(L|M|^s)$. Congruence preserves rank locally. The nonzero eigenvalues stay separated from zero, so one can replace the scalar power near zero by a smooth function identically zero there. The trace derivative then follows by the [spectral derivative formula](https://people.orie.cornell.edu/aslewis/publications/96-derivatives.pdf) and cyclicity of trace. Differentiating the quotient against every $L$ proves the equality, including when some samples are singular.

Scale the minimizer so $\max_j\|H_j\|=1$, using operator norm. Define
\[
 t=\|A\|,\qquad q=\|\mathbb E_j |H_j|^s\|=r t^s .
\]
We have $0<t\le1$. For each unit vector $u$,
\[
 |\langle u,H_j u\rangle|\le \langle u,|H_j|^s u\rangle
\]
by the scalar comparison on $[-1,1]$. Averaging gives $t\le q$.

## A reconstruction with seven weights

Set $\kappa=1+1/c$ and $d=(7-5\kappa)/2$. Use weights $g_0=g_{\pm1}=g_{\pm2}=\kappa$ and $g_{\pm3}=d$. Since $3/4<c\le1$, $|d|<\kappa$. For every $i$,
\[
 7H_i=\sum_j g_{j-i}H_j.
\]
For $i=0$ the sum of all samples is $7A$ and the two distant samples sum to $2(A-c(B+C))$. Substitution proves the identity. Translation proves the other six cases.

Take a sample of norm one and one of its unit eigenvectors with eigenvalue of absolute value one. Evaluating the reconstruction there gives $1\le\kappa q$. Thus
\[
 7r^{1/(1-s)}=7q(q/t)^{s/(1-s)}\ge7q\ge7/\kappa=\theta .
\]
The estimate at the minimizer proves it in that whole size. Dilation then gives the assertion for the original complex matrices.

## Uniform improvement when the exponent is at least one half

For $1/2\le s<1$ put $P=1/(1-s)\ge2$. The score is $7t(q/t)^P$. We have $q\ge 473/1000$ because $c\ge1-(\pi/7)^2/2\ge719/800$ using $\pi<3.15$.

* If $t\le23/50$, the score is at least $7q^2/t\ge1566103/460000>17/5$.
* If $t\ge1/2$, it is at least $7t\ge7/2$.
* In the remaining interval the third moment supplies the missing estimate.

Change the overall sign if needed and choose a unit vector $u$ with $Au=tu$. Write $V_j=H_j-A$ and $m_i=\mathbb E_j\langle u,H_j^i u\rangle$. Both $\mathbb E V_j$ and $\mathbb E V_j^3$ vanish. In the latter expansion each ordered word has frequency $\pm1$ or $\pm3$, so no commutativity is required. With $v=\mathbb E\|V_j u\|^2$ we obtain
\[
 m_1=t,\qquad m_2=t^2+v,\qquad
 m_3=t^3+2tv+\mathbb E\langle V_j u,A V_j u\rangle
 \le3t m_2-2t^3 .
\]

Put $D=\tfrac43(1-s)$. On the entire interval $-1\le x\le1$ one has
\[
 |x|^s\ge x+D x(1-x)(1+x-3t).
\]
For $x\ge0$ use $x^s\ge x+(1-s)x(1-x)$ from the previous note, and $\tfrac43(1+x-3t)\le\tfrac43(2-3\cdot23/50)<1$. For $x=-y\le0$, the right side becomes $-y+D y(1+y)(y+3t-1)\le y$, since $D\le2/3$, $1+y\le2$ and $y+3t-1\le3/2$. Also $y\le y^s$.

Apply this scalar inequality spectrally and average in the state $u$. The second moment cancels:
\[
 q\ \ge\ t+D\big((1-3t)t+3t m_2-m_3\big)
 \ \ge\ t\big(1+D(1-t)(1-2t)\big).
\]
Bernoulli’s inequality gives
\[
 7t(q/t)^P\ge7t\left(1+\tfrac43(1-t)(1-2t)\right)
 \ge106421/31250>17/5 .
\]
For the last step use $t(1-t)\ge(23/50)(27/50)$. The resulting affine lower bound is increasing. This proves the uniform separation.

## Connection to Li’s parameters and to arbitrary powers

The [seven-block reduction](CIRCULANT-FITTING-MATRICES.md) and [Hölder argument](FOURIER-PINCHING.md) give $O_p(C_7)\ge7(\inf r)^{1/(1-s)}$ with $s=p/(p+1)$. Only that direction is needed. For the upper estimate use the seven edges as coordinates, $S=I_7$ and the diagonal projection onto the two edges incident to each vertex. Distinct nonneighbors have disjoint edge sets and each compression has Schatten $p$-moment two.

For a matrix-valued polynomial on $(\mathbb Z/7)^n$ with frequencies in $\{0,\pm1\}^n$, apply the one-variable inequality with the other coordinates fixed. A slice with zero mean satisfies the moment inequality trivially. Iterating gives $\mathbb E\Phi_s(H)\ge (b/7)^{n(1-s)}\Phi_s(\mathbb E H)$ with $b=\theta$ or $17/5$ as above. This allows arbitrary correlations.

Even a non-translation-invariant block matrix $M$ supported on the diagonal and edges of the strong power satisfies
\[
 \Phi_s(M)\ \ge\ (b/7)^{n(1-s)}\Phi_s(\operatorname{diag}_{\rm blocks} M).
\]
Indeed enlarge each vertex block by indices $u,v$ in the same group. Set $N_{xy}[u,v]=M_{uv}$ if $u-x=v-y$, and zero otherwise. Relabeling $(x,u)$ by $(u,u-x)$ gives $7^n$ copies of $M$ and the same number of copies of its block diagonal upon pinching. Yet $N_{xy}$ depends only on $y-x$ and vanishes outside $\{0,\pm1\}^n$ in that displacement. Fourier transformation therefore gives the polynomial samples in a direct sum with common diagonal block equal to their mean. Apply the preceding inequality and cancel the multiplicity.

## Scope of verification

[Fourteen Lean lemmas](disjoint-boxes/SevenPointBarrier.lean) check the scalar reconstruction and spectral estimates, elimination of the peak, the signed cubic inequality, moment cancellation and the final case split under the displayed hypotheses. The source imports [FourierPinching](disjoint-boxes/FourierPinching.lean). [Compiler receipt](seven-point-barrier-verification.json) · [Exact replay](disjoint-boxes/seven_point_barrier.py) · [Replay output](disjoint-boxes/seven-point-barrier-replay.json)

The replay checks all 21 shifted Fourier identities in the seventh cyclotomic field, the surviving ordered words through degree three, the rational thresholds and the translation permutation at lengths one and two. The matrix minimization, trace derivative, spectral averaging and general Fourier reductions are proved in prose. The original asymptotic strict-gap problem remains open.
