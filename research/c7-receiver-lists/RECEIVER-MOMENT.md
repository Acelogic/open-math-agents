# A cubic receiver count equivalent to the seven-cycle gap

For a nonempty independent code $C$ of length $n$ in the strong powers of $C_7$, write $M=|C|$. Set
\[
 c=\cos(\pi/7),\quad \beta=1/(2c),\quad \kappa=1+2\beta,\quad
 a=1/\kappa,\quad \theta=7a.
\]
Use the kernel $K(0)=1$, $K(\pm1)=\beta$, zero elsewhere, and the probability law $W=aK$. Let
\[
 g_C(y)=\sum_{x\in C}\prod_{i=1}^n K(y_i-x_i),\qquad
 J(C)=\frac{\sum_y g_C(y)^3}{M\kappa^n}.
\]
One can sample a uniformly random codeword, add independent $W$ noise to every letter and call the result $Y$. Its law is $g_C/(M\kappa^n)$. Thus $J(C)=\mathbb E[g_C(Y)^2]$. The numerator counts ordered triples with the weights induced by sharing a receiver. These weights differ from the [integer weights](TERNARY-RECEIVER-TRIPLES.md).

**Theorem.** Every code satisfies
\[
 (M/\theta^n)^2\le J(C)\le 1.
\]
Moreover,
\[
 \boxed{\Theta(C_7)<\theta\quad\Longleftrightarrow\quad
 \exists\,b\in(0,1)\ \forall n\ge1\ \forall C,\quad J(C)\le b^n.}
\]
The strict inequality is **open**. In particular, checking a collection of short codes does not prove the uniform saving.

The [Lean proof](disjoint-boxes/ReceiverMoment.lean) gives the unconditional upper bound, a mixed version, and the implication from uniform saving to both the original strict inequality and [upstream H1](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1). The opposite direction uses the matrix argument below, with an [exact rational replay](disjoint-boxes/receiver_moment.py). That argument is in prose.

## The basic moment estimate

The eigenvalues of the circulant matrix $K$ are $\lambda_q=1+2\beta\cos(2\pi q/7)$ for $q\in\mathbb Z/7$. Only the two with $q=\pm3$ vanish. Use the unit vectors
\[
 v_x(q)=\sqrt{\lambda_q/7}\exp(2\pi iqx/7),\qquad
 v[x]=\bigotimes_i v_{x_i}.
\]
Their Gram matrix on words is $K^{\otimes n}$. For an independent code the corresponding vectors are orthonormal. Let $f_C=\sum_{x\in C}v[x]$. Then $\|f_C\|^2=M$ and $\langle v[y],f_C\rangle=g_C(y)$.

For **any** other independent code $D$ of the same length and any shift $t$, Bessel's inequality gives $\sum_{x\in D} g_C(x+t)^2\le M$. Averaging over the product noise gives
\[
 \sum_y g_D(y)g_C(y)^2\le M\kappa^n. \tag{1}
\]
In particular $J(C)\le1$. Equivalently, the order-three Rényi entropy of $Y$ is at least $\log(M\kappa^n)$, by cubing its probabilities and summing. Jensen applied to the uniform average of $g_C$, which equals $M/\theta^n$, gives the lower bound on $J$. In Lean the tangent inequality $z^3\ge3u^2 z-2u^3$ directly turns $J(C)\le r^{2n}$ into $M\le(r\theta)^n$ for any $r>0$.

## A stronger bound on each Fourier component

Define the positive diagonal operator $L$ on the seven frequency coordinates by $L_{qq}=\sqrt{\gamma_q}$, where
\[
 \gamma_0=\gamma_{\pm3}=1,\qquad
 \gamma_{\pm1}=257/250,\qquad \gamma_{\pm2}=8/5 .
\]
The choice at the two vanishing modes is immaterial for $f_C$. We prove, for **every** vector $f$ and independent $D$,
\[
 \sum_y \frac{g_D(y)}{\kappa^n}\,|\langle v[y],f\rangle|^2
 \le \|(L^{-1})^{\otimes n}f\|^2. \tag{2}
\]
In particular (1) improves by a computable factor depending only on $C$.

For each letter $x$ form three columns $H_x$ indexed by $t=-1,0,1$, namely $\sqrt{W(t)}L v_{x-t}$. We extend them into a larger space so that each triple is orthonormal and triples for nonconfusable letters have orthogonal spans. This requires a positive semidefinite completion of a small Gram matrix.

Let $p=1-a$ and rotate the columns by multiplying $H_x$ on the right by $O^\top$, where the rows of $O$ are
\[
 (\sqrt{p/2},\sqrt a,\sqrt{p/2}),\quad
 (1/\sqrt2,0,-1/\sqrt2),\quad
 (\sqrt{a/2},-\sqrt p,\sqrt{a/2}).
\]
These are orthonormal. Concatenate the rotated columns into $H$. Specify a real symmetric matrix $B$ with $3\times3$ blocks, diagonal blocks $I$, block $(x,x-1)$ equal to $A$, block $(x,x+1)$ equal to $A^\top$, and zeros elsewhere. Use
\[
 A=\begin{pmatrix}
 \beta&0&0\\
 0&\beta-u&h\sqrt a\\
 0&-h\sqrt a&\beta-v
 \end{pmatrix},
 \qquad u=1/40,\ v=1,\ h=93/200.
\]
We check $B-H^*H\succeq0$. Append rows with this residual Gram matrix to $H$, then undo the rotations within each triple. The extra rows realize the desired extension. Tensor products of the extended triples, indexed by the words of $D$, now form one orthonormal family. Apply Bessel to $(L^{-1})^{\otimes n} f$ embedded with zero extra components. Its inner products with the extended family have squared moduli $\prod_i W(t_i)\,|\langle v[x-t],f\rangle|^2$ for $x\in D$. Summing proves (2).

### Checking the matrix

In the subspace of block vectors with entries $e^{-2\pi iqx/7}d$ let $\zeta=e^{2\pi iq/7}$, $X=\Re\zeta$, $S=\Im\zeta$. The block of $B$ is $I+\zeta A+\bar\zeta A^\top$. The block of $H^*H$ is $\lambda_q\gamma_q d_q d_q^*$, where the three entries of $d_q$ are the rotation by $O$ of $(\sqrt{W(t)}\zeta^t)_t$, giving
\[
 d_q=(a+pX,\ -i\sqrt p S,\ \sqrt{ap}(X-1))^\top .
\]
Conjugate frequencies need only one check. At zero the constant entry of the difference cancels, leaving diagonal entries $\kappa-2u,\kappa-2v$. For $q=1,2,3$ set $F=p(1-X^2)$ and $G=ap$. The congruence by $\operatorname{diag}(1,-i\sqrt p S,\sqrt G)$ is invertible and gives the real difference
\[
 \begin{pmatrix}
 \lambda_q&0&0\\
 0& F(\lambda_q-2uX)&-2hG(1-X^2)\\
 0&-2hG(1-X^2)&G(\lambda_q-2vX)
 \end{pmatrix}
 -\lambda_q\gamma_q zz^\top,\quad
 z=(a+pX,F,G(X-1))^\top .
\]
For $q=3$, $\lambda_q=0$ and the first row and column vanish exactly. All ten leading minors of the remaining blocks of sizes $2,3,3,2$ are strictly positive. The [replay output](disjoint-boxes/receiver-moment-replay.json) includes enclosures. The only algebraic input is $0.90096886790241<c<0.90096886790242$, obtained by bracketing the root of $8c^3-4c^2-4c+1$ on its increasing branch above $3/4$. The three cosine values used are $2c^2-1,3c-4c^3,-c$.

## Why this gives the reverse implication

For $s\in(\mathbb Z/7)^n$ put $P_C(s)=|f_C(s)|^2/M$ and $d(s)=|\{i:s_i\ne0\}|$. This is a probability distribution with zero mass whenever a letter is $\pm3$. By (2) on $D=C$ with $f=f_C$,
\[
 J(C)\le \mathbb E_{P_C}\prod_i\gamma_{s_i}^{-1}
 \le \mathbb E_{P_C}\rho^{d(s)},\qquad \rho=250/257<1.
\]
The character sum over $C$ has modulus at most $M$. Hence
$P_C(s)\le (M/\theta^n)\prod_i(\lambda_{s_i}/\kappa)$.
The letter weights $\lambda_q/\kappa$ sum to $\theta$ and equal one at zero. For any integer $m\ge1$, Jensen and the last estimate yield
\[
 J(C)^m \le \mathbb E_{P_C}\rho^{m d(s)}
 \le \frac M{\theta^n}(1+(\theta-1)\rho^m)^n. \tag{3}
\]
If $\Theta(C_7)<\theta$, take $m$ so large that $(\Theta(C_7)/\theta)(1+(\theta-1)\rho^m)<1$. Every nonempty independent code has $M\le\Theta(C_7)^n$. Taking the $m$th root in (3) proves the claimed uniform saving.

## A limitation of optimizing one-site posterior statistics

For the [posterior experiment](TERNARY-RECEIVER-TRIPLES.md) use $F(x,y,z)=\sum_t W(t-x)W(t-y)W(t-z)$ and $H^0_y(x,z)=F(x,y,z)/a^2$. The triple sum with these weights is exactly $\kappa^{-n}\sum_y g_C(y)^3$. In the [shared projection framework](SHARED-TRIPLE-GRAM.md) it has a certificate with squared input norms one. Use the direct sum of $\sqrt{W(t)}v_x$ over $t$ as input, and in summand $t$ project onto the span of $v_{y+t}$. This gives $P_y=H_y^0$.

Write $n_x=(\cos(6\pi x/7),\sin(6\pi x/7))$, and set
\[
 B_h(x,y,z)=1+h(n_x\cdot n_y+n_y\cdot n_z+n_z\cdot n_x),\qquad
 \mu_h(x,y,z)=F(x,y,z)B_h(x,y,z)/7.
\]
For $0\le h\le1/(2c^2)$ these are the rotation-averaged one-site posterior laws. Nonnegativity follows from the lower bound $-3/2$ on the sum of the three inner products, by squaring $n_x+n_y+n_z$. The probabilities sum to one since convolution with $W$ kills $n_x$.

For each such law and any competing shared projection certificate with squared input norms at most one and nonnegative matrices $H_y$,
\[
 \mathbb E_{\mu_h}\frac{H_y(x,z)}{H_y^0(x,z)}\le1. \tag{4}
\]
Ratios are taken on the support. The same holds for a joint certificate on $k$ sites against a product of these laws, with the product denominator. In particular no such certificate gives a positive expected log improvement over $H^0$ on that product law. The result does not require the actual posterior of a long code to be a product.

To verify (4), the complementary input vectors are $\ell_x=(\sqrt a,\sqrt{a/c}\,n_x)$. They have norm one, and adjacent letters are orthogonal. On $\mathbb R^3\otimes\mathbb R^3$ use projections $L_y=\ell_y\ell_y^\top\otimes I$. Embed the input space isometrically by
\[
 J e_0=e_0\otimes e_0,\qquad
 J e_i=hc\,e_i\otimes e_0+\sqrt{1-h^2c^2}\,e_0\otimes e_i\quad(i=1,2).
\]
Then
\[
 J^\top L_yJ =
 a\begin{pmatrix}
 1&h\sqrt c\,n_y^\top\\
 h\sqrt c\,n_y&(1-h^2c^2)I+h^2c\,n_y n_y^\top
 \end{pmatrix}
 \succeq T_y:=a\begin{pmatrix}
 1&h\sqrt c\,n_y^\top\\
 h\sqrt c\,n_y&hcI
 \end{pmatrix}\succeq0.
\]
Indeed $hc\le\beta$, $1-\beta^2>\beta$, and the Schur complement in $T_y/a$ is $hc(I-h n_y n_y^\top)$. The complementary matrix is $\ell_x^\top T_y\ell_z=a^2 B_h(x,y,z)$. The complementary projections on adjacent letters are orthogonal. Applying the tensor projection inequality (2) in the [shared projection proof](SHARED-TRIPLE-GRAM.md) gives $\sum_{x,y,z}H_y(x,z)a^2 B_h(x,y,z)\le7$ and its $k$-site counterpart with right side $7^k$. Dropping terms outside the support proves (4). The same expectation bound applies to convex mixtures of the indicated product laws. A [separate two-coordinate test](POSTERIOR-PAIR.md) rules out one family of correlated priors on linearly many disjoint pairs, even though these priors give uniform outputs.

## Further finite checks and reproduction

The next moment is a useful boundary test. For $J_j(C)=\sum_y g_C(y)^j/(M\kappa^n)$, the two five-site 367-word codes have $J_4<0.813$. Every two-site nonempty code satisfies $J_4<0.96717$. Translate one word to zero, then recursively include compatible words in strictly decreasing order. This lists 242,972 codes including nonmaximal ones. The replay uses $\beta<0.554959$ in the numerator and $\beta>0.554958$ in the denominator. For $C=\{0,2,4\}$ at length one, $J_4<0.984$ but $J_5>1.0228$. Hence the same constant-one estimate fails at order five. The [fourth-moment counterexample](FOURTH-MOMENT.md) shows that the constant-one bound already fails at order four. A [stronger positive result](RECEIVER-POWER.md) gives a power of the code density at orders three and 716/237 for every code.

Run `python3 -I disjoint-boxes/receiver_moment.py` from this research folder and compare stdout with the [exact replay](disjoint-boxes/receiver-moment-replay.json). It uses only the Python standard library and reads the [first](phase-patterns/seed367.json) and [second](phase-patterns/seed367-distant.json) codes. For Lean, compile [ErasureOrthogonal](disjoint-boxes/ErasureOrthogonal.lean) and then [ReceiverMoment](disjoint-boxes/ReceiverMoment.lean) with the upstream project imports available. The [Lean 4.33.1 receipt](receiver-moment-verification.json) includes the flags, input hashes and axiom audit of 20 declarations. The explicit hypothesis `CubicGap` remains unproved.
