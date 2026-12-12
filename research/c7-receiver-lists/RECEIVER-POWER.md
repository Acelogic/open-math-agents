# Receiver moment bounds beyond order three on the seven-cycle

For an independent code $C$ in the strong power of $C_7$ of length $n$, let $M=|C|>0$. Write
\[
 c=\cos(\pi/7),\quad \beta=1/(2c),\quad \kappa=1+2\beta,\quad
 \theta=7/\kappa,\quad A=M/\theta^n.
\]
Set $K(0)=1$, $K(\pm1)=\beta$, with zero elsewhere. The receiver load is $g(y)=\sum_{x\in C}\prod_i K(y_i-x_i)$. Use uniform expectation on the $7^n$ receivers, so $\mathbb E g=A$. Write $J_p=\mathbb E g^p/A$.

**Theorem.** The following bounds hold for every such code, with no prefactors.
\[
 \boxed{\quad J_3\le A^{1/51},\qquad J_{716/237}\le A^{1/79}.\quad} \tag{1}
\]
The second order is about $3.021097$. The [earlier estimate](RECEIVER-MOMENT.md) gave $J_3\le1$ and a reverse implication with an exponential loss depending on an auxiliary integer. The first inequality in (1) gives a direct power of the density. For example, $M\le b^n$ implies $J_3\le(b/\theta)^{n/51}$. In the other direction Jensen gives $J_p\ge A^{p-1}$.

The bound $J_4\le1$ is false. A [length-178 code](FOURTH-MOMENT.md) violates it. The [strict gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open. In (1), $A$ could still be $\exp(-o(n))$. A uniform exponential saving at either order would settle the seven-cycle step.

## Two estimates for the same Fourier map

Use the unitary characters $\chi_j(y)=\exp(2\pi i j y/7)$, orthonormal in uniform probability measure. Let
\[
 w_j=\frac{c+\cos(2\pi j/7)}{1+c},\qquad
 \gamma_0=1,\quad\gamma_{\pm1}=10297/10000,\quad \gamma_{\pm2}=8/5.
\]
Keep only frequencies with letters in $\{0,\pm1,\pm2\}$ since $w_{\pm3}=0$. Use $w_s,\Gamma_s,\chi_s$ for products of the respective letter quantities. Put
\[
 Tf=\sum_s\sqrt{w_s}\, f_s\chi_s.
\]
All vector norms on coefficients use counting measure. For the specific vector
$f_s=\theta^{-n}\sqrt{w_s}\sum_{x\in C}\overline{\chi_s(x)}$
one has $Tf=g$ and $\sum_s|f_s|^2=A$. Indeed $K=\theta^{-1}\sum_j w_j\chi_j$ and the product kernel restricts to the identity on $C$.

For **arbitrary** coefficients $v$ the first estimate is
\[
 \mathbb E\,g\, |Tv|^2\le\sum_s\Gamma_s^{-1}|v_s|^2. \tag{2}
\]
Apply the [three-column dilation](RECEIVER-MOMENT.md#checking-the-matrix) with the new parameters
\[
 u=261/10000,\qquad v_{\rm block}=10549/10000,\qquad h=1/2
\]
and the gains above. In that proof the unit vectors have Fourier coordinates of magnitude $\sqrt{w_j/\theta}$, so the squared inner products are $\theta^{-n}|Tv|^2$ after reflecting frequencies. The factor $\kappa^{-n}$ turns this into uniform expectation since $\kappa\theta=7$. The same completion works because only positivity of the residual matrices is needed. The [rational replay](disjoint-boxes/receiver-power-replay.json) verifies all ten leading minors after the exact null directions at frequencies 0 and 3 are removed. The smallest lower endpoint exceeds $0.00000256$.

The second estimate, now under uniform measure alone, is
\[
 \|Tv\|_q^2 \le \sum_s\Gamma_s^t|v_s|^2,\qquad
 (q,t)\in\{(3,49/3),(8,59)\}. \tag{3}
\]
Here $\|F\|_q=(\mathbb E |F|^q)^{1/q}$. The proof below gives the constants directly. The general technique is [hypercontractivity on finite probability spaces](https://www.impan.pl/shop/publication/transaction/download/product/89623).

### Proof of (3)

For one site write a real trigonometric polynomial as $m+Y_1+Y_2$, with $Y_i$ supported on frequencies $\pm i$. Change the overall sign so $m\ge0$. Write $Y=Y_1+Y_2$, $U=\mathbb E Y_1^2$, $V=\mathbb E Y_2^2$, $h^2=U+1000V$ with $h\ge0$. We will show
\[
 \|m+Y\|_3^2\le m^2+2h^2,\qquad
 \|m+Y\|_8^2\le m^2+7h^2.
\]
One has $\mathbb E Y=0$, $\mathbb E Y^2=h^2-999V$ and
$\|Y\|_\infty\le\sqrt{2U}+\sqrt{2V}\le3h/2$ by the two Fourier coefficients in each band. Since three frequencies chosen from $\pm1$ cannot sum to zero modulo seven, $\mathbb E Y_1^3=0$. Factoring $Y^3-Y_1^3$ and applying Cauchy gives $|\mathbb E Y^3|\le 6h^2\sqrt V$. For $j\ge4$, $\mathbb E |Y|^j\le(3/2)^{j-2}h^j$.

For the cubic, assume $h>0$ by the constant case. When $m\ge3h/2$, $m+Y\ge0$. Completing a square gives
\[
 \mathbb E|m+Y|^3 \le m^3+3mh^2-2997mV+6h^2\sqrt V
 \le m^3+3mh^2+h^4/(2m).
\]
Its last square is at most $(m^2+2h^2)^3$ by expansion and $h\le m$. Otherwise put $x=m/h\le3/2$. Cauchy on the second and fourth moments gives
\[
 h^{-6}(\mathbb E|m+Y|^3)^2
 \le (x^2+1)(x^4+6x^2+4x/5+9/4)\le (x^2+2)^3.
\]
For the last inequality the difference is $x^2(15/4-x^2)+23/4-(4/5)(x^3+x)>0$ on this interval.

For the eighth moment the cubic term is at most $336m^5h^2\sqrt V$. Absorb it using $28\cdot999m^6V+2m^4h^4$. Bound all terms of degree $j\ge4$ in $Y$ by the estimates above. Split odd monomials equally between the two adjacent even monomials by the arithmetic-geometric mean inequality. In order of increasing degree in $h$ the resulting coefficients are at most
\[
 1,\quad 28,\quad 254,\quad 2133/8,\quad 2673/64.
\]
They are bounded term by term by the coefficients of $(m^2+7h^2)^4$.

For $j=1,2$ put $d_1=1,d_2=1000$. The [integer checks](disjoint-boxes/receiver_power.py) give
$(2d_j w_j)^3<\gamma_j^{49}$ and $7d_j w_j<\gamma_j^{59}$, using $w_1<0.802,\ w_2<0.357$. By Parseval these inequalities give (3) in one position for real output. For complex output apply the triangle inequality in $L^{q/2}$ to the squares of the real and imaginary parts. Their weighted Fourier energies add because the weights are symmetric in the frequency.

Finally apply the one-site inequality in the last position. The squared output norm there is bounded by the weighted sum of squared coefficient functions on the remaining positions. Taking the $L^{q/2}$ norm of this sum, using the triangle inequality, and applying induction to each function proves (3) for every length.

## Proof of the cubic bound

Let $U=\mathbb E g^3>0$ and $z=T^*(g^2)$, with the adjoint using uniform measure on receivers. Cauchy applied to $U=\langle Tf,g^2\rangle$ gives
\[
 U^2\le A\sum_s |z_s|^2.
\]
From (2), $|\langle Tv,g^2\rangle|^2\le U\sum_s \Gamma_s^{-1}|v_s|^2$ for every $v$, by Cauchy applied with measure $g$ times the uniform law. From (3) at $q=3$, Hölder instead gives $|\langle Tv,g^2\rangle|^2\le U^{4/3}\sum_s \Gamma_s^{49/3}|v_s|^2$. Taking the two dual norms yields
\[
 \sum_s\Gamma_s|z_s|^2\le U,\qquad
 \sum_s\Gamma_s^{-49/3}|z_s|^2\le U^{4/3}.
\]
Apply Hölder with weights $49/52,3/52$ so that the powers of $\Gamma_s$ cancel. Then $(\sum_s|z_s|^2)^{52}\le U^{49}U^4$. Thus $U^{104}\le A^{52}U^{53}$, or $J_3\le A^{1/51}$.

[Lean](disjoint-boxes/ReceiverPower.lean) verifies the finite interpolation and the last implication with the coefficient estimates and Cauchy bound as hypotheses. The [audit](receiver-power-verification.json) covers both declarations. The dilation, norm estimates and their application to the receiver are mathematical arguments in this note.

## Proof above order three

Fix a threshold $B>0$ and split $g=g_{\rm lo}+g_{\rm hi}$ by retaining frequencies $\Gamma_s\le R$ in $g_{\rm lo}$. From (2) and (3) at $q=8$,
\[
 \mathbb E\,g\,|g_{\rm hi}|^2\le A/R,\qquad
 \mathbb E |g_{\rm lo}|^8\le R^{236} A^4.
\]
On $g\ge B$ at least one of the two parts has modulus at least $g/2$. Thus
\[
 \mathbb E[g^3\,\mathbf1_{\{g\ge B\}}]
 \le 4 A/R+256 B^{-5} R^{236} A^4
 =260 A^{1+1/79} B^{-5/237}
\]
for $R=(B^5/A^3)^{1/237}$. This also works for $R<1$ with an empty low part.

Every positive load lies between $\beta^n$ and $7^n$. Divide this interval into dyadic ranges $[B,2B)$. There are at most $4n+2$ ranges because $\beta>1/2$. Multiplying the tail estimate by $(2B)^{5/237}$ on each range and adding gives
\[
 \mathbb E g^{716/237}\le 260\cdot2^{5/237}(4n+2) A^{1+1/79}.
\]
Apply this to $k$ Cartesian copies of $C$. The load factors, the density becomes $A^k$, and the prefactor grows only linearly in $k$. Taking $k$th roots and letting $k$ grow proves (1) at the exact endpoint.

## Consequences for arbitrary weights

Both estimates extend to arbitrary nonnegative input weights $b_x$ on the code. For $(p,\alpha)=(3,1/51)$ or $(716/237,1/79)$ put $r=p/(1+\alpha)$. Then
\[
 \left\|\sum_{x\in C} b_x K^{\otimes n}(\cdot-x)\right\|_p
 \le \left(\theta^{-n}\sum_{x\in C} b_x^r\right)^{1/r}. \tag{4}
\]
For an indicator this is (1) on a subcode. For a general vector take $k$ copies and partition the product by how often each input word occurs. Each of at most $(k+1)^M$ classes carries a constant weight. Its contribution to the norm is at most the right side of (4) raised to $k$ by the indicator result. Use the triangle inequality, take roots and let $k$ grow for fixed $C$.

For instance, let $X$ have any probability law supported on $C$ and let $Y$ be obtained by adding independent noise $K/\kappa$ in each position. For order $s>1$ write $H_s(X)=(1-s)^{-1}\log\sum_x\Pr(X=x)^s$. At the cubic endpoint (4) implies
\[
 n\log 7-H_3(Y)\le \frac{101}{102}\bigl(n\log\theta-H_{153/52}(X)\bigr).
\]
Indeed the left side is $\tfrac12\log\bigl(\theta^{3n}\|\sum_x\Pr(X=x)K^{\otimes n}(\cdot-x)\|_3^3\bigr)$. This statement includes highly nonuniform priors on an arbitrary independent code.

## Reproduction

Run `python3 -I disjoint-boxes/receiver_power.py` in the research folder and compare stdout with the [stored replay](disjoint-boxes/receiver-power-replay.json). It loads the interval and determinant routines from [the earlier checker](disjoint-boxes/receiver_moment.py) and uses the Python standard library. To reproduce the Lean audit, compile [ErasureOrthogonal](disjoint-boxes/ErasureOrthogonal.lean), [ReceiverMoment](disjoint-boxes/ReceiverMoment.lean) and then [ReceiverPower](disjoint-boxes/ReceiverPower.lean) with the upstream project dependencies on the search path.

