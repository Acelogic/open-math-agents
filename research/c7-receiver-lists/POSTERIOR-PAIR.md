# A two-coordinate obstruction from the true posterior of a seven-cycle code

A uniform noisy output can hide a correlation between two input symbols. This note gives an explicit correlation of that kind, realizes it at a conditional observation in an actual code, and proves that it cannot recur too often in a code approaching the Lovász rate. The argument uses the full posterior, with no erasures. The [unrestricted gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open.

Use the [receiver kernel](RECEIVER-MOMENT.md) $K(0)=1$, $K(\pm1)=\beta=1/(2\cos(\pi/7))$, zero elsewhere. Write $\kappa=1+2\beta$, $a=1/\kappa$, $\theta=7a$, $W=aK$. All letters are modulo seven. All logarithms are natural.

Let $X$ be uniform on a nonempty length-$n$ independent code $C$, $M=|C|$, and $Y=X+U$ with independent noise of law $W$. For a pair of positions $B$ write
\[
 r_B=\mathcal L(X_B\mid Y_{B^c}).
\]
It is a random prior before revealing the two outputs in $B$. The reference family $r_j^*$ is the law of
\[
 (A,\ 2A+3Z+j),\qquad A\text{ uniform},\quad Z\sim W\text{ independent of }A,
 \qquad j\in\mathbb Z/7.
\]

**Rate exclusion.** Fix $m>0$ disjoint ordered pairs of positions. One can choose a separate fixed reflection of either coordinate in each pair. If the reflected priors satisfy
\[
 \frac1m\sum_B \mathbb E\min_j \operatorname{TV}(r_B,r_j^*)\le 1/4000,
 \qquad\text{then}\qquad
 M\le\theta^n\exp(-9m/10^6).
 \tag{1}
\]
For a pairing of all positions this implies $M^{1/n}<3.317653$. The intercept $j$ can depend on the observed context. In particular, a sequence approaching $\theta$ cannot satisfy this condition on even one matching of positive linear size. The result is restricted to the displayed condition on the average of the conditional laws.

## Why the example passes a uniformity check

After adding fresh $W$ noise in both positions, the second output minus twice the first minus $j$ is $3Z-2U_1+U_2$. It is independent of the first output by uniformity of $A$. Its mass at zero is $a^3(1+2\beta^3)$ and the mass at each other letter is $a^3(\beta+2\beta^2+\beta^3)$. These are equal because $\beta^3-2\beta^2-\beta+1=0$. The entire output is uniform, as are both input marginals.

The prior occurs at a genuine observation. Take the 21 length-six words $(x,2x+3z,e(x),z)$ for $x\in\mathbb Z/7$ and $z\in\{0,\pm1\}$ where $e$ encodes $x$ injectively in three $\pm1$ signs. Different first letters are separated by the tag. At the same first letter, $z=0$ and a nonzero $z$ are separated by the second coordinate, and opposite nonzero $z$ by the last coordinate. Given four zeros at the last four outputs, the likelihood of a word is $(a\beta)^3 W(z)$. The first two inputs therefore have law $r_0^*$. This example only claims positive probability of that observation.

## An entropy inequality for disjoint tests

Given $Y$, draw $X^1,X^2$ independently from the true posterior. Define a one-letter difference kernel
\[
 L(d)=\frac{1}{\kappa}\sum_t K(t)K(t-d).
\]
Its matrix is $K^2/\kappa$ with ordinary matrix multiplication. Because every eigenvalue of $K$ lies in $[0,\kappa]$, we have $0\preceq L\preceq K$. On two letters choose
\[
 G(u,v)=K(u)\mathbf 1_{\{u+v=0\}},\qquad
 R(u,v)=\frac{G(u,v)}{L(u)L(v)}.
\]
Set the ratio to zero when the denominator vanishes. The matrix for $G$ splits into copies of $K$ on lines of constant coordinate sum. It is positive semidefinite, has unit diagonal, and is supported on confusable differences. Its support is contained in that of $L\otimes L$.

Let $d_B=X^1_B-X^2_B$ and fix $0<\epsilon<1$. For any fixed matching and orientations, put
\[
 S=\sum_B\log(1+\epsilon(R(d_B)-1)).
\]
Orientations reflect or reorder the two letters in both draws. The following inequality holds at every length:
\[
 \boxed{D_{\rm KL}(P_Y\Vert\mathrm{Unif})+\mathbb E S
                   \le n\log\theta-\log M.} \tag{2}
\]
To see it, take the tensor product $H$ of $(1-\epsilon)L\otimes L+\epsilon G$ over tested pairs, with $L$ on unpaired letters. Replacing $L$ by $K$ everywhere gives a larger matrix in positive semidefinite order, using tensor monotonicity on positive semidefinite factors. This larger matrix restricts to the identity on $C$. Thus $\sum_{x,z\in C}H(x,z)\le M$.

Writing $p$ for the law of $Y$, Bayes' formula gives
\[
 \mathbb E[7^n p(Y)\exp S]
 =\frac{7^n}{M^2}\sum_{x,z\in C}\sum_y
      W^{\otimes n}(y-x) W^{\otimes n}(y-z)\exp S(x,z)
 =\frac{\theta^n}{M^2}\sum_{x,z\in C}H(x,z)
 \le\frac{\theta^n}{M}.
\]
The second equality uses $\sum_t W(t)W(t-d)=aL(d)$. At differences with $L(d)=0$ both sides of the local identity vanish. Jensen gives (2).

There is also an adaptive version. Choose a test index $T$ in a finite menu, potentially using the observed data. Write $\pi_t=\Pr(T=t)$, ignoring zero probabilities. Then (2) holds with $S_T$ and the extra term $H(T)$ on the right. Indeed $\mathbb E[7^np(Y)e^{S_T}\pi_T]$ is bounded by the sum of the fixed-test bounds weighted by $\pi_t$, after dropping the indicator of selection from each nonnegative summand. Apply Jensen. This permits choices of sublinear entropy at sublinear cost.

## Evaluating the test

For a prior $r$ on two letters, let $P_r$ be the joint law of its noisy output and two independent posterior draws. If the noisy output is uniform then
\[
 \mathbb E_{P_r} R=\theta^2\sum_{x,z}r(x)r(z)G(x-z).
\]
Indeed each ordered pair of inputs has posterior-pair probability $49a^2r(x)r(z)\prod_i L(x_i-z_i)$. At $r_j^*$ the quadratic form is $a^2(1+6\beta^2)/7$. Equal first letters contribute $a^2(1+2\beta^2)/7$. A first-letter difference of $1$ or $-1$ forces the noise-letter difference to be its negative and gives the two remaining contributions, together $4a^2\beta^2/7$. Therefore
\[
 \mathbb E_{P_{r_j^*}} R=7a^4(1+6\beta^2)>1.00590623 .
\]
For comparison, the uniform prior gives $\mathbb E R=a<1$. This is one reason that proving (2) alone does not settle the unrestricted problem.

For any priors $r,r'$, $\operatorname{TV}(P_r,P_{r'})\le3\operatorname{TV}(r,r')$. At a fixed output write $p,q$ for its two probabilities and $u,v$ for the posteriors, chosen arbitrarily at null outputs. Expand
\[
 p\,u\otimes u-q\,v\otimes v=(pu-qv)\otimes u+v\otimes(pu-qv)+(q-p)v\otimes u.
\]
Sum the absolute values and use contraction under marginalization. The two joint one-draw laws have total variation exactly $\operatorname{TV}(r,r')$ because they use the same channel.

The only positive scores $R$ are $1/L(0)^2$ and $\beta/L(1)^2$, both less than $2.01$. Conditional on $Y_{B^c}$ the law of the local experiment is exactly $P_{r_B}$. Thus the hypothesis of (1) gives an average $\mathbb E(R-1)$ greater than $0.00590623-3(2.01)/4000$. Choose $\epsilon=1/250$. For $t\ge-\epsilon$, integrating the derivative gives $\log(1+t)\ge t-t^2/(2(1-\epsilon))$. Since $|R-1|\le1.01$, the average expected log gain exceeds $0.0000094$. Inequality (2) proves (1).

## Reproduction and remaining question

Run `python3 -I disjoint-boxes/posterior_pair.py` in the research folder. The [verifier](disjoint-boxes/posterior_pair.py) uses [rational intervals](disjoint-boxes/receiver_moment.py) and checks the 27 noise triples, all pairs of the 21-word example, all seven intercepts, both nonzero ratios and the rate comparison. The [output](disjoint-boxes/posterior-pair-replay.json) is deterministic. The entropy and matrix arguments in this note are in prose.

To apply (2) to all high-rate codes one would need to force a positive linear total expected log gain after accounting for any adaptive choices, or supply another source of linear entropy deficit. The narrow family in (1) provides one explicit obstruction. We have no proof that arbitrary high-rate codes exhibit it.
