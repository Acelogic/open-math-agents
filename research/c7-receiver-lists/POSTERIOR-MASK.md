# A limitation of local posterior tests on seven-cycle codes

Consider an independent code in the strong powers of the seven-cycle. Draw a uniformly random codeword and add independent noise at each position with probabilities
\[
 W(0)=a=\theta/7,\quad W(\pm1)=(1-a)/2,\qquad
 \theta=7\cos(\pi/7)/(1+\cos(\pi/7)).
\]
Other noise values have probability zero. We prove that even looking at the **entire noisy transmission** need not reveal local deviations from the posterior of independent uniform symbols. The conclusion concerns the original payload positions. Auxiliary positions are explicitly excluded from posterior queries.

**Asymptotic theorem.** If codes approach rate $\log\theta$, then for any prescribed $d=o(n)$ there are codes of length $n+o(n)$ approaching the same rate such that all of the following hold.

* The uniform input has exactly uniform projections on any $d$ or fewer positions, including the auxiliary positions.
* Given all noisy outputs, the true posterior on the $n$ payload positions is indistinguishable from independent reverse noise for any adaptive procedure reading at most $d$ letters. The error in total variation tends to zero. Queries may be split across multiple independent posterior draws.
* The posterior still has linear dependence globally. Its joint entropy on those $n$ letters is smaller than that of the independent reference by at least $n\log(7/\theta)-o(n)$ on average.

The distributions being compared use **the same actual noisy output** $Y$. The reference experiment returns $Y_i-U_i$ on a request for letter $i$, using fresh $W$ noise for each new position and draw, with consistent answers on repeats. The comparison allows arbitrary inspection of $Y$ before choosing the positions. It does not allow querying the auxiliary inputs or reading a global function of a posterior word as a single query.

Below we also give a fixed-rate reduction for the [open step](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1). The result limits one strategy for proving the gap. It neither constructs codes approaching $\theta$ unconditionally nor proves they are impossible.

## A finite masking inequality

Let $X$ be uniform on a nonempty length-$n$ code of size $M$. Put $\Delta=n\log\theta-\log M$, $\kappa=7/\theta$. Take an independent uniform key $U\in\mathbf F_7^r$. Transmit
\[
 (U,2U,\ X+g(U))
\]
where $g$ is a table of shifts in $\mathbf F_7^n$. The tag $(U,2U)$ separates distinct keys. A common shift preserves the code within each key. Write $Z$ for the noisy tag and $Y$ for the noisy payload. Let $X'=X+g(U)$.

For every $0\le d\le n$ a single table $g$ satisfies
\[
 \sum_{|B|\le d}\mathbb E_Z\,
 \chi^2\!\left(\mathcal L(X'_B,Y_{B^c}\mid Z)\,\middle\|\,\mathrm{Unif}(\mathbf F_7^n)\right)
 \le e^\Delta \rho^r\sum_{j=0}^d {n\choose j}\kappa^j =:E_d, \tag{1}
\]
where $0.822036355<\rho<0.822036356$. The complement $B^c$ is inside the payload. We use $\chi^2(P\|Q)=\sum_x(P(x)-Q(x))^2/Q(x)$ with positive reference masses.

**Proof.** View $W$ as the symmetric circulant channel matrix. Its eigenvalues $(c+\cos(2\pi j/7))/(1+c)$ for $c=\cos(\pi/7)$ lie in $[0,1]$. Let $P_B$ be the unshifted law with raw symbols on $B$ and noisy symbols elsewhere. Its sum of squared masses is the quadratic form on the uniform input with factors $I$ on $B$ and $W^2$ elsewhere. Replacing $W^2$ by $W$ increases this form in positive semidefinite order. The resulting product restricts on the code to $a^{n-|B|}I$, since distinct codewords have some nonconfusable pair of symbols. Hence
\[
 7^n\sum_x P_B(x)^2\le 7^n a^{n-|B|}/M=e^\Delta \kappa^{|B|}.
\]

For fixed $Z=z$ let $q_z(u)$ be the posterior key probabilities. Choose the table entries $g(u)$ independently and uniformly. The conditional law on the left of (1) is $\sum_u q_z(u)P_B(\,\cdot-g(u))$. After subtracting the uniform law, the cross terms of distinct keys average to zero. The expected squared discrepancy is exactly the unshifted discrepancy times $\sum_u q_z(u)^2$. The key posterior factors, and the mean of this last quantity is $\rho^r$ with
\[
 \rho=\frac17\sum_{i,j\in\mathbf F_7}
 \frac{\sum_x W(i-x)^2 W(j-2x)^2}{\sum_x W(i-x) W(j-2x)}.
\]
All denominators are positive. Summing first over all tests and then averaging the tables proves existence of one common choice. The [Lean proof](disjoint-boxes/PosteriorMask.lean) verifies the centered square identity and the simultaneous choice for arbitrary finite weights and tests.

## From the square bound to adaptive readings

For any $B$, pass the raw $B$ symbols through the noise channel while retaining their originals. Under the uniform reference law the posterior on $B$ given the full output is the product of reverse noise at those positions. Under the actual law it is the true code posterior. Conditional relative entropy is at most the original relative entropy by the chain rule, and $D(P\|Q)\le\chi^2(P\|Q)$. Thus, by Pinsker's inequality,
\[
 \sum_{|B|\le d}\mathbb E_{Y,Z}
 \operatorname{TV}\!\left(\mathcal L(X'_B\mid Y,Z),\ 
             \bigotimes_{i\in B} W(Y_i-\cdot)\right)^2\le E_d/2.
 \tag{2}
\]
Here total variation is half the $\ell^1$ distance. The [standard entropy inequalities](https://web.stanford.edu/class/stats311/OldSyllabi/full_notes.pdf) apply to these finite distributions. In particular the expected maximum of these distances is at most $\sqrt{E_d/2}$. The same proof without passing $B$ through the channel compares $\mathcal L(X'_B\mid Y_{B^c},Z)$ to the uniform prior.

Condition on the full noisy output and fix the private randomness of any adaptive observer. Every leaf of its query tree specifies a fixed event on at most $d$ positions across the posterior draws. The difference in its probabilities is bounded by $d$ times the maximum in (2), by telescoping over the independent draws. There are at most $7^d$ leaves. For $d\ge1$ the total variation of the whole observed transcript, including the noisy transmission, is at most $d\,7^d\sqrt{E_d/2}$. For one nonadaptive group of positions chosen from the output alone there is no leaf factor.

## Adding exact uniformity to all raw positions

Use a second, independent key $V\in\mathbf F_7^s$, and send
\[
 (V,HV,\ (U,2U,X+g(U))+PV).
\]
Here $H$ has $b$ rows and $P$ has $2r+n$ rows. Take their entries independent uniform modulo seven. Write $N=s+b+2r+n$. There is a choice preserving independence and making all $d$-position projections exactly uniform whenever
\[
 3^s(3/7)^b+7^{-s}\sum_{j=1}^d{N\choose j}6^j<1. \tag{3}
\]
Indeed a nonzero near difference of keys has uniform image under $H$, giving the first union bound. A sparse nonzero linear relation on the rows of $(I,H,P)$ has probability $7^{-s}$ if it touches a random row and zero otherwise. Avoiding all such relations makes each projection of at most $d$ rows surjective, even for fixed $X,U$.

The posterior estimate survives this extra mask. First reveal the **second** key $V$ to the observer as well. Subtracting $PV$ from the last noisy block recovers the preceding experiment. Translating the reference reverse noise back gives exactly the reference using the final noisy payload, independently of the revealed key. Removing the information about $V$ preserves the bound by convexity. For multiple draws, use (2) after this removal, then apply the query argument to independent draws from the marginal posterior.

To prove the asymptotic statement, the logarithm of the sum in (1) is at most $d\log(e\kappa n/d)=o(n)$ for $1\le d=o(n)$, by the binomial theorem with parameter $d/(\kappa n)$. We may increase $d$ to at least one. Since $\Delta=o(n)$ we can choose $r=o(n)$ so that $\log E_d\le-10d-2\sqrt n$. Choose $s=o(n)$ large enough to dominate $d\log(12en/d)$ and tend to infinity, and $b=2s$. Then $N\le2n$ eventually and (3) holds. The rate tends to $\log\theta$.

For the global entropy assertion, call the final word $A$ and its output $O$. The same collision bound at $B=\varnothing$ gives $H(O)\ge\log|C_{\rm final}|+N\log\kappa$. Hence
\[
 H(A\mid O)\le N(H(W)-\log\kappa).
\]
The payload alone has no larger conditional entropy. The independent reference on that payload has entropy $nH(W)$, proving the linear difference since $N=n+o(n)$. Thus the local comparisons leave a global discrepancy of linear size.

## Fixed dimensions at the systematic target

Put $p=52\,993\,500$ and $q=85\,986\,800$. If $\Theta(C_7)>7^{p/q}$ then the following construction works for arbitrarily large integer scales $t$. We have
\[
 3.31766324 < 7^{p/q}<3.31766325<\theta.
\]
Start with a systematic code on $pt$ free symbols in $qt$ positions. To obtain one from the rate hypothesis, take a length-$l$ code of size $M$ with $M^q>7^{pl}$. Its $qh$-fold product contains at least $7^{pf+1}$ words for some $h$, $f=lh$. Label that many words $b(g)$ by states of length $u=pf+1$. For $k=pf$ send $b(g_0)$ and then $b(g_j)+\operatorname{pad}(g_{j-1})$ for $1\le j\le k$, with zero padding after the first $u$ coordinates. At the first differing state the shift is common. Fix $g_k$ and solve backwards for all prior states from the designated first $u$ letters in blocks $1,\ldots,k$. This gives $pt$ free symbols in $qt$ positions with $t=fu$. Products give arbitrary multiples.

Use the following dimensions, each multiplied by $t$.

| Quantity | Value per scale |
|---|---:|
| Original payload positions $n/t$ | 85,986,800 |
| Primary key $r/t$ | 6,000 |
| Secondary key $s/t$ | 500 |
| Secondary checks $b/t$ | 700 |
| Total positions $N/t$ | 86,000,000 |
| Total free symbols | 53,000,000 |
| Allowed readings $d/t$ | 50 |

The systematic coordinates of the payload together with the primary and secondary key positions are free. Recover $V$ first, subtract its translate to get $U$, and undo the primary translate. The resulting code has $53K$ free symbols and $33K$ checks for $K=10^6t$.

The [exact replay](disjoint-boxes/posterior-mask-replay.json) gives $\Delta<103t$ and $\log E_d<-258t$. The two terms in (3) are less than $e^{-43t}$ and $e^{-115t}$. For the query tree use $50t\,7^{50t}e^{-129t}<e^{-27t}$, since $\log(50t)\le t\log50$ for $t\ge1$. Thus even adaptive posterior readings on the payload have exponentially small transcript discrepancy. The tag positions remain outside this guarantee. Ruling out this entire class of systematic codes at all sufficiently large scales would prove the strict gap. Such an exclusion is open.

## Reproduction

Run `python3 -I disjoint-boxes/posterior_mask.py` from the research folder. The [source](disjoint-boxes/posterior_mask.py) checks the one-key collision, both rate thresholds, the masking estimates and the [linear check budgets](PARITY-SECTIONS.md). It uses rational intervals and an atanh series with a geometric tail bound. On the known [367-word code](phase-patterns/seed367.json), the first masking step already gives $\log E_{10t}<-380t$ for $20\,000t$ copies of that code and $12\,000t$ key letters. This last construction has a lower rate and needs no capacity hypothesis.

As a small end-to-end check the replay enumerates 49 four-position codes, each with 49 words, verifies separation, and computes all four payload subset discrepancies under rational noise weights $(9,5,5)/19$. It uses linear shifts of a single key letter, whose differences are uniform for distinct keys. The predicted and measured averages agree exactly at $2502087128/329321167$. This short check validates the counting identities. The bounds above use the actual Lovász noise.

[Lean 4.33.1 verification and axiom audit](posterior-mask-verification.json) covers the four averaging declarations, which import only Mathlib. The channel comparison, entropy argument, tag construction and asymptotic implications in this note are mathematical proofs in prose. The [optimal diagonal analysis](THETA-DIAGONALS.md) classifies the marginal Fourier biases visible to a block theta test. The [earlier two-coordinate test](POSTERIOR-PAIR.md) still detects the particular conditional input patterns it describes. This construction explains why one cannot simply assume those deviations are unavoidable on a positive fraction of disjoint pairs if the capacity reaches $\theta$.
