# Which single linear checks improve the Lovász bound on the seven-cycle?

Let $G_n=C_7^{\boxtimes n}$, $\theta=7c/(1+c)$ with $c=\cos(\pi/7)$, and $\kappa=7/\theta$. Two words are confusable when their difference lies in $D^n$ with $D=\{0,\pm1\}$ modulo seven. For any nonzero $s\in\mathbf F_7^n$, let $H_s$ be the subgraph induced by $s\cdot x=0$. Other right sides are translates. A code inside a section need not be linear.

**Classification.** Ignore zero coefficients, replace signs freely and count the occurrences of magnitudes $1,2,3$. Then
\[
 \vartheta(H_s)=\theta^n
\]
**exactly when** all three magnitudes occur and either two of them occur at least twice or one occurs at least four times. In all other cases the inequality is strict. Multiplication of the equation by a nonzero scalar cyclically permutes the three magnitudes. The [capacity problem](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) stays open. Equality here concerns the semidefinite upper bound.

For example, on five positions the section $x_1+x_2+x_3+2x_4+3x_5=0$ has theta just below 395. Its independent sets have at most 394 words by this calculation. The section $x_1+x_2+2x_3+2x_4+3x_5=0$ retains the full bound. The first number bounds a relaxation and is not an improvement on the known unrestricted independence bound at length five.

## Proof

A symmetric function $A$ on the additive group of the section with $A(0)=1$, supported on $D^n\cap H_s$ and with nonnegative Fourier transform gives
\[
 \vartheta(H_s)\le |H_s|/\sum_d A(d).
\]
Indeed $A(x-y)$ is a fitting Gram matrix, and its constant eigenvector gives the stated handle. Conversely, put nonnegative masses $\mu_t$ on the characters of the section, with mass one at zero. Suppose $F(d)=\sum_t\mu_t\chi_t(d)$ vanishes on all nonzero confusable differences. Then $F(x-y)/(|H_s|\sum_t\mu_t)$ is positive semidefinite with trace one, vanishes on edges and has objective $|H_s|/\sum_t\mu_t$ in the primal theta program. These are the usual [Fourier tests on Cayley graphs](https://arxiv.org/abs/1307.5703). Here $H_s$ denotes both the subspace and its induced graph when the meaning is clear.

Use $K(0)=1$, $K(\pm1)=1/(2c)$ and zero elsewhere. Its Fourier eigenvalues are $\kappa w(j)$ where $w(j)=(c+\cos(2\pi j/7))/(1+c)$. They are nonnegative, and $w$ vanishes precisely at $\pm3$. Restricting the tensor kernel to the section gives
\[
  \vartheta(H_s)\le\frac{\theta^n}{\sum_{u=0}^6\prod_i w(us_i)}. \tag{1}
\]
To see this, expand the indicator of the section as the average of its seven characters and sum the restricted kernel. If a magnitude is missing, rescale it to three. Both the new row and its negative then have strictly positive weight in addition to the constant term. This proves strictness in that case.

For rows with all magnitudes present, the [exact certificates](disjoint-boxes/parity-sections-replay.json) give the following values. The first column lists coefficients, up to permutation, signs and a common nonzero multiplier.

| Row | Enclosure of theta on the section | Ratio to unrestricted theta |
|---|---:|---:|
| 123 | 23.22367045–23.22367046 | 0.63596380–0.63596381 |
| 1123 | 106.23114171–106.23114172 | 0.87684043–0.87684044 |
| 11123 | 394.99947928–394.99947929 | 0.98272594–0.98272595 |
| 11223 | 401.94265837–401.94265865 | exactly 1 |
| 111123 | 1333.51197564–1333.51197887 | exactly 1 |

For the first three rows the two tests have equal mass. For the last two the second test has mass exactly $\kappa^n/7$, matching (1). The [verifier](disjoint-boxes/parity_sections.py) reconstructs the weights by solving linear systems in the real cubic field. Its inputs are the representatives of frequency orbits. Each given mass is spread uniformly by global negation and permutations of coordinates with equal coefficients. The spatial mass at zero and frequency mass at zero are both one. The replay checks every nonzero near difference in the section. For the three improved upper bounds it also checks all Fourier eigenvalues, using the unique representative with first frequency zero modulo the span of $s$. The cubic basis is $1,t,t^2$ for $t=2\cos(2\pi/7)$ with $t^3+t^2-2t-1=0$. The root lies between 1.246979603717 and 1.246979603718. Signs are certified by rational arithmetic.

**Extension to every length.** Suppose the section for $s$ attains full theta. Choose a vector $v$ with $s\cdot v=b$. The map
\[
 (x,z)\longmapsto (x-vz,z)
\]
takes $H_s\times\mathbf F_7$ bijectively onto the section for $(s,b)$. If $z,z'$ are far, the images remain separated. If $z=z'$, the first coordinates have the same difference as before. For the lower theta witness, tensor the old primal matrix with a trace-one optimal primal matrix of $C_7$ and transport by the bijection. At adjacent $z,z'$ the second matrix entry is zero, regardless of the shift. At equal $z,z'$ every new edge was already an old edge. This proves feasibility with objective multiplied by $\theta$. The unrestricted upper bound gives equality. Appending zero coefficients to a strict section simply multiplies its theta by $\theta$ by the strong product formula. Thus the two equality patterns cover all larger rows containing one of them, and the other three exhaust the remaining full-magnitude rows.

## Consequences for arbitrary codes

Call a nonzero row strict if its section improves the bound. Every nonempty restriction of a strict row to fewer nonzero coordinates remains strict. For a strict row with at most $d$ nonzero coefficients the uniform improvement factor is at least the following $g_d$.

| Maximum width $d$ | $g_d$ | Necessary inequality at $M\ge 7^{53n/86}$ for $m$ disjoint fixed rows |
|---|---:|---:|
| 3 | 1.204 | $4800m<n$ |
| 4 | 1.0729 | $1840m<n$ |
| 5 | 1.01757 | $456m<n$ |

Here $n>0$. The [second replay](disjoint-boxes/posterior_mask.py) checks the missing-magnitude cases using (1), the full-magnitude cases against the exact table, and $\log g_d>h_d(\log\theta-(53/86)\log7)$ for the three displayed multipliers $h_d$. A fixed vector of $m$ disjoint check values cuts the graph down to a product of its sections and untouched positions. Thus a code using at most $L$ different vectors of check values satisfies $M\le L\theta^n/g_d^m$. More generally every fiber has size at most $\theta^n/g_d^m$. For uniform input the entropy of the vector of check values is at least $m\log g_d-(n\log\theta-\log M)$ by the bound on its largest atom.

Choose a maximal disjoint family of fixed strict rows of width at most four. Deleting its union removes fewer than $n/460$ positions at the stated rate. On the untouched coordinates no affine equation of weight at most four holds identically. For a linear or affine code this means **every four or fewer remaining coordinates are exactly uniform together**. For arbitrary nonlinear codes the conclusion is only absence of those fixed equations. Along any sequence approaching $\theta$ the analogous deletion uses $o(n)$ positions for every fixed width $d$ since only finitely many strict rows of bounded width exist.

## Overlap and rank

For any subspace $T$ of linear checks, including overlapping ones, set $B(T)=\sum_{s\in T}\prod_i w(s_i)$. The Fourier proof keeps the characters of $T$ whose phases are fixed in one fiber. Thus $M B(T)\le L\theta^n$ whenever a label with $L$ values determines the checks. For disjoint rows $B$ factors as the product of their seven-term denominators in (1). For the two rows $(0,1,1)$ and $(3,4,3)$ the ratio of the joint $B$ to the product is between 0.96734253 and 0.96734254. Simply multiplying would overstate this Fourier gain.

One can still get a positive exponential saving per independent strict row of bounded width, with **no restriction on how many rows touch a coordinate**. Let $m$ such rows of width at most $d$ be linearly independent and fixed on the code. Let $g>1$ be a common improvement factor for all strict rows up to width $d$, $\lambda=\log g$, $h=\lambda+\log\kappa$, and $\Delta=n\log\theta-\log M$. Then
\[
 \Delta\ \ge\ m\lambda\exp(-1-dh/\lambda). \tag{2}
\]
Select rows independently with probability $p$. Write $J$ for their number and $B$ for the number of columns touched by at least two selected rows. Fix the $B$ letters. At most $B$ selected rows disappear, by linear independence. The remaining nonempty restrictions are disjoint and strict. Summing the estimates over at most $7^B$ assignments gives $\Delta\ge\lambda J-hB$, even when $J<B$.

Average and integrate against $dp/p^2$ from $\eta$ to 1. A column of degree $r\ge1$ contributes at most $r-1$ to the integrated expectation of $B$. Indeed integrating $[1-(1-p)^r-rp(1-p)^{r-1}]/p^2$ from zero to one gives $r-1$ by parts. Degree zero contributes nothing. As the total degree is at most $dm$,
\[
 (1/\eta-1)\Delta\ge m(\lambda\log(1/\eta)-dh).
\]
Take $\eta=\exp(-1-dh/\lambda)$ to obtain (2). In particular the span of the fixed bounded-width strict checks has sublinear rank in any sequence approaching $\theta$. Applying the same estimate to each fiber allows an additional factor $L$ in the cardinality bound.

## Verification and scope

[Lean source](disjoint-boxes/ParitySections.lean) · [Axiom audit](parity-sections-verification.json) · [Exact replay](disjoint-boxes/parity-sections-replay.json) · [Joint checks and rate comparisons](disjoint-boxes/posterior-mask-replay.json)

Use `python3 -I disjoint-boxes/parity_sections.py` and `python3 -I disjoint-boxes/posterior_mask.py` from the research folder. For Lean 4.33.1, compile [ErasureOrthogonal](disjoint-boxes/ErasureOrthogonal.lean) with the upstream project imports, then `ParitySections.lean`. Lean checks the character and fiber bound, the disjoint factorization and a conditional reduction to the capacity definition. The five optimizations, the dimension extension and the rank argument are separate mathematical proofs with the indicated finite arithmetic checked in Python. The conditional Lean hypothesis `CheapCover` is open. Allowing the identity row map reproduces the original cardinality problem. No general supply of low-cost checks has been proved. The [mask construction](POSTERIOR-MASK.md) explains why searching only for short fixed checks cannot suffice.
