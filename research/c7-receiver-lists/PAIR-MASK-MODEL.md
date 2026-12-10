# Pairwise check differences can pass every two-site mask

Let $D=\{0,1,-1\}\subset\mathbb F_7$. At scale $t\ge1$, a systematic seven-cycle code assigns an $r=33t$ symbol check word to each of the $N=7^m$ messages with $m=53t$ raw symbols. Two messages are near if their difference is in $D^m$. A zero-error encoder must assign every distinct near pair a check difference outside $D^r$. A genuine check map $F$ also satisfies the triangle identity $d_{xy}+d_{yz}=d_{xz}$ for $d_{xy}=F(y)-F(x)$.

Choose two check sites and one of their 20 nonconfusable differences modulo sign. A **mask** declares this extra difference confusable at the chosen pair of sites. All ordinary near differences remain confusable. For a table of pair labels $d_{xy}=-d_{yx}$, let the masked graph join distinct near messages whose check difference has become confusable. The earlier two-site bound forces large matchings in such graphs when sufficiently many directions are masked. [Two-site bounds](PAIRED-CHECKS.md#from-a-local-matrix-to-an-encoder-bound)

**For every positive scale there is a probability distribution on pair-label tables with all the following properties.**

* Every distinct near message pair always receives a physically separating check difference.
* In each table, for every choice of two checks and every single masked difference, the masked graph has independence number less than $N/4^t$. Thus every maximal matching covers more than a $1-4^{-t}$ fraction of the messages. The same holds for any set of additional masks that keeps these edges.
* Across this distribution the law of each pair difference is translation invariant in the raw messages and Fourier-positive. Precisely, for every output character $\chi$, the function $y-x\mapsto\mathbb E\chi(d_{xy})$ is positive definite.
* Every table violates the triangle identity on at least one triangle from a fixed, explicit family. Consequently every table is incompatible with a single encoder.
* There is a second observable distinction. In any prescribed binary input cube, fix a pairing of all but at most one check. Every genuine encoder has more than $100^t$ messages with the same list of differences within its check pairs. The model can be chosen so that even nine messages in this cube never have all their mutual labels consistent with such a list.

In particular, the uniform matching and subset edge-count inequalities obtained by retaining eleven directions per chosen pair can all hold simultaneously in a pair-label model. The result leaves the strict Shannon capacity gap open. It identifies consistency between pairs sharing messages as an additional requirement of an encoder. Related distance bounds at the zero-error endpoint attain the Lovász threshold. [Dalai and Polyanskiy, Theorem 1 and section 2.3](https://arxiv.org/pdf/1508.03020)

## Pair laws

Write $c=\cos(\pi/7)$, $\theta=7c/(1+c)$, $a=1/\theta$, and $s=\theta/7$. Take
$$
h(j)=\frac{c+\cos(6\pi j/7)}{7c}.
$$
This is a probability mass, with $h(0)=a$, $h(\pm1)=0$ and $h(j)>1/14$ at each of the four far letters. Its unnormalized Fourier transform is one at zero, $1/(2c)$ at $\pm3$, and zero elsewhere.

To draw from $H_\ell$, randomly order the $\ell$ coordinates, draw from $h$ until the first nonzero symbol, then draw each remaining symbol uniformly. Its mass at zero is $a^\ell$. In any fixed order, at a frequency whose last nonzero index is $j$, the transform is $a^{j-1}\widehat h(k_j)$, since a uniform suffix kills that frequency. Averaging over orders preserves nonnegativity. Set $P=H_r(\,\cdot\,\mid z\ne0)$ and $\lambda(d)=\theta^m H_m(d)$. The pair law at raw displacement $d$ is
$$
\pi_d=\lambda(d)\delta_0+(1-\lambda(d))P.
$$
The nonnegative positive-definite function $\lambda$ has $\lambda(0)=1$, is at most one, vanishes on distinct near pairs and has mean $s^m$. For an output frequency write $b=\widehat P(k)\ge-a^r/(1-a^r)$. The input function $b+(1-b)\lambda(d)$ has nonnegative nonconstant Fourier coefficients, and mean at least $(s^m-a^r)/(1-a^r)$. This is positive because $\theta^{86}>7^{53}$. Thus these are Fourier-positive pair laws, and the common law for distinct near inputs is $P$. They are a concrete version of a pairwise relaxation related to vector models for source-channel coding. [Cubitt et al.](https://arxiv.org/abs/1310.7120)

## Forcing all the masked matchings at once

Independently label each unordered near pair from $P$, choosing one orientation and giving the reverse the negative label. Fix a mask with signed representative $v$. It has a far coordinate. In the draw from $H_r$, put that coordinate first, draw the prescribed value, draw the companion value at the other selected site, and require all remaining sites to be near. Conditioning on a nonzero word can only increase this probability. Thus the probability $p$ that the mask creates an edge satisfies
$$
p\ \ge\ \frac1{14\cdot 7r}(3/7)^{r-2}
=\frac1{594t}(3/7)^{33t}.
$$

For a set $T$ of $u$ raw messages let $e(T)$ count its unordered near pairs. The one-letter kernel $K(0)=1$, $K(\pm1)=1/(2c)$, zero otherwise, has nonnegative Fourier eigenvalues and normalized constant coefficient $1/\theta$. It is bounded above by the near indicator. Summing its $m$th tensor power on $T\times T$ therefore gives $u+2e(T)\ge u^2/\theta^m$. If $u\ge N/4^t$, then $u>2\theta^m$, so $e(T)\ge u^2/(4\theta^m)$.

For fixed $T$ and mask the probability of obtaining no masked edge is at most $\exp(-p e(T))$. The exact bounds $\theta<83/25$ and
$$
B=\frac{(3/7)^{33}(175/83)^{53}}{16},\qquad B/2376>11/4
$$
give $p e(T)\ge N B^t/(2376t)>(11/4)N$. There are at most $2^N$ choices of $T$ and $20\binom r2\le N$ single-difference masks. Since $N\ge32$ gives $N\le e^{N/4}$, the probability that any of these tests fails is less than $e^{-N}$. This proves simultaneous small independence numbers, and a maximal matching leaves an independent set of uncovered vertices. Larger masks contain a single-mask graph. The average-degree inequality on each induced subgraph now also gives all corresponding subset edge-count bounds.

For each fixed suffix of $m-2$ raw coordinates, take the triangle with first two coordinates $(0,0),(1,0),(0,1)$. Its three messages are pairwise near. The law $P$ is symmetric with no atom at zero, so each of its atoms is at most $1/2$. Given two independent edge labels, the chance that the third completes the triangle identity is at most $1/2$. These $N/49$ triangles are disjoint. The probability that all their identities hold is at most $2^{-N/49}$.

## Agreement across nine messages

Fix one binary raw cube, taking two adjacent symbols at each of the $m$ inputs, and fix $q=\lfloor r/2\rfloor$ disjoint pairs of check coordinates. Write $L(z)=(z_j-z_i)_{(i,j)}$. For any genuine map, the $2^m$ cube inputs have at most $7^q$ signatures $L(F(x))$. Some common signature occurs more than $100^t$ times because $2^{106}>10^4\,7^{33}$. For all messages in that fiber every pair label belongs to $\ker L$. This holds for every cube and every pairing, including when the check map is nonlinear. At $t=1$ the fiber contains at least $\lceil 2^{53}/7^{16}\rceil=272$ messages. In a zero-error encoder, retaining one check from each pair and any unpaired check gives an independent code on this fiber, since each discarded symbol is a fixed translate of its retained partner.

For the independently sampled labels, the probability that a single near edge label belongs to $\ker L$ is at most $6\,7^{-q}$. To verify this, fix the coordinate order in $H_r$ and suppose that the first $k$ draws are zero and the next draw is nonzero. At most $\lfloor k/2\rfloor$ pairs can already have two zero coordinates. Every other pair must meet an equality involving a uniform suffix coordinate, or its equality is already impossible. Conditional on the prefix these tests cost a factor $1/7$ per remaining pair because the pairs are disjoint. Summing over $k$ after conditioning on a nonzero draw gives an upper bound
$$
7^{-q}\frac{1-a}{1-a^r}\sum_{k=0}^{r-1} a^k 7^{\lfloor k/2\rfloor}
\le 7^{-q}\frac{1+a}{1-7a^2}<6\,7^{-q},
$$
using $a<1/3$. Every pair of distinct cube inputs is near. For any nine messages the 36 edge labels are independent before imposing the global tests. The probability that any nine in the fixed cube have all labels in $\ker L$ is at most
$$
2^{477t}(6\,7^{-16t})^{36}<\frac1{8N^6},
$$
by $8\cdot6^{36}2^{477}<7^{258}$. The next argument preserves this exclusion together with the simultaneous masked-graph and triangle conclusions. The gap between nine and $100^t$ tests the model directly. The existence of a genuine high-rate encoder remains open.

Lean 4.33.1 checks the agreement bound for every positive scale, the 272-message bound at scale one, and preservation of separating differences after keeping one member of each check pair. The checker used one worker and a 12 GiB ceiling. Its four axiom reports and the source hash are in the receipt. [Lean module](disjoint-boxes/PairAgreement.lean) · [Guarded verification](pair-agreement-verification.json)

A single encoder can also satisfy the overlap requirement on many chosen domains. For every scale it can work on the union of any $7^t$ binary input cubes, and the same holds when each cube is enlarged to a product of six-letter sets. A larger-domain construction allows $31t$ full coordinates per chosen box at sufficiently large scales. [Simultaneous encoders on overlapping boxes](INPUT-BOX-FAMILIES.md)

## Preserving the exact marginals

Call a table good if it passes all masks, violates at least one of the specified triangle identities, and has no nine-message agreement in the chosen cube and pairing. Conditioning alone could change its prescribed pair laws. The following convexity argument preserves them exactly.

Suppose $M$ independent finite choices have smallest positive atom at least $\rho$. If the probability of a bad outcome is less than $\rho^2/(2M)$, the vector of all one-choice marginals lies in the convex hull of the outcome vectors of the good choices. To see this, test any linear functional. Its value on an outcome is a sum of $M$ functions of the individual choices. Let $R_i$ be their ranges and $R=\sum R_i$. For $R>0$ the variance of the sum is at least $\rho^2\sum R_i^2\ge\rho^2 R^2/M$, using the probabilities at the two endpoints of each nonconstant range. The centered sum $Z$ satisfies $|Z|\le R$ and $\mathbb E Z_+=\mathbb E|Z|/2$. Consequently $\Pr(Z\ge0)\ge\operatorname{Var}(Z)/(2R^2)\ge\rho^2/(2M)$. A good outcome attains at least the mean of every functional, which gives the claimed membership by finite-dimensional separation. Constant functionals give equality on every outcome.

Here $M\le N^2/2$ and every output difference in the support has probability at least $\rho=1/(14r7^{r-1})$. Choose a far coordinate first and specify the entire uniform suffix to see this bound. Since $r,7^r\le N$, we have $\rho^2/(2M)\ge1/(4N^6)$. Mask and triangle failures together have probability at most $e^{-N}+2^{-N/49}<2e^{-N/98}<1/(8N^6)$ for $N\ge7^{53}$, using $e^x>x^8/8!$. Adding the nine-message event still gives total bad probability below $1/(4N^6)$. The convex hull thus supplies a distribution supported entirely on good near-pair tables with the original law $P$ at each edge. Add the nonnear pairs independently with their prescribed $\pi_d$ and set each diagonal label to zero. This completes the construction.

The replay checks the cubic-field one-letter identities, computes all 49 Fourier coefficients of the two-letter prefix law directly, and verifies the rational inequalities used for every scale. The table existence and marginal preservation use the probability and convexity proofs above. [Exact verifier](disjoint-boxes/pair_mask_model.py) · [Recorded output](disjoint-boxes/pair-mask-model-replay.json)

Run `python3 -I disjoint-boxes/pair_mask_model.py | cmp - disjoint-boxes/pair-mask-model-replay.json` from the public research directory.
