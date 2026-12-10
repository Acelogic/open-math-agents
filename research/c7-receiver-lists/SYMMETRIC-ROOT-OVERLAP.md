# Can coarse observations distinguish enough roots of seven-cycle lists?

For the symmetric four-word histogram, high capacity would require many different root words to have nearly full lists of three-word extensions. One can bound the intersection of any two lists using how well their roots can be distinguished from the coarse outputs of the three words. **This estimate cannot supply the strict capacity gap.** A genuine balanced common code gives the resulting sum over root pairs an exponential base above $8.176811$, while the necessary high-rate base is below $7.857509$. The same obstruction holds with **any fixed positive number of extension words**. The calculation concerns the upper estimate on the lists' intersections. The weighted count of their actual members still has the exact ceiling $998.223778\ldots$ established earlier. [Weighted count and symmetric histogram](SHARED-FOURTH-WORDS.md) · [Upstream problem](https://lefttosolve.com/p/itp-shannon-capacity-c7)

## The necessary pair sum

Keep the same sixteen phases, code $C$, cutoff $B$ and native chart. For $k\ge1$ let $P_k$ be the raw joint law of $k$ independent reverse-chart draws given one uniform ordinary cycle edge $E$. Each individual raw letter is uniform on seven values, and each two-role marginal is the prescribed law $\Pi$. Put $R_k=(B/7)^k\exp\bar H(P_k)$, where bars average over phases and logarithms are natural. In a code, $\mathcal L_k(x)$ denotes the list of ordered $k$-tuples completing root $x$ to exact type $P_{k+1}$ in each phase.

One can sample all $k$ fine outputs at a site jointly, drawing them independently given $E$ with the native edge-to-output law. With a known raw root $x$ first replace the edge prior by the posterior given $x$. For an individual raw candidate letter $v$, the conditional probability that the fine output belongs to its box equals its reverse raw probability multiplied by a fixed factor $\kappa(v)$. In a weak phase the factor is the group size. In a strong phase it is $3/2$ for the two specified letters, $3$ for the wildcard and the three unmarked letters, and $1$ for the singleton. This identity holds separately for each edge. The factors multiply across roles before summing over the common edge. Their product over all coordinates of one balanced word is $(7/B)^n$. Thus a tuple of type $P_k$ has box mass $R_k^{-n}$, and each element of $\mathcal L_k(x)$ has conditional box mass $D_k^{-n}$, where $D_k=R_{k+1}/B$. Distinct tuples in the code have disjoint product boxes. In particular there are at most $R_k^n$ candidate $k$-tuples. If $c=\Theta(C_7)\ge B$, the independently permuted copy construction with fixed headers gives $R_{k+1}^n e^{-o(n)}$ incidences between roots and tuples along some sequence. [Type construction and separating headers](SHARED-FOURTH-WORDS.md)

For one raw root letter $x$, let $t_x^{(k)}$ denote the conditional distribution of the vector of $k$ coarse outputs. Its affinity with another root letter is
$$
 K_k(x,z)=\sum_d \sqrt{t_x^{(k)}(d)t_z^{(k)}(d)}.
$$
Use the chart appropriate to each phase. Then for every two root words
$$
 |\mathcal L_k(x)\cap\mathcal L_k(z)|\le
              D_k^n\prod_{i=1}^n K_{k,i}(x_i,z_i).
$$
In the experiment conditioned on $x$, replace only the distribution of the coarse vector by that for $z$. Retain the conditional fine distribution inside each coarse vector. A common tuple has a single coarse-vector string on its box. Its coarse log likelihood is the same for either root because its joint empirical law with either root is the same $P_{k+1}$. Both experiments therefore agree pointwise on every common box. The sum of their geometric-mean densities on these boxes is the number of common tuples times $D_k^{-n}$. Their affinity on the entire output space is the product of the displayed site affinities.

Write $W_k(C)=\sum_{x,z\in C}\prod_i K_{k,i}(x_i,z_i)$. Summing the intersection sizes over $x,z$ gives the sum of squared root degrees on the $k$-tuple side. Cauchy's inequality and the bound $R_k^n$ on that side imply that $c\ge B$ requires $W_k(C)$ to have growth base at least
$$
 T_k=B R_{k+1}/R_k=B^2\exp[-\bar I(X;X_1,\ldots,X_k)] .
$$
The information uses $k+1$ raw letters drawn under $P_{k+1}$. The requirement gets smaller as $k$ grows because observing more letters can only increase this mutual information.

## Constructing root pairs above the requirement

For each phase take any rational pair law $J$ on the seven raw letters with uniform margins and support where $K>0$. Here $K$ is either the site affinity itself or a pointwise lower bound. Two independently permuted copies of a balanced common code of rate $s_0=367^{1/5}$ give at least the following exponential base for the sum of pair weights on a sequence:
$$
 s_0^2 \exp\!\left[\overline{\sum_{x,z} J(x,z)\log\frac{K(x,z)}{49J(x,z)}}\right].
$$
Indeed, the joint type class has size $\exp[n\bar H(J)-o(n)]$, each pair occurs with probability $(s_0/7)^{2n}e^{o(n)}$, and every pair has the same product weight. The rational laws used in the replay contain every cycle edge in each phase and the four-clique on even letters in the weak phase. Appending fixed role headers of the same type puts both copies in a **single** common code and retains the exponential base for the sum over distinct roots. [Verified seed, common-code construction and phase charts](WHOLE-WORD-RECTANGLES.md)

| Extension words $k$ | Achieved pair-weight base exceeds | Required base is below |
|---|---:|---:|
| 1 | 10.008999 | 9.602226 |
| 2 | 8.824004 | 8.395123 |
| 3 | 8.176811 | 7.857509 |
| 4 | 7.833502 | 7.587469 |
| 5 | 7.654030 | 7.438739 |
| Every $k\ge5$, uniformly | 7.451039 | 7.438739 |

For the last line, group the seven hidden edges by their conditional one-draw coarse-output law. Let $\lambda$ be this profile, and let $u_x(\lambda)$ be its posterior probability given the raw root. A profile generates the $k$ coarse observations through a channel independent of the root. Thus $K_k(x,z)\ge\sum_\lambda\sqrt{u_x(\lambda)u_z(\lambda)}$ for every $k$, by Cauchy's inequality applied at each channel output. The same rational pair law per phase witnesses the last constructive bound for all $k\ge5$. The high-rate requirement there is at most $T_5$. This proves the all-arity claim by finitely many comparisons. [Classical affinity and distinguishing distributions](https://www.cs.cmu.edu/~odonnell/papers/quantum-data-analysis.pdf)

The root-pair sum gives full credit for a coarse-output match even when the two lists contain few common codeword tuples. The construction proves that a strict bound on this sum cannot settle the problem. A smaller bound on **actual** simultaneous list memberships, which also depend on specified bits and ordinary-cycle separation, would still suffice.

Run `python3 -I disjoint-boxes/symmetric_root_overlap.py` from the research package. The replay constructs the channels, sums exact type probabilities over histograms of the outputs, rounds square roots down using integer square root, and constructs uniform-margin rational witnesses by fixed-point scaling followed by exact diagonal correction. Each logarithmic inequality is enclosed with rational endpoints. Four finite Lean lemmas verify the affinity under a channel, the disjoint common-box count, tensor factorization and the necessary total-overlap inequality. [Replay](disjoint-boxes/symmetric_root_overlap.py) · [Certified results](disjoint-boxes/symmetric-root-overlap-replay.json) · [Lean source](disjoint-boxes/SymmetricRootOverlap.lean) · [Guard receipt](symmetric-root-overlap-verification.json)
