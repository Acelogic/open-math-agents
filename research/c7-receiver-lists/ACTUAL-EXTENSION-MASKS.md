# Masks of actual extensions at two seven-cycle schedules

If $c=\Theta(C_7)\ge B=3.3176298032\ldots$, one common code must contain at least **$1.9749481\ldots$ on the exponential scale different binary masks**, each occurring among the actual neighbors of **$2.8806603\ldots$ on the exponential scale distinct shared full-degree words**. Every counted root–neighbor pair has $5.9931621\ldots$ on the exponential scale actual ordered completions. A mask records one group-membership bit of a neighboring word at each site. The two fixed schedules and the code are the same throughout. Merely supporting the masks at their required conditional histogram has exact capacity $1.9749666\ldots$. The strict gap would follow from an exponential loss below the necessary count of masks *with the required connections*. [Two-schedule theorem and notation](SCHEDULE-LIST-PACKING.md) · [Seven-cycle target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1)

## Choosing roots whose actual extension lists stay large

Use exact symmetric four-word histograms, with $D=17.346026\ldots$ the root degree cap and $Q=5.9931621\ldots$ the ordered completion cap for a pair. The high-capacity assumption gives total count $(BD)^n e^{-o(n)}$. One may successively delete all tuples incident to a currently low-degree vertex or a currently low-degree pair. There are at most $B^n$ vertices and $R_2^n$ eligible ordered pairs, where $R_2Q=BD$. Use thresholds $D^n e^{-\epsilon_n n}$ and $Q^n e^{-\epsilon_n n}$ with $\epsilon_n\downarrow0$ slowly compared to the initial exponent error. Charge each deletion to the first removed vertex or pair and remove its permutations as well. The total charged is at most a constant times $(BD)^n e^{-\epsilon_n n}$. The remaining symmetric set has the original total growth rate. Every occurring vertex and pair now has the stated minimum degree **within this same collection**. [Histogram, caps and incidence identity](SHARED-FOURTH-WORDS.md)

The schedule sampling and joint-type argument applies to this collection because it uses only those counts and upper bounds. It yields fixed schedules $U=(U_1,U_2)$ and a shared set $\mathcal Y$ of growth at least $\Gamma=2.9144403\ldots$, with a common empirical type approaching $J_2$. Every $y$ serves both schedules and has a list of $D^n e^{-o(n)}$ true ordered extension triples in the retained collection. Choose $Y$ uniformly from $\mathcal Y$ and then choose an ordered triple uniformly from its list. Denote its first member by $Z$. Its partner $Y$ and the neighbor $Z$ both have full total degree and their pair has the full completion exponent. Below the phase is part of $U$, bars denote averages over the sixteen phases, and entropy is in nats. All rates use sequences of admissible lengths and tolerate $o(n)$ in log counts.

## A product channel for an observed bit

Let $C_i(Y)$ be the coarse native chart output of the root letter. Define $A_i(Z)$ to indicate membership in the even-letter group $\{0,2,4,6\}$ in the weak phase and in the marked cell $\{0,2,4\}$ in a strong phase. This is a deterministic bit of the **actual neighbor word**, also readable from any fine output of its box.

The reference decoder, conditioned on the whole root $y$, samples the three fine outputs jointly at each site and independently across sites. Each prescribed true triple has product box mass $D^{-n}$. Distinct triples have disjoint boxes. Selecting a true triple uniformly and then sampling its fine outputs by conditioning on its box is exactly conditioning this reference decoder on the union of the selected boxes. That event has probability $e^{-o(n)}$, uniformly for all selected roots. Its relative entropy cost is $o(n)$. Projection to the first member's mask preserves this upper bound on divergence. In particular a real mask's conditional probability is at most $e^{o(n)}$ times its reference probability. [Conditional box identity](SYMMETRIC-ROOT-OVERLAP.md)

In the reference law a mask bit only depends on the coarse root group. The success probabilities for the four weak groups are $5/8,1/2,1/2,1/2$. For the strong marked cell, unmarked triple and singleton they are $1/2,5/12,1/4$. Write $W$ for this binary-output channel in each phase. The replay obtains the probabilities both from the raw pair marginal and directly from the hidden-edge fine-output law.

Write $q_{C,u}$ for the root coarse marginal in a pair-schedule cell. At the prescribed type, the native rate has base $\Omega=2.9148461\ldots$. The coarse entropy contribution is $\bar H(C\mid U)$ and the remaining term $b=\log\Omega-\bar H(C\mid U)$ is the rate of the specified bits. For each fixed coarse string, at most $e^{nb+o(n)}$ roots have that string. Draw the fine bits in the marked cells with probabilities proportional to the two specified counts of each schedule cell. Every such root box then has the same mass $e^{-nb+o(n)}$. Under the reference product $\prod_i q_{C,u_i}$, every admitted coarse string has probability $e^{-n\bar H(C\mid U)+o(n)}$. Taking empirical marginals before passing to the limit handles zero entries. Hence
$$
 D_{\mathrm{KL}}\!\left(P_{C^n}\,\middle\|\,\prod_iq_{C,u_i}\right)
 \le ng+o(n),\qquad g=\log(\Omega/\Gamma).
$$

The strong binary channel contracts relative entropy by a factor at most $\eta=67/1000$ and the weak one by at most $1/60$. To see this, express the row parameter as $l+(h-l)s$ between the smallest and largest row, first drawing a Bernoulli input of mean $s$. For the resulting binary-input channel, the ratio of the Bernoulli negative-entropy second derivatives after and before the affine map is
$$
 \frac{(h-l)^2s(1-s)}
 {(l+(h-l)s)(1-l-(h-l)s)} .
$$
In the strong phase this is at most $67/1000$, since $933s^2-866s+201=((933s-433)^2+44)/933>0$. In the weak phase the factor $1/60$ follows from $59s^2-60s+16=((59s-30)^2+44)/59>0$. Integrating the curvature inequality gives the corresponding contraction of Bernoulli relative entropies, including the endpoints by limits. The first randomization contracts divergence by data processing. [Strong data processing for finite channels](https://arxiv.org/abs/2010.01987)

Apply $W$ independently to $C^n$ to obtain the ideal mask $\widetilde A^n$. Relative entropy to the product reference contracts by $\eta$ also at block length $n$. Indeed, expand output divergence by the chain rule, apply the one-site bound conditioned on the past outputs, and use convexity to replace the output past by the input past in the upper bound. The resulting sum is at most $\eta D(P_{C^n}\Vert\prod_iq_{C,u_i})$. The reference cross entropy of the ideal mask is $n\bar H(A\mid U)+o(n)$, since the pooled root type is fixed in each cell.

To transfer the entropy conclusion to actual neighbors, couple their mask to this product-channel draw conditionally on $Y=y$. Sequentially couple the actual conditional bit given its past with the ideal Bernoulli bit by maximal coupling. The ideal coordinate remains independent of both pasts given the fixed root. Pinsker's inequality, Cauchy's inequality and the $o(n)$ conditional divergence bound give an expected $o(n)$ differing sites. If the mean disagreement fraction is $e$, the two entropies differ by at most $nh(e)$, by encoding the binary difference string. This proves
$$
 H(A^n(Z))\ \ge\ n\bigl[\bar H(A\mid U)-\eta g\bigr]-o(n).
$$
The entropy deficit allowance $\eta g$ is below **0.00000933 nats per site**. The same number bounds the mean one-site information about the actual neighbor bit provided by the position and the preceding *coarse root* history, conditional on the schedule cell. To verify this, sample a uniform index. For the ideal bit, one-site contraction bounds this information by $\eta$ times the corresponding coarse-root information, which equals the input divergence per site. The binary coupling transfers the estimate with error $o(1)$. Any fixed ordering of the coordinates gives the same bound. [Product-measure coupling in Hamming distance](https://people.lids.mit.edu/yp/homepage/data/wasser_gic.pdf)

## Counting masks that genuinely have many neighbors

Put $h_A=\bar H(A\mid U)$ and $h_C=\bar H(A\mid Y)$ in the reference law. For each shared root, restrict to masks with empirical frequencies tending to their Bernoulli means in every root-letter and schedule cell. Their actual conditional probability tends to one uniformly. Under the reference law the exceptions have exponentially small probability for each fixed tolerance, and the true list costs only $e^{o(n)}$. Tolerances may decrease slowly. The restriction costs $o(n)$ divergence, so the preceding bounds still apply.

Each surviving root-mask conditional atom has probability at most $e^{-nh_C+o(n)}$. The total number of admissible masks is at most $e^{nh_A+o(n)}$, by their pooled cell counts. A mask used by fewer than $(\Gamma e^{h_C-h_A})^n e^{-\delta n}$ roots contributes total probability at most its number of roots times $e^{-nh_C+o(n)}/|\mathcal Y|$. Summing over all masks makes the total low-use probability exponentially small for fixed $\delta>0$. Let $\delta$ decrease slowly. The entropy bound then forces at least $e^{n(h_A-\eta g)-o(n)}$ distinct remaining masks. Each has $(\Gamma e^{h_C-h_A})^n e^{-o(n)}$ shared roots, and each root individually uses at least $e^{nh_C-o(n)}$ distinct masks.

| Quantity | Exponential base |
|---|---:|
| Different true masks required for each shared root | $1.9520756\ldots$ |
| Different heavily used masks required in one code | $1.9749481\ldots$ |
| Full-degree shared roots using each of those masks | $2.8806603\ldots$ |
| Capacity for distinct eligible masks at the same type | $1.9749666\ldots$ |

The last line is attainable in a genuine common code without the additional root-incidence requirements. Take the conditional raw neighbor type obtained by applying $\Pi$ to the shared-word laws. Add one state in which two words are distinguished precisely when their masks differ. In that state choose one representative for each admissible mask, with exact raw counts in each cell. This has base $e^{h_A}$. Every ordinary state has raw-code base at least $3.1652721\ldots$ in this type by uniform translates of the 367-word seed. Every auxiliary state has density at least $(B/7)^n e^{-o(n)}$ by chart concavity. The least state capacity is thus the mask-state capacity. The finite-family theorem on the transitive conditional type class gives a single common code of that rate with distinct masks. The open upper bound concerns masks supporting the stated multiplicity of actual pairs with full degrees and completions. [Type-class construction and seed](SATURATED-ROOTS.md) · [Finite-family capacity theorem](https://doi.org/10.1016/0097-3165(94)90108-2)

Recording the full coarse pattern of each endpoint gives a second counting criterion. One code can realize a pattern-pair base above $4.0953019$ with full completion counts, while reaching the cutoff would require base $7.0129896\ldots$. [Pairs of coarse patterns in one code](COARSE-NEIGHBOR-PAIRS.md)

## Verification

Run `python3 -I disjoint-boxes/actual_extension_masks.py` from the research package. It rebuilds both bit-channel descriptions, the curvature constants, the two-schedule entropy deficit, the three actual incidence rates and the unconditional mask comparison. The four finite Lean statements check both curvature inequalities, the cost of conditioning on an event and the bound on the mass of unpopular masks. The entropy, coupling and common-code arguments are given above. [Exact replay](disjoint-boxes/actual_extension_masks.py) · [Rational intervals](disjoint-boxes/actual-extension-masks-replay.json) · [Lean source](disjoint-boxes/ActualExtensionMasks.lean) · [Compiler receipt](actual-extension-masks-verification.json)
