# How many collections of completion words does a seven-cycle code need?

A code reaching the seven-cycle cutoff would need at least $1.01232098^n e^{-o(n)}$ different collections of completion words to serve its nearly full intermediate patterns. Every code admits a family of at most $1.01434653^n e^{o(n)}$ collections that serves every pattern. Each collection has at most $392^{n/5}$ words for sufficiently large $n$. The inequalities are compatible. We also prove that improving only the two one-site estimates used here leaves a strictly positive gap. [Seven-cycle target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) · [Two-step counts and the reduction to rich patterns](COMPLEMENTARY-PATTERN-HALVES.md)

## The objects being counted

Use the balanced common codes and the two equal halves of each phase from the previous construction. Write $J$ for the ordered pair of native coarse labels of the first two raw letters in a four-word configuration, $X$ for its third raw letter, and $F$ for its third fine output. All site laws come from the same symmetric four-word decoder. The bar denotes the weighted average over phases, with weak weight $1/16$ and strong weight $15/16$. Let $\pi$ be the phase's law of $J$, $W$ its channel from $J$ to $F$, and $\rho=\pi W$. With $B=7(2^{22}/3^{90})^{1/112}=3.31762980\ldots$, write $S=\exp(\bar H(J)/2)=2.64820498\ldots$ and $L=21.7308302\ldots$ for the conditional four-word ceiling.

For an actual common code $C$ and a right-half pattern string $v$ of the prescribed type, $d(v)$ counts its admissible quadruples having that pattern. Write $d_{\mathcal L}(v)$ for the same count with the third word in $\mathcal L\subseteq C$. A nearly full pattern has $d(v)\ge L^n e^{-o(n)}$ with a common sublinear deficit. A collection serves it if the restricted count also reaches this rate. At $\Theta(C_7)\ge B$, some sequence of codes has $S^n e^{-o(n)}$ nearly full patterns. Each balanced word has native fine box mass $B^{-n}$, and distinct words of the code have disjoint boxes. Conditioned on $v$, each eligible quadruple has box mass $L^{-n}$. [Fine boxes, calibration and the fixed-role bound](SHARED-FOURTH-WORDS.md)

## A finite bound for any collection in any code

Let $E$ be the union of the fine boxes of $\mathcal L$. Its stationary mass is $|\mathcal L|/B^n$. Under the reference decoder the conditional probability of $E$ given $v$ is at least $d_{\mathcal L}(v)/L^n$. The left half of its third output is an independent stationary product. The right half is drawn through the product of the channels $W$.

Both phase channels satisfy, for every nonnegative function $f$ of the four fine symbols,
$$
 \|Wf\|_{196,\pi}\le\|f\|_{80,\rho}.
$$
This inequality tensorizes. For two sites apply the one-site inequalities successively, moving the inner $L^{80}$ norm past the outer $L^{196}$ norm by Minkowski's inequality. Iteration gives the product inequality. Averaging the indicator of $E$ over the independent left half costs at most its stationary $L^{80}$ norm, by Jensen's inequality. Every exact-type $v$ has product probability $S^{-n}$. Therefore
$$
 S^{-n}\sum_v \left(\frac{d_{\mathcal L}(v)}{L^n}\right)^{196}
 \le \left(\frac{|\mathcal L|}{B^n}\right)^{49/20}.
$$
For $|\mathcal L|\le K^n$, the number of patterns with $d_{\mathcal L}(v)\ge L^n e^{-n\delta}$ is at most
$$
 \left[S(K/B)^{49/20}e^{196\delta}\right]^n .
$$
With $K=392^{1/5}$ the zero-deficit limiting base is $2.61597360\ldots$. At $\delta=1/50{,}000{,}000$ it is below $2.61598387$. Covering all the nearly full patterns at the cutoff consequently needs a family of growth base at least $(B/K)^{49/20}=1.01232098\ldots$. With the stated fixed tolerance the lower base is still above $1.01231701$. [Conditional event bounds of Ahlswede, Gács and Körner](https://www.cs.bu.edu/faculty/gacs/papers/AhlswedeGacsKorner.pdf) · [Joint types and hypercontractivity](https://arxiv.org/abs/2102.00668)

## An upper bound that applies to every code

Choose a finite auxiliary observation $U$ of the pattern, with $U-J-X$ a Markov chain. Only the right halves are observed. In a strong phase the coarse labels $0,1,2$ stand for $\{0,2,4\}$, $\{1,3,5\}$ and $\{6\}$. Use a binary $U$ with probability of one equal to $13/80$ on unordered pair $\{0,2\}$, $1/500$ on $\{1,2\}$, and $1/52$ on the pair $(2,2)$. All other pairs and all weak sites give zero.

There is a family of observation strings of size at most
$$
 M_U^n e^{o(n)},\qquad M_U=\exp(\bar I(U;J)/2).
$$
For every possible pair $(v,x)$ of the required empirical law there is a string in the family whose joint empirical distribution with $(v,x)$ is $P(J,X)P(U\mid J)$ in every right half-phase. Each $v$ is compatible with at most a polynomial number of family members, where compatibility only uses the $(J,U)$ marginal.

To see both assertions, sample strings independently and uniformly from the marginal $U$ type in each right half-phase. For fixed $(v,x)$, the multinomial formula gives success probability $M_U^{-n}n^{O(1)}$. For fixed $v$, the compatibility probability has the same exponent. Their exponents agree because $I(U;X\mid J)=0$. The alphabet sizes are fixed, so the polynomial bounds are uniform. Use $M_U^n n^a$ draws with $a$ large enough that every pair has expected coverage at least $n^2$. The chance any particular pair is missed is at most $e^{-n^2}$. Each single pattern's expected list size is bounded by another fixed polynomial. A binomial upper tail gives failure probability at most $e^{-n^2}$ for a larger polynomial bound. There are at most exponentially many pairs and patterns. The union bound gives one family satisfying both requirements. For general admissible lengths round the counts of $U$ within each $(J,X)$ cell, preserving that cell's total and its zero probabilities. The resulting common types differ in bounded counts and change all log counts by $O(\log n)$.

For each sampled string $u$, take the actual words in $C$ with the required raw type in its right $(\text{phase},U)$ cells and balanced left half-phases. This is $\mathcal L_u$. Every eligible quadruple at $v$ belongs to at least one of its compatible collections. Some single compatible collection thus retains at least $d(v)/\operatorname{poly}(n)$ of its quadruples.

The native decoder bounds the collection's growth base by
$$
 K_U=B\exp(-\bar I(U;X)/2).
$$
Indeed every conditional right raw law is a mixture of native completion rows. Its weak even-letter weights are equal. Its strong row satisfies $2p_4=p_0+p_2$ and $p_1=p_3=p_5$. The native chart rate on these rows differs from the raw entropy by a function linear in the coarse masses. The masses average to the original balanced masses. Hence conditioning on $U$ changes the right chart exponent by $-I(U;X)$ and leaves the left chart rate at its stationary value. The type rounding above changes the exponent times $n$ by $O(\log n)$ by finite-alphabet entropy continuity. The replay evaluates the conditional chart rates directly as well. [Conditional chart bounds](COARSE-NEIGHBOR-PAIRS.md)

For this observation, $K_U=3.30108340\ldots<392^{1/5}=3.30108884\ldots$ and $M_U=1.01434652\ldots$. A collection specific to a *single* prescribed $v$ has the still smaller base $2.96051421\ldots$, obtained by revealing $J$ itself. What matters for the cutoff is how many different collections the code needs across its nearly full patterns.

## Verifying the channel inequalities

Put $p=80$, $q=196$ and normalize $t_i\ge0$ by $\sum_i\rho_i t_i=1$. It suffices to bound $\Phi(t)=\sum_j\pi_j[W(t^{1/p})_j]^q$ by one on this simplex. The exact verifier covers the weak simplex with 15,626 leaves and the strong simplex with 6,599.

On any subsimplex with positive centroid $c$, write $m_j=W(c^{1/p})_j$. Jensen's inequality with weights $W_{ji}c_i^{1/p}/m_j$ gives
$$
 [W(t^{1/p})_j]^p\le m_j^{p-1}\sum_i W_{ji}c_i^{1/p}\frac{t_i}{c_i}.
$$
The right side is a nonnegative affine function. Raising it to $q/p$ and summing with weights $\pi$ gives a convex upper bound, so it suffices to verify that upper bound at the vertices. If the test is inconclusive, the verifier bisects a longest edge. All upward-rounded roots are certified by integer powers. The two children together cover their parent.

At the stationary point the bound is an equality. For its neighborhood the verifier checks all principal minors of the matrix for $\mathrm{Var}_\pi(Wh)\le\lambda\mathrm{Var}_\rho(h)$, with $\lambda=3/8$. For $|t_i-1|\le e=1/96$ and a tangent direction $v$ with $\sum\rho_i v_i=0$, put $y_i=t_i^{1/p-1}v_i$. Then $|E_\rho y|\le e(E_\rho y^2)^{1/2}$ since $E_\rho(t^{1-1/p}y)=0$. With $m_j=W(t^{1/p})_j$ the directional Hessian, divided by $q/p^2$, equals
$$
 (q-1)\sum_j\pi_j m_j^{q-2}(Wy)_j^2
 -(p-1)\sum_j\pi_j m_j^{q-1}W(y^2/t^{1/p})_j .
$$
It is nonpositive whenever
$$
 \frac{q-1}{p-1}\,[\lambda+(1-\lambda)e^2]
 \left(\frac{1+e}{1-e}\right)^{(q-1)/p}<1.
$$
The replay checks this strict inequality by integer comparison. At $t=1$ the value is one and the tangent derivative vanishes. Concavity along the segment from $1$ proves the bound throughout this neighborhood.

## Why tuning these two estimates still leaves a gap

Any constant-one one-site estimate $\|Wf\|_q\le\|f\|_p$ implies
$$
 D(\nu W\Vert\rho)\le (p/q)D(\nu\Vert\pi)
$$
for every input law $\nu$. Indeed take $f=e^{h/p}$, use Jensen to bound $e^{Wh/p}$ by $Wf$, and apply the finite variational formula for relative entropy. Averaging this inequality over the conditional law given an observation yields the corresponding mutual information bound.

On the strong fine channel, give masses $85/100$, $2/100$ and $13/100$ to the respective distinct rows $(1/2,0,0,1/2)$, $(0,0,1/2,1/2)$ and $(1/4,0,1/4,1/2)$. Use the stationary conditional proportions among inputs sharing a row. Directed log bounds give $D(\nu W\Vert\rho)>(15/37)D(\nu\Vert\pi)$. Consequently the exponent $q/p$ in a common fine-output moment estimate must be strictly below $37/15$.

For the actual raw completion, $I(U;X)\le(2/5)I(U;J)$ in both phases. The weak fine channel satisfies the stronger moment bound $p=80,q=200$ by the same simplex certificate. Its raw output replaces the weak even symbol uniformly by one of four letters. In a strong phase first merge fine outputs 0 and 1. The resulting three-output channel satisfies $p=80,q=240$ with $\lambda=3/10$. Both auxiliary checks use $e=1/128$. When passing from a strong fine output to the raw letter, the distinction between 0 and 1 survives with probability $2/3$. Otherwise it gives the shared wildcard 4. Output 2 splits uniformly among $1,3,5$ and output 3 gives 6. The entropy chain rule therefore makes raw divergence exactly $2/3$ times fine divergence plus $1/3$ times merged divergence. Its contraction coefficient is at most $(2/3)(20/49)+(1/3)(1/3)=169/441<2/5$.

It follows that any observation using the two formulas for $K_U$ and $M_U$ above with $K_U\le K<B$ costs $M_U\ge(B/K)^{5/2}$. Even the best common fine-channel moment exponent would give a required base strictly below $(B/K)^{37/15}$. At $K=392^{1/5}$ those two limits are above $1.01257400$ and below $1.01240533$, respectively. Thus these two optimizations alone cannot force a contradiction. An estimate exploiting the ordinary cycle separation of the actual words inside or across the collections could change either side.

## Reproduction

The ordinary cycle separation also restricts the distances between high-multiplicity completion words in these collections. [Distances between completion words](COMPLETION-DISTANCE-SHELL.md)

Run `python3 -I disjoint-boxes/completion_library_menus.py` from the research package. It reconstructs the channels from the seven-cycle, checks the simplex covers and the divergence witness, and certifies the size and count intervals. Four finite Lean lemmas verify the normalized Jensen majorant, the centered variance estimate, the power count and the retention argument. The product, asymptotic covering and high-rate deductions are proved above. [Replay](disjoint-boxes/completion_library_menus.py) · [Channel verifier](disjoint-boxes/fine_channel_moments.py) · [Exact output](disjoint-boxes/completion-library-menus-replay.json) · [Lean source](disjoint-boxes/CompletionLibraryMenus.lean) · [Compiler receipt](completion-library-menus-verification.json)
