# Counting four codewords in the seven-cycle

Write $c=\Theta(C_7)$, $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$, and $B=7(2^{22}/3^{90})^{1/112}=3.3176298032\ldots<\theta$. For the existing four-word rectangle count, the upper bound improves from $75.416322$ to **$73.5194743$** per physical site. If $c\ge B$, this count has growth strictly above $73.1129884$. A second count with a fully specified histogram has an exact threshold $R=72.93933378\ldots$. A positive exponential saving below $R$ would prove the strict seven-cycle gap. The estimate on actual codes needed for that saving is open. [Upstream problem](https://lefttosolve.com/p/itp-shannon-capacity-c7)

## The codes and the count

Use sixteen equal phases of length $m$, with $n=16m$. Each word has a uniform distribution on the seven raw letters within each phase. The common code separates all 360 relabelings of the ordinary cycle and all the following auxiliary chart states. One phase uses a partition into a group of four and three singletons. Each of the fifteen others uses a partition into two triples and one singleton. Inside one marked triple two letters specify opposite fine bits and the third admits either bit. The labels, the marked triple and the choice of weak phase are arbitrary and fixed for a given state. A word's *box* contains the fine outputs compatible at every site. Distinct codewords have disjoint boxes in each chart state.

The maximum common-code rate is $s=\min(c,B)$. To recall the rate argument, balancing an ordinary code costs a subexponential factor by passing to a type class and concatenating cyclic label shifts. The balanced weak chart has rate $7/4^{4/7}$. In a balanced strong chart, fix the coarse sequence and the wildcard positions within its marked triple. Vary the bits at the other marked positions with the prescribed counts. Together with all typical coarse sequences this realizes rate $7(4/3^6)^{1/7}$. A product fine-output measure gives the matching upper rate. Their sixteen-phase geometric mean is $B$. On each fixed balanced type class, coordinate permutations act transitively in every state. The finite-family zero-error capacity theorem gives the minimum of the individual rates, with block lengths allowed to grow. [Gargano, Körner and Vaccaro](https://doi.org/10.1016/0097-3165(94)90108-2)

The native weak groups are $\{0,2,4,6\},\{1\},\{3\},\{5\}$. The native strong groups, in order, are $\{0\},\{2\},\{4\},\{1,3,5\},\{6\}$. Strong groups 0 and 1 specify bits, group 2 is the wildcard, group 3 is the unmarked triple and group 4 is the singleton. Define the raw pair law $\Pi$ separately in each phase. Choose a uniform edge of the ordinary seven-cycle. Draw two endpoints independently from that edge, with replacement, and independently choose one allowed fine output for each. From each output draw a raw letter using the reverse chart channel with uniform input prior. The verifier constructs this law directly. It has uniform single-letter margins.

A rectangle consists of four distinct codewords in cyclic order whose four adjacent ordered pair tables all equal $\Pi$ in each phase. Let $v_4$ be the limsup of the maximum rectangle count to the power $1/n$ as $48{,}384\mid m$. For a prescribed rational full histogram, take phase lengths also divisible by its denominator. The weak and strong grouped supports have 58 and 467 configurations, respectively.

## The bound for every rectangle

Recover each whole codeword before drawing the fine output for the next. In the strong phase a site first samples a coarse cell from a table indexed by the groups of the previously recovered words at that site. For the marked cell it also samples a bit. If the completed word lies in a box, that box identifies its codeword and supplies the raw history for the next draw. Every experiment gives total mass at most one to its ordered tuples.

For each admissible column $x$, let $L(x)$ be the mean negative log score over the rotations and reflections of this decoder. The 233 nontrivial prediction rows in the certificate are normalized positive integer weights. For each unordered grouped edge $e$, write $q_e$ for its marginal and $a_e(x)$ for the fraction of the four edges of $x$ of that type. For the supplied rational costs $d_e$, every strong phase therefore has mean loss at most
$$
 \sum_e q_e d_e+
 \max_x\left(L(x)-\sum_e a_e(x)d_e\right).
$$
The verifier evaluates the maximum over every supported column. In the weak phase the output specifies the raw group. A positive edge potential $b_e$ gives the entropy bound $\log Z-4\sum_e q_e\log b_e$, where $Z=\sum_x\prod_{e\in x} b_e$ counts edges with their multiplicities. Across a rectangle the averaged negative log score is at most $nU$, with $e^U<73.5194743$. Its arithmetic mean success score over the eight experiments is at least $e^{-nU}$. Summing over rectangles proves the bound on $v_4$.

The limit of this particular calculation can be located as well. The replay gives a rational feasible weak and strong histogram and evaluates all 24 role orders. For each order the lowest possible expected native log loss is the sum of conditional coarse entropies and the conditional bit entropies weighted by the specified-bit frequencies. This follows from nonnegativity of relative entropy, row by row. The smallest value over the orders, exponentiated after phase averaging, exceeds $73.519471$. This lower endpoint applies to certificates that majorize native whole-role log loss on **every feasible histogram**, using only the previous groups at the same site. It makes no assertion about the number of rectangles realized in a code.

## A fixed histogram and a calibrated histogram

For a rational full grouped type $P$, independently expand every group uniformly to its raw letters. Write $H(P_{\rm raw})$ for the resulting entropy per site averaged over the phases. For the types here, the growth rate of exact-type rectangles is at least
$$
                         (s/7)^4\exp H(P_{\rm raw}).
$$
Take four independently coordinate-permuted copies of a common balanced code, permuting within phases. Each balanced raw word belongs to a copy with probability equal to the code size divided by the balanced class size. The number of tuples of the prescribed full type is $\exp(nH(P_{\rm raw})-o(n))$. Taking expectations gives the bound in four copies. Tensor powers supply the required divisibility. Append to each copy its role in a fixed header of the same rational type, and unite the copies. For each pair of roles the header support contains all ordinary cycle edges in every phase, hence crosses every nontrivial coarse partition. Its weak-phase support also contains a four-clique, which cannot fit a labeled seven-cycle. All four headers therefore distinguish their copies in every state.

The near-maximum-entropy histogram comes from rational edge potentials. Normalize their products, retain the largest common fraction whose edge distribution lies below the target, and put each edge's remaining mass on alternating columns $a,b,a,b$ and $b,a,b,a$. This preserves every ordered margin. For this one histogram the lower rate at $s=B$ exceeds $73.1129884$, and the full-role upper rate is below $73.2783415$.

The calibrated histogram uses the same weak type. Its strong table supplies 467 positive rational masses in lexicographic order on admissible grouped columns. It satisfies every ordered edge margin. At all 136 reachable prefixes in order $0,1,2,3$, let $a,b,w$ be the conditional masses of the two specified groups and the wildcard. The table satisfies **$2w=a+b$**. Use its own empirical conditional probabilities for the coarse draw and the specified-bit draw. The success probability at a strong site equals its grouped column probability multiplied, for each role, by $3/2,3/2,3,1,1$ according to the raw group. For instance the probability for specified group zero is $(a+b+w)a/(a+b)=3a/2$. For a wildcard both bits succeed. The replay checks the product identity on every column. The weak grouped score equals its type probability.

Balanced margins and uniform raw expansion now give every exact-type rectangle the same success mass $R^{-n}$, where
$$
 R=(B/7)^4\exp H(P_{\rm raw}),\qquad 72.93933378<R<72.93933379 .
$$
The first decoded word has total success probability $|C|/B^n$, because each balanced word's first-role box has mass $B^{-n}$. Consequently, for the calibrated count's growth $v_{\rm cal}$,
$$
                  R(s/B)^4\ \le\ v_{\rm cal}\ \le\ R s/B .
$$
In particular $v_{\rm cal}<R$ is equivalent to $c<B$.

## A prediction test using three whole words

Take a uniform calibrated rectangle from a fixed code $C$ with a positive count $M$, and an independent uniform site $I$. Condition on the fourth role specifying a bit at this site. This event $S$ has probability $15/56$. Let $p$ be the probability of bit 1 given the phase, the three local predecessor groups and $S$. Let $r$ be the probability given $S$, the site index, the three **whole** predecessor words and the fourth word's **whole coarse sequence**. All quantities refer to this distribution on actual rectangles.

The decoder may draw that coarse sequence first using the certified local probabilities, then use $r$ to sample the bit at each marked site. Its choice of bias depends only on information already available at that stage. Wildcard sites accept either bit. Over the uniform rectangle distribution the mean increase in log score per physical site is exactly
$$
 J_C=\frac{15}{56}\mathbb E\left[D_{\mathrm{KL}}
   (\operatorname{Bern}(r)\Vert\operatorname{Bern}(p))\mid S\right].
$$
The qualification by $S$ defines the guess from the specified training cases. The decoder need not know whether a particular marked site is a wildcard. Histories outside the support can use any distribution. The geometric mean over the $M$ tuples and the unit mass budget give $M\le R^n e^{-nJ_C}$. Pinsker's inequality with natural logarithms yields
$$
 J_C\ \ge\ 2(15/56)\,\mathbb E[(r-p)^2\mid S].
$$
Thus $c\ge B$ requires a sequence of codes attaining $v_{\rm cal}=R$ along which the root-mean-square change in this probability tends to zero. Proving that all sequences approaching the threshold have a positive limiting lower bound for this change would settle the strict gap. A uniform asymptotic RMS lower bound of $1/70$ for maximizing codes already implies $c<7^{53/86}$, since $2(15/56)/70^2>4\log(B/7^{53/86})$. The exact comparison also shows that a mean log-score gain of $1/9000$ nat per physical site suffices for that stronger cut. The missing estimate concerns the dependence supplied by whole words in the same code. [Background on zero-error decoding with side information](https://scl.ece.ucsb.edu/sites/default/files/publications/d03_3_0.pdf)

## How many triples in a single code can have many extensions?

Let $R_j=(B/7)^j\exp\bar H(P_{\rm raw}^{(j)})$, using the first $j$ roles of the calibrated histogram. Write $R_4=R$. Each prescribed prefix tuple of $j$ words has decoding score $R_j^{-n}$. After fixing the first $j$ words, each full extension therefore has conditional score $(R/R_j)^{-n}$. The extendible triples have rate at most $R_3=27.4763593\ldots$.

For a **fixed triple**, the maximum asymptotic number of fourth words is exactly $A=R/R_3=2.6546214\ldots$ per site. For a **fixed adjacent pair**, the corresponding rate of ordered pairs of extensions is $R/R_2=7.5960864\ldots$. Both rates are attained by genuine common codes on sequences of admissible lengths. Within those lengths any arrangement of the prescribed anchor type is equivalent by coordinate permutations.

Here is the underlying one-anchor construction. Prescribe the native ordered pair type $\Pi$ relative to one fixed word. Its candidate type class has exponent $H_{\rm cond}=H(\Pi)-\log 7$, averaged across phases. There are common codes in this class of rate at least $(B/7)e^{H_{\rm cond}}$.

* In each alternative auxiliary state, write $p$ for the candidate-letter law conditional on the fixed letter. In a weak chart a code can realize every coarse word of the required type. Its entropy loss is $H(X\mid D)$, with $D$ its coarse cell. In a strong chart fix the locations of the two specified letters within each marked portion and use every allowed arrangement of their bits. Its entropy loss is $H(f(X)\mid D)$, where $f$ merges the two specified letters. Conditional entropy is concave. The conditional laws in a phase average to uniform, so the combined loss is at most the uniform-input loss $\log(7/B)$ for that state.
* In an ordinary cycle state, choose a random translate of the independent triple with offsets $0,2,4$. If $b_i$ is the probability of including letter $i$, independent palettes across a conditional class cover a fraction $\exp(N\sum_i p_i\log b_i)$ in expectation. A second option uses uniform translates of the 367-word independent code on five coordinates, giving per-site coverage $367^{1/5}/7$. Each conditional class can use the better construction. For nine conditional profiles and all 360 cycle labelings the exact certificate gives seven times the resulting phase-averaged geometric coverage factor greater than $3.361592>B$. The finite-family theorem on these transitive conditional type classes then gives the claimed simultaneous rate. [Five-coordinate code](https://arxiv.org/abs/1808.07438) · [Seed checked in the replay](phase-patterns/seed367.json)

Each missing role for either the fixed triple or the fixed adjacent pair has an adjacent fixed word. Start that role with the preceding one-anchor code and permute coordinates within the adjacent word's phase and letter classes. Restricting to the refined type relative to **all** fixed words retains, in expectation, the same coverage density $(B/7)^n\exp[-o(n)]$ on the refined class. For two missing roles, independently permute their two one-anchor codes. The expected number of prescribed joint extensions equals their full conditional type-class size times the product of those two coverage densities. Use fixed headers of the full type to put the two copies and the anchors in a single code. Taking powers synchronizes lengths and type denominators. This gives the two matching lower rates. For a fixed triple it also gives codes where the last-bit RMS change above tends to zero under the distribution of its extensions.

If $d(H)$ is the number of fourth words extending an ordered triple $H$, then $d(H)\le A^n$. If $c\ge B$, some sequence of single codes must contain $R_3^n\exp[-o(n)]$ different triples, each having at least $A^n\exp[-o(n)]$ extensions. Indeed $M=\sum_H d(H)$ and there are at most $R_3^n$ eligible triples. More quantitatively, if the number with $d(H)\ge A^n e^{-\delta n}$ is at most $R_3^n e^{-\delta n+o(n)}$ on maximizing codes, splitting the sum at that threshold gives $v_{\rm cal}\le R e^{-\delta}$. The fixed-anchor constructions show why the multiplicity of the triples matters.

## Verification

Run `python3 -I disjoint-boxes/whole_word_rectangles.py` from the research package. It uses the standard library, reconstructs the edge law, checks the margins, symmetries, numerical inequalities and marked-prefix identities, and encloses logarithms with rational arithmetic. The floating-point exponential only selects an initial integer for comparisons that are then certified. The Lean file verifies finite box masses, adaptive decoding, the edge-cost and average log-score bounds, and the marked-cell identity. The asymptotic type argument and the information-theoretic implication are given above. [Integer certificate](disjoint-boxes/whole-word-rectangle-certificate.json) · [Exact replay](disjoint-boxes/whole_word_rectangles.py) · [Replay output](disjoint-boxes/whole-word-rectangles-replay.json) · [Lean source](disjoint-boxes/WholeWordRectangles.lean) · [Guard receipt](whole-word-rectangles-verification.json)
