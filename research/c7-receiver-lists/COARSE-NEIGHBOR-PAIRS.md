# Pairs of coarse patterns in a seven-cycle code

A code reaching the auxiliary cutoff would have to realize **$7.0129896\ldots$ on the exponential scale ordered pairs of coarse patterns**. For every counted pair there must be a bipartite graph of actual words with $1.1828716\ldots$ on the exponential scale vertices on each side and minimum degree $1.1575267\ldots$ on both sides. Every edge must extend to $5.9931621\ldots$ ordered pairs of other words. Each endpoint also has full total degree in the same code.

We construct, unconditionally, one code realizing **$4.0953019\ldots$ on the exponential scale different pattern pairs with all these properties simultaneously**. Each individual pattern pair of the prescribed joint type can attain the full local rates. A uniform exponential saving below the necessary number of rich pairs in one code would give the strict seven-cycle gap. [Upstream target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) · [Common codes and the symmetric four-word distribution](SHARED-FOURTH-WORDS.md)

## The graph inside two patterns

Let $b=B/7$, with $B=7(2^{22}/3^{90})^{1/112}<\vartheta(C_7)$. Use sixteen equal phases, one weak and fifteen strong. Words in a common code are balanced in every phase. Write $P_4$ for the four raw letters drawn independently given the same uniform hidden cycle edge, using the native reverse chart. Let $(Y,Z,S,T)$ have this law. Its two-letter marginal is symmetric. Bars on entropies average over phases in nats. A count with base $t$ means $t^n\exp[-o(n)]$ along admissible lengths, with upper bounds allowing $\exp[o(n)]$. [Phase charts, disjoint boxes and the cutoff](WHOLE-WORD-RECTANGLES.md)

Let $A$ and $A'$ be the native coarse labels of $Y$ and $Z$. The weak groups are $(0246,1,3,5)$ and the strong groups are $(024,135,6)$. Here each group is one label, so the strong pattern records neither the specified bit nor whether it is a wildcard. Write $J=(A,A')$. A pattern pair is an ordered pair of whole strings of these labels with their prescribed joint frequency in each phase.

For fixed pattern strings let $R$ bound the number of possible left endpoints of the prescribed type in one code. Symmetry gives the same bound on the right. For one such endpoint, let $W$ bound its number of word neighbors of the prescribed pair type in the other pattern. The native chart gives
$$
 R=b\exp\bar H(Y\mid J),\qquad
 W=b\exp\bar H(Z\mid Y,J),\qquad
 E=RW=b^2\exp\bar H(Y,Z\mid J).
$$
To see the calibration, condition the hidden edge on both coarse labels. For each possible edge the root's conditional row is its raw row restricted to its own coarse group. The four weak even-letter weights are equal. In a strong phase the wildcard weight is half the sum of the two specified weights, and the three unmarked weights are equal. Restriction to a whole coarse group and subsequent mixtures preserve these identities. The same argument works after observing the other raw letter. For any such row the difference between raw entropy and native-chart rate is linear in its coarse masses. On averaging it is $-\log b$, because the pooled raw law is balanced. Disjoint output boxes now give both bounds. The replay also checks them by direct evaluation of the chart entropy.

Put $M=\exp\bar H(J)$. There are at most $M^n$ ordered pattern pairs. With $G=b\exp\bar H(Z\mid Y)$ the global neighbor bound, the entropy chain rule gives $ME=BG$. The earlier four-word argument under $c=\Theta(C_7)\ge B$ supplies $(BG)^n\exp[-o(n)]$ actual edges in one code. Both endpoints have total triple degree of base $D=17.3460260\ldots$ and every retained edge has ordered completion count of base $Q=5.9931621\ldots$. The four-word degrees refer to the full symmetric histogram in all sixteen phases. [Simultaneous degree and completion pruning](ACTUAL-EXTENSION-MASKS.md)

Partition those edges by $J$. At most $E^n$ edges fit in any pair. Since $ME=BG$, there must be $M^n\exp[-o(n)]$ pairs with $E^n\exp[-o(n)]$ edges each. For such a pair delete left and right vertices of current degree below $W^n e^{-\epsilon_n n}$ until all remaining degrees pass. The two sides together lose at most $2R^n W^n e^{-\epsilon_n n}$ edges. Taking $\epsilon_n$ to zero more slowly than the original exponent loss retains the edge rate $E$ and forces the vertex rate $R$ on both sides. The same truncation applied to the first pattern shows that $2.7554649\ldots$ on the exponential scale first patterns must each have $2.5451202\ldots$ on the exponential scale rich partners.

## How many rich pairs can coexist?

Choose a pair of partial specifications $U=(U_1,U_2)$ for the two endpoints. In a weak phase these are their coarse labels. In a strong phase $U_i$ records whether a position is pinned to raw letter $6$. Let $F_i$ indicate that the corresponding raw letter is $6$. Their true marginal has probabilities $(11,1,1,1)/14$ in order $00,01,10,11$. Require $\Pr(U_i=1)=a=5/48$ and $U_i\le F_i$.

Set $q=(1/7-a)/(1-a)=13/301$. Give the strong pin pair probabilities
$$
 (\Pr(00),\Pr(01),\Pr(10),\Pr(11))
   =(142373,6235,6235,11045)/165888.
$$
Given the pins, fill each unpinned flag independently with probability $q$ of being $1$. This recovers the two-flag law above. Take the remaining raw letters and coarse labels from their original law conditional on the two flags. Equivalently, sample $P_4$ first and draw the pins from the resulting Bayes kernel on the flags. Thus $U$ is conditionally independent of all raw letters given $J$.

For this pin fraction the kernel maximizes the residual pattern entropy within each strong phase. Any admissible kernel has $H(F_1,F_2\mid U)\le \sum_i H(F_i\mid U_i)=2(1-a)h(q)$, where $h$ is binary entropy. The displayed kernel attains equality. In addition $H(J\mid F_1,F_2,U)\le H(J\mid F_1,F_2)$, also with equality here. In the weak phase the pair of coarse strings is already known. Hence the remaining pattern-pair base for these joint cell counts is
$$
 M_0=\exp\bar H(J\mid U)=4.0953019\ldots .
$$

Fix one realization of both partial specifications with this joint type. The earlier $5/48$ construction supplies a set of full-degree words of density $b^n\exp[-o(n)]$ among all balanced words compatible with either *one* endpoint specification. Indeed its size reaches the calibrated native cap for that specification. Permutations within its cells are transitive on the compatible raw words. Choose independent such permutations for the left and right endpoint codes, including each code's original degree witnesses. After these two draws, every prescribed endpoint pair in the finer type occurs with probability at least $b^{2n}\exp[-o(n)]$. [The full-degree construction at $5/48$ pins](SCHEDULE-FAMILIES.md)

The two completion roles need density $b^n\exp[-o(n)]$ in their marginal type given the **pair** of specifications. The replay obtains that marginal by weighting each hidden-edge row by the probability of both specifications given the edge. For each of the 360 ordinary cycles it checks cellwise covers by translated three-letter independent sets or by translates of the verified 367-word code in five coordinates. The least certified density, multiplied by seven on the exponential scale, exceeds $3.3403232>B$. For each auxiliary state the raw entropy minus the chart rate is concave in the raw marginal. Jensen's inequality on the balanced phase margins gives density at least $b$. The finite-family within-type theorem therefore supplies a common completion code of the required density. Random permutations within the joint specification cells give equal coverage to every word of that marginal. [Within-type graph capacities](https://www.renyi.hu/~simonyi/grams.pdf) · [Five-coordinate construction](https://arxiv.org/abs/1808.07438) · [Conditional chart rates](SCHEDULE-LIST-PACKING.md)

Take two independent completion-code copies, also independent of the endpoint permutations. The exact conditional type class now gives expected quadruple count of base
$$
 b^4\exp\bar H(Y,Z,S,T\mid U)=M_0 E Q .
$$
The identity uses $U$ depending only on $J$ and fresh pin randomness, $J$ being a function of $Y,Z$, and $Q=b^2\exp\bar H(S,T\mid Y,Z)$. Thus a single choice realizes the stated total.

To put the four roles and the two endpoints' degree witnesses in one code, use a fixed rational header within each phase. Draw its four main roles from $P_4$. Attach an independent triple with law $P_4(\cdot\mid Y)$ to the left endpoint and one with law $P_4(\cdot\mid Z)$ to the right endpoint, independently given the main roles. For each endpoint's three extra roles use its original code under the same coordinate permutation as the endpoint. The role headers preserve all three required four-word histograms. Every pair of header roles has the one-step pair law or a stationary power of its symmetric transition matrix. Its diagonal is positive, so every power contains the one-step support. That support separates every chart and every labeled ordinary cycle. Take the pins on the header from the same rational kernel. Tensor powers synchronize denominators and lengths. The fixed header then costs $o(n)$ in log counts and preserves the individual endpoint degrees. [Separating headers for shared words](SHARED-FOURTH-WORDS.md)

There are at most $M_0^n\exp[o(n)]$ compatible pattern pairs in this construction. Each takes at most $E^n$ edges and each edge at most $Q^n$ quadruples. Splitting first by pattern and then by edge gives $M_0^n\exp[-o(n)]$ patterns each with $E^n\exp[-o(n)]$ edges of full completion rate. The two-sided deletion estimate supplies the two minimum degrees and vertex counts within each pattern. Phase permutations carry any one of these rich pairs to any prescribed strings of its joint coarse type. This proves sharpness for a single prescribed pair and the simultaneous lower bound for one code. How many rich pairs can coexist in an arbitrary common code remains open.

Matching two such configurations on one half of the coordinates gives an equivalent rooted two-step test. A finite upper bound restricts how many intermediate patterns can draw their last word from the same small collection. [Complementary coordinate halves](COMPLEMENTARY-PATTERN-HALVES.md)

## Verification

Run `python3 -I disjoint-boxes/coarse_neighbor_pairs.py` from the research package. The program verifies chart calibration, all rate identities, the optimal joint pin law, the seed and the 360 ordinary coverage certificates. Lean checks the weighted two-sided deletion bound, the marked-cell mixture identity and the reverse pin margins. The abundance and construction arguments are given above. [Exact replay](disjoint-boxes/coarse_neighbor_pairs.py) · [Certified rates](disjoint-boxes/coarse-neighbor-pairs-replay.json) · [Lean source](disjoint-boxes/CoarseNeighborPairs.lean) · [Compiler receipt](coarse-neighbor-pairs-verification.json)
