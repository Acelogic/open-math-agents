# Two-ended neighborhoods of full-degree completion words

There are genuine common seven-cycle codes with exponentially many words that simultaneously pass the ordinary close-pair test **at both endpoints** and have the maximum exponential number of four-word completions. The construction puts the two sets of endpoints in one prescribed small completion collection. It admits at least $1.35830835^n e^{-o(n)}$ words on each side, each joined within a surviving subgraph to at least $1.02079690^n e^{-o(n)}$ full-degree words on the other side. This holds for every assignment of the permitted direction lists, with the surviving subgraph allowed to depend on the lists. The cutoff would require the much larger endpoint base $B=3.31762980\ldots$. [Seven-cycle step](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) · [Distance and prediction tests](COMPLETION-DISTANCE-SHELL.md)

There is a stronger necessity concerning the collections themselves. For almost every high-multiplicity endpoint in a cutoff code, at least $1.00928755^n e^{-o(n)}$ different labels must each contain $1.01441533^n e^{-o(n)}$ qualifying neighbors. Those neighbors also attain the full four-word count conditional on that label. The earlier argument forced one collection with neighbor base $1.00508058$. Different labels here mean different strings in the sampled family. [Definition of the family and the binary observation](COMPLETION-LIBRARY-MENUS.md)

## A regular graph of actual root words

Use the weak and strong charts and the symmetric four-letter law $P_4$ from the seven-cycle construction. Each phase has equal left and right halves. Fix the binary library string on the right with the required exact type. In every weak half-phase fix the native group of each root letter. In every strong half-phase designate a $5/48$ fraction of sites as pinned to 6. These are the existing root schedules for which a common candidate code occupies density $(B/7)^n e^{-o(n)}$ in its required type. [Root schedules and certified candidate density](SCHEDULE-FAMILIES.md)

Use two finite dictionaries in the unmarked strong sites. The first encodes $t\in\mathbb Z/7$ in seven positions as
$$
 (t,t+1,t+2,t+3,t+4,t+5,2t)\pmod7 .
$$
The second encodes $t\in\mathbb Z/6$ using its six successive translates modulo six, interpreted as symbols $0,\ldots,5$, followed by $(2,2)$ for $t<3$ or $(1,3)$ otherwise. Use respectively $13/50$ and $2/5$ of each strong half-phase for the two dictionaries. Keep each source symbol equally frequent in each block group. Each dictionary separates every distinct pair in each of the 360 ordinary cycle labelings and in all 35 weak and 420 strong charts, as checked by the replay.

On the strong right, place the 6s required in marked cells among the pins and supply the rest of the pins in the unmarked cells. On the left all pins use the unmarked cell. Subtract the dictionary counts and the pins from the target raw library frequencies cell by cell. All remainders are nonnegative. In particular the second dictionary has average symbol law $(1/8,3/16,1/4,3/16,1/8,1/8,0)$. The weak root and strong free-site laws summed over library cells are exactly the prescribed schedule laws.

Fill the residual positions with one common code of the required cell types. For each ordinary cycle and cell the replay chooses the better of a translated 367-word five-site code and a proper coloring of sizes $3,3,1$ with fixed color positions and freely arranged letters in each color. The five-site coverage uses the fixed cell type on each residue within a block at polynomial cost. For every auxiliary state it uses the usual coarse chart and, on marked triples, the arrangements of the two specified letters in fixed non-wildcard positions. The finite-family theorem within a type combines the single-state rates, grouping cells as in the preceding distance construction. The certified residual rate per physical position exceeds $1.16706490$. Its Cartesian product with the two block groups gives root sets of size $N\ge 1.35830835^n e^{-o(n)}$. [Finite-family theorem within a type](https://www.renyi.hu/~simonyi/teaching/GCElectnotes.pdf#page=57) · [Conditional chart construction](SATURATED-ROOTS.md)

Leave the filler fixed on each edge of the root graph. Across the first dictionary change $k_7 n$ source symbols by one cyclic step, and across the second change $k_6 n$, where $k_7=3/800$ and $k_6=9/8000$. Distribute the changes equally among half-phases and source letters in each dictionary, half in each direction. This preserves all types and is reversible. Along divisible lengths it gives a regular bipartite graph between two copies of the roots. With $h$ the binary entropy in nats, $m_7=(15/16)(13/50)/7$ and $m_6=(15/16)(2/5)/8$, its degree has exponential base $d$ given by
$$
 \log d=m_7 h(k_7/m_7)+m_6 h(k_6/m_6)+(k_7+k_6)\log2 .
$$
Each edge has $39n/8000$ distinguishing sites and $231n/8000$ adjacent changes. A changed seven-block contributes six adjacent changes and one distinguishing change. The six rotations in the other dictionary contribute five adjacent changes and one distinguishing wrap. A third of its directed steps also cross the flag boundary, adding two adjacent changes each. These fractions are strictly inside the required distance bounds. The degree base is $1.02079690\ldots$.

## Keeping the signs unpredictable at both endpoints

Fix an endpoint, a direction vector, and the sets of changed positions in each source class. Before conditioning on the equal sign counts, take the directions independently with equal probability. For the first dictionary all six adjacent differences have opposite signs under the two choices. For the second dictionary, four rotations have opposite adjacent signs under both choices. Of the other two, precisely one is adjacent for each direction. For any $z\ge1$ the exponential moment for the shared positions in a block of size $j$ is at most $(1+z^j)/2$, because $z^i+z^{j-i}\le1+z^j$.

After conditioning, the total extra flag contribution is exactly $2k_6n/3$. The exclusive rotations can add at most $k_6 n$ correct guesses. The probability of the equal-splits conditioning is at least an inverse polynomial by the central binomial bound. Put $a=231/8000$. For a list of $1.0004^n$ vectors at this endpoint, the fraction of its neighbors achieving agreement $8/11$ at the adjacent positions is at most a polynomial times the $n$th power of
$$
 1.0004\,z^{-(8/11)a+(5/3)k_6}
 \left(\frac{1+z^6}{2}\right)^{k_7}
 \left(\frac{1+z^4}{2}\right)^{k_6}
 <0.99997293,\qquad z=7/6 .
$$
The estimate is uniform over lists chosen with full knowledge of the code. The graph is regular on both sides, so removing all successes at either endpoint removes an exponentially small fraction of its edges.

## Giving both endpoints full four-word degree

Write $D=17.34602602\ldots$ for the growth base of completions of a prescribed root to the symmetric four-word histogram. The native fine decoder gives the upper bound $D^n$. For each of the two endpoint roles, independently choose three candidate-code permutations within the schedule cells of each half-phase. Each possible candidate word is covered with probability at least $(B/7)^n e^{-o(n)}$. Given a fixed root, require the conditional law $P_4(\cdot\mid x)$ of the other three letters separately in every schedule cell. The pooled root margin is uniform. The method of types and the three independent permutations give expected count $D^n e^{-o(n)}$, uniformly in the root. Since the count is at most $D^n$, the probability of reaching $D^n e^{-o(n)}$ is at least $e^{-o(n)}$ with a suitably slow tolerance. The replay recomputes the candidate coverage over all ordinary labelings. [Full-degree root construction and upper bound](SATURATED-ROOTS.md)

For each fixed edge, the witness choices for its two endpoints are independent. Hence some single choice of the six candidate permutations retains at least $Nd^n e^{-o(n)}$ edges whose two endpoints have full degree. The sign estimate removes only $Nd^n e^{-\Omega(n)}$ edges even if the lists are chosen afterwards. Peel vertices of degree less than the surviving edge count divided by $4N$. This removes at most half the edges. The original degree upper bound then guarantees $N e^{-o(n)}$ surviving vertices on each side, each with degree at least $d^n e^{-o(n)}$.

Use constant headers to combine all eight roles in one code. On the left, sample the two quartet headers independently from $P_4$. On the right first sample the prescribed binary observation, then independently sample both roots from its raw conditional law. Complete each root's quartet from $P_4$ conditional on that root. Each quartet has the required marginal. Across quartets the left headers contain all raw pairs. Within each quartet the support provides the existing role separations. An exact rational realization preserves the two root types in the same small library. All header contributions to the counts of changed sites and sign guesses are bounded independently of $n$. Within-half-phase permutations give any prescribed string of the resulting library type along the construction lengths.

## What a high-rate code must do across labels

Let $J$ be the ordered pattern on the right, $X$ the third raw letter, and $U$ the binary observation with $U-J-X$. Write $M=\exp[\bar I(U;J)/2]$, $K=B\exp[-\bar I(U;X)/2]$ and
$$
 T=MK/B=\exp[\bar I(U;J\mid X)/2]=1.00928755\ldots .
$$
The sampled family has $M^n e^{o(n)}$ labels, and one of polynomially many labels compatible with a pattern covers each actual tuple. Add the tests for the required joint $(U,X)$ type for every word $x$. Each test has sampling probability $\exp[-n\bar I(U;X)/2+O(\log n)]$. A binomial upper tail and a union bound guarantee at most $T^n e^{o(n)}$ eligible labels for every $x$ in the same family.

For a fixed eligible $(x,u)$, at most $(D/T)^n e^{o(n)}$ actual completions have the specified joint $(J,X,U)$ type. Under the native decoder conditional on the root box, $J$ is an independent product with its site laws $P(J\mid x_i)$. The replay verifies this box identity directly from the fine tables. The conditional-type probability on the right is at most $\exp[-n\bar I(U;J\mid X)/2+O(\log n)]$. Each compatible four-word box, given the root, weighs $D^{-n}$. The upper base for the restricted count is therefore $D/T=17.18640627\ldots$.

At each pattern choose the label retaining the most tuples passing the joint type test. At a cutoff code the total retained count stays bulk-full because each pattern has polynomially many compatible labels. Thus there are $B^n e^{-o(n)}$ roots with retained degree $D^n e^{-o(n)}$. Splitting each root's count at a slowly vanishing exponent deficit shows that it has $T^n e^{-o(n)}$ distinct labels with retained count $(D/T)^n e^{-o(n)}$.

Apply the hereditary distance theorem inside that set of roots. For all but an exponentially small fraction of its members, choose $\lceil1.0195^n\rceil$ good neighbors evading predictions at both ends. Each neighbor has $T^n e^{-o(n)}$ qualifying labels. Sum the incidences, cap each label by the chosen degree, and discard labels below the mean with a slowly vanishing exponent tolerance. At least $T^n e^{-o(n)}$ labels each carry neighbors of growth base at least $1.0195\,T/M=1.01441533\ldots$. This concerns tuples retained under a single choice at each pattern. The explicit graph above proves its full-degree assertion for the complete four-word count. Whether the larger endpoint population and the simultaneous retained-label requirements can coexist at the cutoff remains open.

The same qualifying pair must also share exponentially many retained labels at the cutoff. Almost every high-completion root needs partners with exponentially many different right words and right marker profiles. A construction with two right words passes the shared-label and distance tests. [Shared completion labels and distinct right halves](SHARED-COMPLETION-LABELS.md)

## Verification

Run `python3 -I disjoint-boxes/two_ended_completion_words.py` from the research package. It checks all dictionary word pairs against all 815 states, the sign moments, residual types and rates, the candidate density certificate, and the conditional native pattern probabilities. Lean checks the opposite-sign moment, factorization for independent endpoint choices and the finite label-mass split. The probabilistic and asymptotic arguments are given above. [Replay](disjoint-boxes/two_ended_completion_words.py) · [Exact output](disjoint-boxes/two-ended-completion-words-replay.json) · [Lean source](disjoint-boxes/TwoEndedCompletionWords.lean) · [Compiler receipt](two-ended-completion-words-verification.json)
