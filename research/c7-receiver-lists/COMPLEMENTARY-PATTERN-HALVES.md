# A two-step test on complementary halves of the seven-cycle

Fix a pattern on half the coordinates. Count two genuine four-word configurations in one code, requiring the outgoing pattern of the first to equal the incoming pattern of the second on the other half. If the two-step count can reach its ceiling of $472.2289815\ldots$ on the exponential scale, then $\Theta(C_7)\ge B=3.3176298032\ldots$. Conversely, $\Theta(C_7)\ge B$ forces this ceiling even for one prescribed starting pattern. A uniform exponential saving would prove the strict gap below the Lovász bound.

The maximum normalized growth rate for this count **equals the maximum normalized growth rate for the original four-word count**. Coordinate permutations can align the first step with any second-step code at subexponential cost. Consequently a mismatch at the join alone cannot supply the missing saving. There is an unconditional saving when the final word must come from a smaller collection. A collection of size at most $392^{n/5}$ supports at most $2.6317111^n e^{o(n)}$ nearly saturated intermediate patterns, below the required base $2.6482049\ldots$. The restriction on the final collection matters. [Seven-cycle target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) · [Pattern and code definitions](COARSE-NEIGHBOR-PAIRS.md)

## The finite count

In each of the sixteen phases divide the coordinates into equal left and right halves. Use block lengths for which the prescribed counts are integers. Each word is raw-balanced in every half-phase. Each counted ordered quadruple $(Y,Z,X,T)$ has the symmetric raw law $P_4$ in every half-phase. This law draws four letters independently from the native reverse-chart distribution given one uniform cycle edge. A pattern at a site is the **ordered pair** of native coarse groups for two of its letters. Write $\pi$ for the single-site pattern law, $h=\bar H(\pi)$ for the phase-averaged entropy in nats, and $b=B/7$. The four-word ceiling and three other rate bases are
$$
 R=b^4\exp\bar H(P_4),\qquad S=e^{h/2},\qquad L=R/S,\qquad A=R/S^2.
$$
They are respectively $57.5476928\ldots$, $2.6482049\ldots$, $21.7308302\ldots$ and $8.2058716\ldots$. Each half has $V_n=S^n e^{o(n)}$ pattern strings of the exact type and $V_n\le S^n$.

For a common code $C$ let $Q(C)$ count all its admissible quadruples. Fix an incoming pattern $u$ of $(Y,Z)$ on the left. Let $a_u(v)$ count quadruples with this $u$ and with the outgoing pattern of $(X,T)$ equal to $v$ on the right. Let $d(v)$ count all quadruples whose incoming pattern on the right is $v$. The second quadruple uses fresh roles in the same code. Equality of the two intermediate pattern strings is the joining condition. Write $W(C,u)=\sum_v a_u(v)d(v)$.

The product fine-output decoder gives every admissible quadruple a box of mass $R^{-n}$. Distinct quadruple boxes in one code are disjoint. Coarse groups can be read from every fine output in a word's box. The left input event $u$ has mass $S^{-n}$. The right output event $v$ also has mass $S^{-n}$ and is independent of $u$ because the two events use disjoint coordinates. Conditioning on $u$ and summing box masses gives the pointwise bounds
$$
      a_u(v)\le A^n,\qquad \sum_v a_u(v)\le L^n,\qquad d(v)\le L^n.
$$
In particular
$$
 \frac{W(C,u)}{L^{2n}}\le\frac{Q(C)}{R^n}\le\frac{|C|}{B^n}.
$$
The last inequality uses the fixed-word triple cap $(R/B)^n$ in any role. The same finite estimate holds with $|C|$ replaced by $|\mathcal L|$ if the third word of the second quadruple is confined to a subset $\mathcal L\subseteq C$. [Disjoint-box identity and fixed-word degree bound](SHARED-FOURTH-WORDS.md)

## Why the join preserves the bulk exponential rate

A genuine first-step code reaches $\sum_v a_u(v)=L^n e^{-o(n)}$ for a prescribed $u$. A construction is given below. In particular, since $V_n\le S^n$ and $a_u(v)\le A^n$, it reaches $A^n e^{-o(n)}$ for $S^n e^{-o(n)}$ distinct $v$ in a single code. An exponentially large choice of nearly full *incoming* counts is already possible.

Take any second common code $D$ at the same length and permute its coordinates uniformly within the half-phases. The action on the right pattern strings is transitive. For every $v$ its expected outgoing count is exactly $Q(D)/V_n$. The expected joined count with the first code therefore equals $(\sum_v a_u(v))Q(D)/V_n$. Some permutation attains this mean. Tensor powers synchronize the lengths of independently obtained first and second codes before taking the asymptotic rates.

To realize the result in one code, use four tagged copies of each code, one per role, applying the same chosen permutation to all four copies of $D$. In each left half-phase choose a finite header with its two quadruples independently of law $P_4$. In each right half-phase draw the first quadruple from $P_4$ and independently draw the second conditional on its input pattern matching the first output pattern. The two quadruple marginals are $P_4$. Cross-quadruple headers contain every raw pair on the left in every phase. Within a quadruple the ordinary and auxiliary separations follow from the support of its two-letter marginal. Appending this fixed rational header within the corresponding half-phases preserves the types and joining condition. Permuting coordinates within half-phases can carry the starting pattern to any prescribed string of its exact type. [Role headers and their separating supports](SHARED-FOURTH-WORDS.md)

It follows that
$$
 \limsup_n \max_{C,u} \left(\frac{W(C,u)}{L^{2n}}\right)^{1/n}
 =
 \limsup_n \max_D \left(\frac{Q(D)}{R^n}\right)^{1/n}.
$$
The same transitive averaging intersects any family of nearly full outgoing patterns with the available nearly full incoming patterns at a loss of only $e^{o(n)}$. Requiring half-phase balance gives the same bulk rate as imposing phase balance. After tensoring to make counts even, a uniform equal split of each phase preserves exactly half of each four-letter column count with probability $e^{-o(n)}$ by the multinomial formula. Only words in the retained quadruples are needed.

Write $s=\min(\Theta(C_7),B)$ for the common-code rate. The right side is between $(s/B)^4$ and $s/B$ by independent balanced role copies and the fixed-word cap. Hence the two-step ceiling is reached exactly when $\Theta(C_7)\ge B$. The published 700-coordinate lower bound $\Theta(C_7)>3.258840746644975107662540776574$ already gives a two-step count base greater than $439.6362484$. This numerical consequence uses the published lower bound as an input. [Four-role lower bound](WHOLE-WORD-RECTANGLES.md) · [Published 700-coordinate certificate](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity)

## How many intermediate patterns can attain both local limits?

One code unconditionally realizes **$1.9396640\ldots$ on the exponential scale different intermediate patterns** at which both $a_u(v)$ and $d(v)$ reach their respective full local rates. At the cutoff, $S^n e^{-o(n)}$ would be required in a single code. These counts measure near-full intermediates. The total joined count can also receive contributions from intermediate patterns with smaller counts.

Use one additional fixed partial observation of the right pattern. In the weak phase report which odd singleton occurs, or report that both labels are the even group. Two different odd singletons have zero joint probability. In each strong phase report whether either letter is the singleton $6$. On a designated tenth of those coordinates, also report whether the two labels agree when neither is the singleton. Denote the per-site observation by $V$, including the fixed subdivision as a conditioning parameter. After it is prescribed with its exact type, the number of compatible right patterns has growth base
$$
             S_0=\exp\!\left(\tfrac12[\bar H(\pi)-\bar H(V)]\right)
                =1.9396640\ldots .
$$

For the eight raw roles use the same joint law as in the header construction. On the left prescribe the starting pattern $u$. On the right prescribe $V$. On the left the second quadruple is unconstrained and has its original law. On the right each role has the raw marginal either of an endpoint of the observed pair or of a completion of that pair, conditioned on $V$. This holds for both quadruples since the four roles are exchangeable. The first quadruple has those same two types of marginals on the left with its whole input pattern observed.

Each role has a common code of density at least $b^n e^{-o(n)}$ in its conditional type. For the ordinary cycles the replay combines the uniform 367-word five-site seed on the left with the cellwise translated palette and seed certificates on the right. Across all 360 labelings the certified densities times seven exceed $3.4546866$ for endpoints and $3.3186262$ for completions, both strictly above $B$. On the left the same uniform translation certificate applies to the finer conditional raw type of the first quadruple as well. For the seed argument one may first take equal raw types in each five-site residue class in every cell, at subexponential cost, and permute the resulting code within the original cells. Auxiliary-state density is at least $b$ by concavity of raw entropy minus chart rate and balanced phase margins. The finite-family capacity theorem on a transitive type class combines the individual state bounds. [Palette and sliced-seed certificates](SCHEDULE-FAMILIES.md) · [Within-type capacity theorem](https://www.renyi.hu/~simonyi/grams.pdf)

Choose the eight role-code permutations independently within the relevant cells. Exact joint type counting gives expected joined count of base $L^2 e^{-\bar H(V)/2}=S_0 A L$. Indeed prescribing $u$ costs half a pattern entropy, joining the right inputs and outputs costs half a pattern entropy, and additionally prescribing $V$ costs half its entropy. The fixed header above, with matching observations, combines a realizing choice in one code. Each compatible $v$ can contribute at most $(AL)^n$. Splitting just below this value with a slowly vanishing exponent tolerance proves the claimed number of intermediates and both local rates. Omitting the second quadruple and the right observation gives the saturated first step used in the averaging argument. For that case the fully observed pair on the left refines the partial observation just verified. Transitivity transfers the resulting density to the finer type, and the uniform seed suffices on the right.

## A bound for arbitrary collections of final words

Let $\mathcal L\subseteq C$ have size at most $K^n e^{o(n)}$, with $K\le B$, and let $d_{\mathcal L}(v)$ require the third word of the second quadruple to lie in $\mathcal L$. For **every** code, the number of intermediate strings $v$ with $d_{\mathcal L}(v)=L^n e^{-o(n)}$ has upper growth base
$$
                       S(K/B)^{5/4}.
$$
A common vanishing tolerance is understood. For $K=367^{1/5}$ this gives an upper bound below $2.5887089$. For $K=392^{1/5}$ it gives one below $2.6317111$. The latter applies, for example, to a subexponential union of products of ordinary independent sets on blocks of at most five coordinates, using the bounds $3,10,33,112,392$. The estimate allows the rest of the code to be larger. [Fourth- and fifth-power upper bounds](https://charlesponeill.com/maths-releases/seven-cycle-five/)

In the native fine space the union of boxes of words in $\mathcal L$ has stationary product probability $|\mathcal L|/B^n$. Draw the right pattern uniformly from a set of $N$ qualifying strings. Its divergence from the stationary pattern product on the right is $n\log S-\log N$. Given a pattern, generate the fine output of the third role from the reference four-word decoder. On the left this is the stationary independent product. On the right it is a product of the site channels from the input pattern to one fresh fine output. The maximum total variation distance between two rows is exactly $1/2$ in the weak phase and $4/5$ in a strong phase.

For a channel with maximum row distance $\eta$, relative entropy contracts by at most $\eta$. For a finite proof take the positive and negative parts of $p-tq$. The lesser of their two masses after the channel is at most the original lesser mass times the distance between the two normalized image mixtures, hence at most $\eta$ times the original lesser mass. Integrating these excesses against $dt/t$ gives relative entropy. The product-channel estimate follows by the entropy chain rule and convexity, conditioning first on past outputs and then on past inputs. The ideal output divergence from the stationary fine product is therefore at most $(4/5)(n\log S-\log N)$. [Contraction coefficients for relative entropy](https://arxiv.org/abs/1508.06025)

For each qualifying pattern the union of the boxes of its actual restricted quadruples has conditional mass $d_{\mathcal L}(v)/L^n=e^{-o(n)}$. Conditioning the four-role reference on this event costs $o(n)$ divergence. Its third output now lies in the box union of $\mathcal L$. Couple this third output to the ideal product given the pattern, successively using maximal coupling of each conditional coordinate. Pinsker's and Cauchy's inequalities bound the expected fraction of mismatches by $o(1)$. The two output entropies consequently differ by $o(n)$ by encoding the mismatch locations and replacement letters. Their cross entropies under the stationary product also differ by $o(n)$ since its one-site probabilities are bounded away from zero. The ideal output divergence is therefore at least $n\log B-\log|\mathcal L|-o(n)$. Combining the two inequalities proves the bound.

The estimate also has a finite form. If $d_{\mathcal L}(v)\ge L^n e^{-n\delta}$ and $e=\sqrt{\delta/2}\le1/2$, the expected mismatch fraction is at most $e$. Encoding the differences costs at most $n[h_2(e)+e\log 3]$. The stationary probabilities in each phase have maximum-to-minimum ratio at most four, so the cross-entropy change is at most $ne\log4$. Thus for $|\mathcal L|\le K^n$ the count is at most
$$
 \left[S(K/B)^{5/4}\exp\!\left(\tfrac54[h_2(e)+e\log12]\right)\right]^n .
$$
At $K=392^{1/5}$ and $\delta=1/50000000$ the bracket is strictly below $2.6358907$. Covering $S^n e^{-o(n)}$ intermediates at even that tolerance needs at least $1.0046717^n e^{-o(n)}$ distinct collections of that size, where a collection covers a pattern if it supplies the specified final-word count. When $\mathcal L=C$ and $K=B$, the asymptotic bound returns $S$. A proof of the strict gap still needs a uniform saving for unrestricted codes.

## Verification

A later calculation raises the exponent for arbitrary final-word collections from $5/4$ to $49/20$. It also constructs a family of small collections serving every pattern of every code and proves a limitation on this pair of methods. [Completion-word collections](COMPLETION-LIBRARY-MENUS.md)

Run `python3 -I disjoint-boxes/complementary_pattern_halves.py` in the research package. It checks the rational site channels, total variation constants, seed and all 360 coverage comparisons, the two local incidence rates, the construction and both forms of the library estimate. Lean verifies the finite upper bound for a weighted join, the alignment by transitive averaging and the scaled excess inequality used in the channel contraction. The asymptotic construction and entropy arguments are given above. [Replay](disjoint-boxes/complementary_pattern_halves.py) · [Certified rates](disjoint-boxes/complementary-pattern-halves-replay.json) · [Lean source](disjoint-boxes/ComplementaryPatternHalves.lean) · [Compiler receipt](complementary-pattern-halves-verification.json)
