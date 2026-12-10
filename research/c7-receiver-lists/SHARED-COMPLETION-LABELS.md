# Shared labels and distinct right halves in seven-cycle codes

Assume the Shannon capacity of the seven-cycle is at least the previously certified cutoff $B=3.31762980\ldots$. There must then be a common code with $B^n e^{-o(n)}$ high-completion words. Almost every such word needs more than $1.055^n$ qualifying partners. Those partners must have more than $1.024^n$ distinct right words and more than $1.005^n$ distinct right marker profiles. Each qualifying pair shares more than $1.0083^n$ labels under which **both** endpoints have the full label-restricted four-word completion rate. The exceptional population has upper exponential base $3.31753909$. This upper bound applies to words that fail a requirement. The high-completion words that meet all the requirements are still unbounded below the cutoff. [Seven-cycle target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) · [Definition of the completion counts](TWO-ENDED-COMPLETION-WORDS.md)

There is a genuine construction illustrating the distinction. A bipartite graph inside one common code has endpoint base $1.10617434$ on each side, neighbor base $1.06200326$, and shared retained-label base above $1.00928311$ on every surviving edge. It passes the distance and sign tests in both halves. The displayed graph uses just two right words. For each center all its displayed neighbors have the same right word.

## The qualifying pairs

Keep one label per right pattern in the sixteen-phase family. The earlier counting argument supplies $B^n e^{-o(n)}$ roots having $T^n e^{-o(n)}$ rich labels each, from a menu of at most $M^n e^{o(n)}$ distinct binary strings. Every root is eligible for at most $T^n e^{o(n)}$ labels. Here $M=1.01434652\ldots$, $K=3.30108340\ldots$ and $T=MK/B=1.00928755\ldots$. A label is rich for a root if its retained four-word count has base $D/T=17.18640627\ldots$, where $D$ is the unrestricted root-completion base. All memberships use the same choice at each pattern. The slowly vanishing exponent tolerance may be chosen uniform over these roots and labels. [Binary menu](COMPLETION-LIBRARY-MENUS.md) · [Per-root and per-label bounds](TWO-ENDED-COMPLETION-WORDS.md)

Use the ordinary cycle in the raw order $(0,5,2,3,1,4,6)$. The common code is independent in this labeling. Let $a$ count adjacent differences, $b$ the other nonzero differences, and let $n$ count physical sites. A qualifying pair satisfies all of the following.

- $a>n/125$ and $b<n/20$. The left halves together and the strong right halves together each contain more than $3n/1000$ distinguishing differences. In particular $b>3n/500$.
- More than $1.0083^n$ labels are rich for both endpoints and survive their sign predictions. For each word and each label one may prescribe up to $1.0004^n$ direction strings, after seeing the code. A string succeeds if it predicts at least three quarters of the adjacent changes in the view from that endpoint. Neither endpoint has a successful string for each surviving label.

The right word is the entire raw right half. Its marker profile records $r_x=\Pr(U=1\mid X=x)$ at each strong right site. In the above cycle order the seven values are
\[
 (179/6240,\ 151/156000,\ 0,\ 151/156000,\ 151/156000,\ 179/12480,\ 4777/104000).
\]
The strong right sites constitute $15/32$ of the physical length. Four of the seven marker values, counted by their input letters, specify a unique raw symbol.

## Weighting the pairs inside each label

Put $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$, $\beta=1/(2\cos(\pi/7))$, $\beta_p=p+(1-p)\beta$ and $\lambda_p=1+(\theta-1)p$. Use $p=1/100$. The local soft Gram matrix $G_p$ has entries $1,\beta_p,p$ on equal, adjacent and distinguishing pairs. Its tensor product gives $W(x,y)=\beta_p^a p^b$. If $u_z$ are the standard seven-cycle unit vectors and $h$ their unit handle, $G_p$ is the Gram matrix of $w_z=[(1-p)I+p\theta hh^\top]^{1/2}u_z$. The original product vectors of every independent code are orthonormal. Consequently its total $W$-weight is at most its size times $\lambda_p^n$. With differing parameters by site one uses the product of the corresponding $\lambda$'s. [Ordinary spectral estimate](COMPLETION-DISTANCE-SHELL.md) · [Lovász's representation](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00238/07403/Lovasz_eth_orth1.pdf)

For a fixed label use the stationary handle except on the strong right sites. In those cells normalize $\sum_i v_i w_i$, using respectively
\[
 v_0=(2550,2595,2589,2588,2591,2577,2516),\qquad
 v_1=(4185,375,0,860,426,2626,5412).
\]
The order of the coefficients is the displayed cycle order. The axes depend only on the label string. Each input in the cell has positive overlap $(G_pv)_i/\sqrt{v^\top G_pv}$. The product overlap is constant on its prescribed type. Writing $P(i,u)$ for the joint strong-phase law, the improvement over the stationary squared overlap has logarithm
\[
 \Delta={15\over32}\sum_{i,u}P(i,u)
 \log {[(G_p v_u)_i]^2\over (v_u^\top G_pv_u)(\lambda_p/\theta)} .
\]
The replay encloses $e^\Delta$ between $1.00406781$ and $1.00406782$. This uses the composition of the words within each label. [Marton on probabilistic graph capacity](https://doi.org/10.1006/jctb.1993.1015)

Let $S$ be any subset of the high-completion roots, $S_u$ its members rich for $u$, and $\eta=(\lambda_p/\theta)e^\Delta$. Projection of the sum of their soft product vectors on the product handle bounds their total weight below by $|S_u|^2\eta^n e^{-o(n)}$. Summing and applying Cauchy–Schwarz to $|S_u|$ gives
\[
 \sum_{x,y\in S} W(x,y)\,|\{u:x,y\in S_u\}|
 \ \ge\ |S|^2(\eta T^2/M)^n e^{-o(n)}.
\]
The full-population mean per root and label has base $E=K\eta=1.02220347\ldots$. The common-label threshold before exclusions is $TE/\lambda_p=1.00832757\ldots$. Uniform independent $T^n$-subsets of a menu of size $M^n$ would give common-label expectation with base $T^2/M=1.00425382\ldots$.

## Bounding each excluded contribution

For a window of fraction $f$ with at most $3n/1000$ distinguishing differences, change $p$ to $q=1/250$ in that window. On each $S_u$ the contribution per word has upper base
\[
 A_f=\lambda_p^{1-f}
       [(\beta_p/\beta_q)\lambda_q]^f(p/q)^{3/1000}.
\]
Use $f=1/2$ for the left halves and $15/32$ for the strong right halves. For $b\ge n/20$, changing every site to $q'=1/40$ gives upper base $\lambda_{q'}(p/q')^{1/20}$.

The two incident edges at a fixed letter, with weights $1/2,1/2$, and the two edges partitioning its four far letters, with weights $p,p$, give $\sum_y 2^{-a}p^b\le(1+2p)^n$. Products of chosen edges are cliques. Thus $a\le n/125$ costs at most $[(1+2p)(2\beta_p)^{1/125}]^n$ per word. Tilting the incident weights to $3/4,1/4$ pays for every successful prediction since $\beta_p^4<(3/4)^3(1/4)$. The row cost of a list has base at most $1.0004(1+2p)$. Symmetry gives the same cost for the other endpoint. These are label-by-label bounds and allow separate lists for every word-label pair. [Incident-edge argument](COMPLETION-DISTANCE-SHELL.md)

Put $L=1.0083$. Pairs left with at most $L^n$ common surviving labels cost at most $|S|(L\lambda_p)^n$ by the ordinary operator bound. If each member of $S$ has at most $1.055^n$ qualifying neighbors in $S$, the remaining contribution costs at most $|S|[T(1.055)\beta_p^{1/125}p^{3/500}]^n e^{o(n)}$.

For the two diversity bounds, index the bins by right words or by marker profiles. Let $V_{ij}$ contain the roots in bin $i$ having at least one qualifying neighbor in bin $j$, within $S$. Between bins $i,j$ all such edges lie in $V_{ij}\times V_{ji}$. In the raw-right case the right weight is constant on these edges and is at most $p^{3n/1000}$. Within either set, deleting its fixed right word leaves an independent code on the left. Cauchy–Schwarz for the left soft vectors bounds the cross weight by
\[
  p^{3n/1000}\lambda_p^{n/2}\sqrt{|V_{ij}|\,|V_{ji}|}.
\]
For a fixed profile, the $15n/56$ positions where its marker value specifies a singleton raw letter are fixed. All root words have balanced raw type in each half-phase. Deleting these positions gives an independent code, so the self-energy is at most $|V_{ij}|\,\lambda_p^{(1-15/56)n}$. Cauchy–Schwarz in the full soft Gram representation now bounds the cross weight by $\lambda_p^{(1-15/56)n}\sqrt{|V_{ij}|\,|V_{ji}|}$. The fixed positions can be different in the two bins.

The sum of these geometric means is at most $\sum_{ij}|V_{ij}|$ by arithmetic–geometric mean and transposition. If each root has neighbors in at most $P^n$ bins, the last sum is at most $|S|P^n$. Multiplying by the maximum label multiplicity gives the remaining contribution with the two respective per-root-and-label bases
\[
 (1.024)\lambda_p^{1/2}p^{3/1000},\qquad
 (1.005)\lambda_p^{1-15/56}.
\]
Take $S$ separately to be the words failing each of the three degree or diversity requirements in the whole set. The relevant failure persists inside $S$. Compare its quadratic lower bound with all the excluded upper contributions. Each per-root-and-label base $A$ gives population upper base $BA/E$. The term for few common labels gives $BL/(TE/\lambda_p)$. The largest is below $3.31753909$ in each case. A union of three exceptional sets has the same upper exponential base.

## A second test on the actual marker profiles

Write $F(i,j)=\sqrt{r_ir_j}+\sqrt{(1-r_i)(1-r_j)}$. Define $\Psi(x,y)=-n^{-1}\sum_{\rm strong\ right}\log F(x_t,y_t)$. The sampler can simultaneously ensure, for every ordered raw pair, at most $\max(1,T^n e^{-n\Psi}) e^{o(n)}$ eligible labels. Indeed each jointly eligible string has the prescribed conditional-type probability under both endpoint product laws for $U$. Its common probability is $e^{-n\bar H(U\mid X)/2+O(\log n)}$. Summing the geometric mean of the two laws bounds the mass by the product of their local $F$'s. Divide the count by the size of the marginal observation type and multiply by the number of draws. The usual binomial tail with polynomial slack handles all at most $49^n$ tests. These tests can be imposed along with the pattern coverage and single-root upper bounds. Duplicate sampled strings may be removed.

A qualifying pair therefore has $\Psi\le\log(T/L)+o(1)<0.00098+o(1)$ nats per physical site. Independent uniform raw letters give mean cost above $0.00279$. This lower similarity cost must coexist with the large number of *distinct* profiles.

## A common code with two right words

Split the physical sites into their equal left and right halves, each containing all sixteen phases in the prescribed proportions. On the left use a fixed balanced weak root schedule. In every strong phase pin $5/48$ of the coordinates to raw 6, assign $13/48$ to the seven-symbol dictionary, and $5/8$ to six equally frequent rotations of the six-symbol dictionary. In cycle-order indices the dictionaries are
\[
 (t,t+1,\ldots,t+5,2t)\pmod 7,\qquad
 ((t+i\bmod6)_{i=0}^5,\ (2,2)\ \text{if }t<3,\ (1,3)\ \text{otherwise}).
\]
A rotation adds its offset modulo six to all eight outputs of the second dictionary. Convert all outputs to raw letters by the displayed cycle order. In each group use every source symbol equally often. The seven-block supplies uniform raw letters, and the six rotations together are uniform on the six unpinned letters. The raw margin is exactly uniform. Every distinct pair of entries in every dictionary is separated in all 815 individual states, as checked directly. [Original dictionaries and schedule construction](TWO-ENDED-COMPLETION-WORDS.md)

Per physical site let $m_7=(15/32)(13/48)/7$, $m_6=(15/32)(5/8)/8$ and $k_j=2m_j/3$. The left roots number $(7^{m_7}6^{m_6})^n e^{-o(n)}$. From each source class designate a third as unchanged, a third as stepped forward, a third as stepped backward. This preserves the uniform types and produces a regular graph of degree $3^{(m_7+m_6)n} e^{-o(n)}$. On every edge $a/n=6k_7+5k_6+5k_6/9$ and the left distinguishing fraction is $k_7+10k_6/9$. Four shared positions in a changed six-block and six in a seven-block give opposite signs under the two choices. The six-block has at most one extra correct prediction from its exclusive rotations, and a total $5k_6n/9$ adjacent flag positions. Conditioning on the balanced signs costs a polynomial factor. For one endpoint and one label, the predicted fraction of edges is at most a polynomial times the $n$th power of
\[
  1.0004\,z^{-3a/(4n)+k_6+5k_6/9}
   [(1+z^6)/2]^{k_7}[(1+z^4)/2]^{k_6}<0.99768918,\qquad z=6/5 .
\]
These estimates allow bounded header errors.

On the left, use three independently permuted candidate codes at each of the two endpoint roles. The schedule is exactly the one with a $5/48$ strong pin and fixed weak group. The candidate density lower bound $(B/7)^{n/2}e^{-o(n)}$ applies to that schedule. Under the symmetric four-letter histogram, each fixed left root has expected left completion count $D^{n/2}e^{-o(n)}$ and upper bound $D^{n/2}$. For each edge the two sets of witness choices are independent. One choice therefore keeps an $e^{-o(n)}$ fraction of all edges with both endpoints attaining the full left completion rate. Fixed role headers on the left separate all eight root and candidate roles and keep each quartet's type. [Candidate density and role headers](SATURATED-ROOTS.md) · [Simultaneous two-endpoint averaging](TWO-ENDED-COMPLETION-WORDS.md)

On the right take one balanced root with $D^{n/2} e^{-o(n)}$ genuine completions. Choose a compatible label at each of its right patterns. All the completions at such a pattern have identical $(J,X)$, so all survive its choice. The conditional decoder bounds the right count per label by $D^{n/2} T^{-n} e^{o(n)}$, since all information from $U$ resides on this half. With at most $T^n e^{o(n)}$ eligible labels, at least $T^n e^{-o(n)}$ of them attain this restricted count on the exponential scale. [Fixed-root count](SHARED-FOURTH-WORDS.md) · [Conditional decoder](TWO-ENDED-COMPLETION-WORDS.md)

Create the second right role by swapping raw 1 with raw 2 on a total of $n/250$ strong right body sites. Choose equal numbers in the two classes in each phase, uniformly without replacement, and match within the phase. The exchanged fraction within each raw class is $(1/500)/(15/224)$ up to bounded length corrections. Every rich label marks fraction $151/156000+O(1/n)$ of raw 1 and marks no raw 2. At every draw the probability of choosing an unmarked site, conditional on earlier successes, exceeds $0.9989$ for large $n$. Some single swap permutation consequently fixes at least $[T(0.9989)^{1/250}]^n e^{-o(n)}$ rich label strings. Permute the right candidate roles by the same permutation. The $n/250$ changes are all distinguishing, and the pair's $\Psi$ is below $0.000002+o(1)$.

Use short right headers to keep the labels consistent across the two roles. Realize the rational law $P_4 P(U\mid J)$ in one header. Permuting two positions with the same $(X,U)$ and different $J$ gives the other quartet header, with the identical raw root and observation header but different ordered pattern header. The replay checks the existence of such a cell. The sampler's coverage tests can prescribe this fixed header at constant-length cost, by the conditional type count on the remaining positions. The body permutation fixes the header. For each fixed rich label, assign it to the corresponding patterns of the permuted role. Within that role the pattern map is injective, and across the roles the pattern headers are distinct. Complete unused pattern choices arbitrarily among compatible labels. Lengths can be synchronized by repeating candidate codes at a common multiple and using divisible type sizes. Extra bounded headers may be equalized by repetitions of the rational header types.

Within each whole-word role take the product of its left and right codes. Words in the same role are separated in any half where they differ. Different roles are separated on the left. For every surviving left root, every fixed rich label now supplies $(D/T)^n e^{-o(n)}$ actual whole-word completions, under one label assignment. The full right-label set is common to the two endpoint roles before the sign lists are applied. For each label the two-ended prediction estimate removes an exponentially small fraction of the original regular graph's edges. Averaging over these labels, edges losing at least half of them are also exponentially rare. Discard them, then peel vertices below one quarter of the remaining edge count divided by the original population per side. Each side retains population base at least $1.10617434$, degree base at least $1.06200326$, and shared surviving-label base at least $1.00928311$. The total distinguishing fraction is $174253/4032000<1/20$, with the claimed positive fractions in both windows. This verifies the local tests on actual completions. The displayed graph supplies one right partner word and one right partner profile per center. Cutoff-scale abundance, the two diversity requirements, and a full bulk count for the chosen patterns remain open together.

There is now a code with exponentially many distinct partner profiles per center and paths of nine roots sharing actual retained labels. It exceeds the cutoff's strong-profile packing requirement. The stronger condition involving heavily occupied complete right boxes remains open. [Nine completion words sharing retained labels](COMPLETION-LABEL-PATHS.md)

## Verification

Run the exact replay from the research package.

    python3 -I disjoint-boxes/shared_completion_labels.py

It reconstructs the marker channel, bounds the trigonometric root, certifies the handles, all exceptional population bases, and both affinity costs using rational intervals. It checks the seven dictionaries against all 815 states, source frequencies, swap cost, opposite signs and candidate density. Lean checks the finite handle inequality, shared-label identity, incidence lower bound, affinity estimate and symmetric bin summation. The asymptotic constructions and the population argument above use these finite estimates. [Exact replay](disjoint-boxes/shared_completion_labels.py) · [Certified values](disjoint-boxes/shared-completion-labels-replay.json) · [Lean source](disjoint-boxes/SharedCompletionLabels.lean) · [Compiler receipt](shared-completion-labels-verification.json)
