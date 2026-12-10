# Seven-coordinate rotations in full-rate path codes

Let $F$ be a balanced code of length $n=7d$ that separates words on every path obtained by cutting one edge of $C_7$. The raw growth base of a full-rate sequence is $A=4^{4/7}3^{3/7}$. Write $\theta=\vartheta(C_7)$, $c=\Theta(C_7)$ and $Q= C_7^{\boxtimes n}[F]$. One can require full path rate while preserving an ordinary-independent subset of growth base $c$. [Cut-edge construction](ONE-EDGE-REPAIR.md) · [Upstream target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1)

**At full path rate almost every word has more than $1.13^n$ ordinary-confusable partners, each with disjoint complete seven-letter rotations covering more than one tenth of the coordinates.** The exceptional population has upper growth base at most $3.53457569$, strictly below $A=3.53602086\ldots$. A single grouping of the coordinates exposes a positive density of complete rotations for exponentially many partners of almost every word. The grouping may bring distant coordinates together.

This supplies actual joint patterns on which vector tests can gain. There is a cost to activating such tests on other pairs. In particular, an arbitrary whole-word Gram matrix averaged over the independent cycle symmetries of the individual coordinates cannot improve any one of the ordinary correlations. The strict capacity gap remains open.

## Exactly how many rotations a pair contains

For an ordinary-confusable pair $(x,y)$ let $p_e$ count $e\to e+1$, $m_e$ count $e+1\to e$, and $l_e$ count $e\to e$, modulo seven. Comparing the two equal letter counts gives $p_e-m_e=w$ independent of $e$. Put
$$
 t=\min_e(p_e+m_e)=\min_e p_e+\min_e m_e .
$$
A rotation packet consists of seven coordinates on which $x$ uses every letter and $y$ adds one to every letter, or subtracts one from every letter. There are exactly $\prod_e p_e+\prod_e m_e$ such coordinate subsets. The maximum number of disjoint packets is $t$. Take $\min p_e$ disjoint forward packets by matching occurrences across the seven edge lists, and $\min m_e$ backward packets from the separate reverse lists. Every packet uses every edge once, proving optimality. An all-cut path code requires $t\ge1$ for every distinct ordinary-confusable pair.

There is a complete decomposition of the pair into $d$ permutations on transversals of the raw letters. After taking the $t$ rotations, each edge has the same residual multiplicity in both directions, and some edge has residual multiplicity zero. The remaining multigraph lies on a path and has maximum degree at most $d-t$. Give parallel edges distinct colors, moving down the path and avoiding colors just used at the preceding edge. Each color class consists of disjoint adjacent transpositions. Fill its other positions with fixed points. These layers reproduce exactly the residual loop counts as well. This is an explicit decomposition of the integer transition table. [Birkhoff–von Neumann decomposition](https://theory.stanford.edu/~jvondrak/MATH233A-2018/Math233-lec15.pdf)

At $n=7$, an ordinary neighbor of a balanced permutation differs by a matching of adjacent transpositions or a full rotation. Consequently $Q$ is a disjoint union of induced subgraphs of the 720 seven-element rotation orbits. Write $m$ for the number of complete orbits in $F$ and $a$ for the sum of the independence numbers on the partial orbits. Then
$$
 \alpha(Q)=a+3m,\qquad \vartheta(Q)=a+m\theta,\qquad \Theta(Q)=a+mc.
$$
Each partial orbit is a disjoint union of paths and has a clique partition of size equal to its independence number. In a product, such a graph contributes this exact multiplicative factor to independence, by that partition and a matching independent set. Expanding powers over the disjoint components now gives the last formula by the binomial theorem and the definition of $c$. Equivalently, take upper bounds $\alpha(C_7^{\boxtimes j})\le c^j$ and lower bounds $\alpha(C_7^{\boxtimes j})\ge C_\epsilon(c-\epsilon)^j$ with $C_\epsilon>0$ independent of $j$. [Lovász's theta function](https://doi.org/10.1109/TIT.1979.1055985)

## Controlling pairs that rarely cross one edge

Put $\beta=1/(2\cos(\pi/7))$ and use the ordinary one-site Gram matrix $K=I+\beta\operatorname{Adj}(C_7)$. Write $K(x,y)$ for its tensor-power entry, equal to $\beta^{h(x,y)}$ for a confusable pair of Hamming distance $h$ and zero otherwise. Its constant handle gives
$$
 \sum_{x,y\in U}K(x,y)\ge |U|^2/\theta^n
$$
for every $U\subseteq F$.

Cut $60$ and define a path Gram matrix with diagonal one and six successive off-diagonal entries $\beta,\beta,\beta s,\beta s,\beta,\beta$, where
$$
 s^2={1-2\beta^2\over 2\beta^2(1-\beta^2)},\qquad s=0.94919379\ldots .
$$
All other entries vanish. To see positivity, let $W$ be its weighted path adjacency matrix. A positive symmetric vector satisfying $Wv=v$ has first four entries $\beta,1,(1-\beta^2)/\beta,2s(1-\beta^2)$. The defining equation for $s$ verifies the row next to the center. One explicit Gram representation puts component $\sqrt{W_{ij}v_j/v_i}$ on edge $ij$ at vertex $i$. The squared norms are one and adjacent inner products are $W_{ij}$.

Fix a set $S$ of $r$ positions where a pair traverses the cut edge, in either direction. Off $S$ require that the pair is path-confusable. For each assignment $a\in\{0,6\}^S$, the outside words of the fiber $U_a$ form a path code. Their path tensor vectors are orthonormal, so their sum has norm $\sqrt{|U_a|}$. The outside sum of path Gram entries across $U_a$ and the opposite fiber $U_{\bar a}$ is at most $\sqrt{|U_a||U_{\bar a}|}$. Zeros of the Gram matrix discard all pairs separated outside $S$. Summing over $a$ costs at most the number of words of $U$ taking endpoints on $S$.

Returning to $K(x,y)$ costs $\beta^r$ on $S$ and at most $s^{-2n/7}$ elsewhere. Only changes incident to the central letter 3 pay $s^{-1}$, and their number is at most the total number of 3s in the two words. Summing over $S$ uses the fact that each balanced word takes the two cut endpoints exactly $2n/7$ times. Thus for any of the seven cuts $e$ and any $U\subseteq F$,
$$
 \sum_{x,y\in U:\,p_e+m_e=r}K(x,y)
 \le |U|\,s^{-2n/7}{2n/7\choose r}\beta^r .
$$
Here and below the counts in the sum may be restricted to ordinary-confusable pairs since other pairs have zero weight.

Set $\delta=1/70$. For $r\le\delta n$ the upper exponential base of the sum over $r$, after dividing by $|U|$, is at most
$$
 B=s^{-2/7}\exp\!\left[{2\over7}h(7\delta/2)\right]\beta^\delta
    =1.06524424\ldots < A/\theta=1.06581541\ldots ,
$$
where $h$ is binary entropy in nats. The binomial entropy bound is increasing up to $r/(2n/7)=\beta/(1+\beta)$, above the chosen endpoint $1/20$. The seven cuts and the sum over integer $r$ cost only a polynomial.

Let $U$ consist of the words having at most $1.13^n$ neighbors in $F$ with $t>n/70$. Every such neighbor differs in more than $n/10$ positions. Its ordinary Gram weight is at most $\beta^{n/10}$. Applying the handle lower bound inside $U$ and using the preceding estimate for all other pairs gives
$$
 |U|\le \theta^n\left(7(n+1) B^n+(1.13\,\beta^{1/10})^n\right).
$$
The two resulting growth bases are $3.53412591\ldots$ and $3.53457568\ldots$. The same argument works with any partner base strictly below $(A/\theta)\beta^{-1/10}=1.13046202\ldots$. This proves the claimed exceptional bound.

## One grouping shared by the code

For every pair with $t>n/70$ a uniform seven-coordinate sample is a rotation packet with probability at least
$$
 {\prod p_e+\prod m_e\over {n\choose7}}
 \ge {7!\over 64\cdot70^7}=\eta={9\over941192000000}.
$$
Indeed, the two minimum directed counts have sum $t$, and their seventh powers have sum at least $t^7/64$. A uniform random permutation followed by partitioning into consecutive groups of seven therefore exposes an expected $\eta n/7$ packets or more. A transposition changes this count by at most two. In the permutation exposure martingale the choices for the next image can be coupled by a transposition. Azuma–Hoeffding bounds the probability of exposing fewer than $\eta n/14$ packets by $\exp(-\eta^2n/1568)$. [Permutation bounded differences](https://ora.ox.ac.uk/objects/uuid%3Af0f31220-6281-4c17-ab0f-80086aba1f53/download_file?safe_filename=Bowtell_2022_The_n-queens_problem.pdf&type_of_work=Thesis)

For each rich root the expected fraction of partners missed at this cutoff obeys the same bound. Markov's inequality and averaging give a single physical grouping for which, outside at most $2|F|\exp(-\eta^2n/1568)$ additional roots, more than half the rich partners expose at least $\eta n/14$ rotations. The constant is small and is used only for its strict positivity. This simultaneous conclusion requires no independence between different pairs. [Earlier consecutive-block result](ADAPTIVE-BLOCK-HANDLES.md)

## What a joint Gram test can gain

Within a seven-site block let $H$ make different diagonal rotation orbits orthogonal, using the ordinary one-cycle Gram on each orbit. This is a valid joint Gram matrix for the full ordinary block graph. It preserves diagonal entries and increases any common one-step rotation entry from $\beta^7$ to $\beta$, including every rotation packet. It drops the entries on the other distinct pairs. For a nonnegative mixture $(1-\lambda)K^{\otimes7}+\lambda H$, the ratios to the old entries are $1+\lambda(\beta^{-6}-1)$ on pure rotations and $1-\lambda$ on dropped pairs. The simultaneous grouping proves there are many gains, but its numerical lower bound alone does not pay for the losses.

A test may choose **any disjoint family of seven-coordinate sets** and keep the ordinary one-site factors on every unselected site. Fix $\lambda=17/20$ and $\epsilon=1/500$. Say that this choice detects a pair when at least $(1/70-\epsilon)n$ selected blocks undergo a common nonzero rotation and at most $\epsilon n$ selected blocks have mixed changes. Identical blocks cost nothing. The differences on all unselected coordinates are unrestricted. The ratio of the new Gram entry to the old on each detected pair is at least $L^n$, where
$$
 L=[1+\lambda(\beta^{-6}-1)]^{1/70-\epsilon}(1-\lambda)^\epsilon
   =1.03839874\ldots .
$$
Each rich pair individually admits a choice with more than $n/70$ pure blocks and zero mixed blocks, by taking its disjoint packets. The substantive issue is how many choices a code needs jointly.

For any $U\subseteq F$, the total ordinary Gram weight of ordered pairs in $U$ detected by one choice is at most $|U|\chi(Q)/L^n$. Indeed, all entries of the new Gram are nonnegative and every global color class is orthonormal. Its frame bound on $U$ is at most $\chi(Q)$, so its sum of entries is at most $|U|\chi(Q)$. A collection of $Y^n$ choices multiplies that bound by $Y^n$, even if the choices depend on $F$.

Take a full-rate sequence with $\chi(Q)^{1/n}\to A/c$. For **any** collection of at most $1.019^n$ choices, discard all partners detected by any choice. Almost every root still has more than $1.13^n$ of the rotation-rich partners above. To see this, apply the earlier exceptional-set argument with an additional term $\theta^n Y^n\chi(Q)/L^n$. Its upper growth base is at most $A(1.019)/(L c_0/\theta)<3.533658$ using $c_0=367^{1/5}$. The original exceptional bound still dominates.

Conversely, if some such sequence has collections of base $Y$ detecting a subexponential fraction or more of the total ordinary Gram weight (relative mass $\exp[-o(n)]$ along the sequence), then
$$
 c\le\theta Y/L .
$$
This follows from total weight at least $|F|^2/\theta^n$ and the single-choice inequality. A uniform construction with $Y<L$ would prove the strict gap. The lower obstruction for such collections is $L c_0/\theta=1.01968151\ldots$. The existence of a sufficiently small collection remains open.

## Symmetry of an unrestricted representation

There is an exact restriction on any attempt to avoid losses by averaging over raw symbol labels. Let $G$ be the Gram of an arbitrary whole-word orthonormal representation. Average it over independent translations and reflections in each of the $k$ coordinates. Its entries on confusable pairs are now real numbers $f(S)$ depending only on the set $S$ of changed sites. Fourier diagonalization gives the multiaffine polynomial
$$
 P(X)=\sum_{S\subseteq[k]}f(S)\prod_{i\in S}X_i,\qquad X_i=2\cos(2\pi j_i/7).
$$
Positive semidefiniteness is exactly nonnegativity on the corners of $[-1/\beta,2]^k$. Each corner is an actual frequency choice, and multiaffine interpolation gives nonnegativity in the entire rectangle. Also $P(0)=f(\varnothing)=1$. The interpolation formula therefore writes $P$ as a convex combination of products with each factor either $1+\beta X_i$ or $1-X_i/2$. For each corner its mixing weight is the corner value times the strictly positive interpolation weight of that corner at the origin. Since $1/2<\beta$, coefficient comparison gives
$$
 |f(S)|\le\beta^{|S|}\quad\hbox{for every }S .
$$
This holds even for one fully joint representation across all $n$ coordinates. A successful Gram improvement must retain information discarded by that symmetry average. The rotation grouping identifies concrete label correlations on which to test it.

The same calculation gives a counterexample to constructing a small detecting collection from pair transition counts alone. Draw $x$ uniformly and independently at each site, then let the change to $y$ be zero with probability $1/2$ and $\pm1$ with probability $1/4$ each. Conditional on the set of changes, this law is invariant under all the independent coordinate symmetries. For any nonnegative valid joint Gram $G$, the coefficient bound gives $\mathbb E[G(x,y)/K(x,y)]\le1$. Hence $Y^n$ such tests can achieve ratio at least $L^n$ on probability at most $(Y/L)^n$.

For $28\mid n$, condition on exactly $p_e=m_e=n/28$ and $l_e=n/14$ at every letter. This is the exact mean joint type and costs only a polynomial by the multinomial type bound. Both words are balanced and have $t=n/14$ disjoint packets covering half the coordinates. Even on this single type, every collection of base $Y<L$ detects an exponentially small fraction of its pairs. This is a statement about actual pairs, each of which passes every cut. Whether they can carry the required weight together inside an extremal code is the remaining issue.

## Revealing fixed raw positions and the unrestricted induced SDP

If the whole-word test may choose its representation and handle after seeing $F$, the least cost of a nonnegative cover by scores is exactly $\vartheta(Q)$. To combine a cover, write $W=\sum_j w_j$ and $a_x=\sum_j(w_j/W)|\langle h_j,u_{jx}\rangle|^2\ge1/W$. Use the unit handle $\bigoplus_j\sqrt{w_j/W}\,h_j$ and word vector $\bigoplus_j\sqrt{w_j/W}\langle h_j,u_{jx}\rangle u_{jx}/\sqrt{a_x}$. Nonconfusable vectors are orthogonal and the new squared overlap equals $a_x$. The reverse inequality uses one optimal representation and handle. An induced representation extends to all other raw words with fresh orthogonal vectors.

There is an exact alternative target using physical positions. Call a set $T$ of positions sufficient when every ordinary-confusable distinct pair in $F$ differs on $T$. Equivalently, disclosing $x_T$ repairs the cut edge. The least asymptotic fraction of positions sufficient on full-rate path codes is
$$
 \rho={\log(A/c)\over\log(7/c)}.
$$
Consequently the desired strict gap is equivalent to proving that this fraction exceeds $\log(A/\theta)/\log(7/\theta)=0.0853683857\ldots$ by a fixed amount. The lower inequality for $\rho$ follows already at length $n$. Each fixed prefix has an ordinary-independent suffix, so $|F|\le 7^{|T|}c^{n-|T|}$. The construction below attains this lower bound in rate.

The same full-rate sequence obeys the unconditional lower bound
$$
 \liminf\vartheta(Q)^{1/n}\ge
 {A\over(7/\theta)^{\rho}}=c^{1-\rho}\theta^\rho,\qquad
 \rho={\log(A/c)\over\log(7/c)}.
$$
In particular this lower bound for the **induced SDP** exceeds $3.26421999$ using only the checked 367-word ordinary seed. It is strictly above $c$ if $c<\theta$. It does not give a new ordinary capacity lower bound. [Five-site code](https://arxiv.org/abs/1808.07438) · [Current bounds on ordinary capacity](https://teorth.github.io/optimizationproblems/constants/9a.html)

In the [compound checksum proof](ONE-EDGE-REPAIR.md), use a balanced prefix of length $r$ and a separately balanced suffix of length $m-r$ in each raw $m$-block. Keep the public coloring tag. Choose $r/m\to\rho$ with both lengths divisible by seven. One further receiver reads the raw prefix without error and the suffix through the ordinary cycle, ignoring the tag. All receiver graphs remain transitive on this product of two type classes and the tag alphabet. The new receiver has an independent set of growth $7^\rho c^{1-\rho}=A$ by using every balanced prefix and a balanced ordinary suffix code. Each of the seven paths independently codes both segments at its balanced base $A$. The tagged ordinary receiver uses the usual tags and the product of two balanced ordinary codes. Each has the required independent-set base $A$. [Compound channel construction](https://doi.org/10.1016/0097-3165(94)90108-2)

The common checksum record has growth $A$ and injective raw projection. The set $T$ consisting of these same $r$ designated positions in every raw block suffices for all pairs, proving attainability. The public tags also give the optimal unrestricted color exponent. Pair each word $x$ with $x_T$ in a complementary-cycle channel. For an ordinary-confusable distinct pair, some position of $T$ changes to an ordinary neighbor, which the complement distinguishes. This gives an independent set of size $|F|$ in $Q\boxtimes\overline{C_7}^{\boxtimes |T|}$. Multiplicativity of theta and $\vartheta(\overline{C_7})=7/\theta$ give the asserted SDP lower bound. The extra random map for the earlier flat clique and block-test loads can be kept because the separately balanced raw alphabet still has base seven and the same full-alphabet upper estimates apply. The numerical floor uses $\rho$ at $c_0=367^{1/5}\le c$, which only increases the required side fraction. [Relative independence via complementary graphs](https://arxiv.org/abs/2307.06155)

The equality case also constrains different suffix codes. Write $F_a$ for the ordinary-independent suffixes above prefix $a$ and $v_a=\sum_{z\in F_a}u_z$ for their canonical vector sum. Then $\|v_a\|^2=|F_a|\le c^{n-|T|}$. Take a uniform prefix $a$ and obtain $b$ by independent steps with transition matrix $K/(7/\theta)$ on each revealed position. The expected normalized inner product is
$$
 \mathbb E\frac{\langle v_a,v_b\rangle}{c^{n-|T|}}
 = \frac{\sum_{x,y\in F}K(x,y)}
 {7^{|T|}(7/\theta)^{|T|}c^{n-|T|}} .
$$
If $c=\theta$, the handle lower bound and the tight prefix-size inequality make this expectation at least $\exp[-o(n)]$ along the constructed sequence. Each summand is between zero and one. Thus even after exponentially unlikely prefix types are removed, some pairs of typical distinct prefixes have two suffix codes of size $c^{n-|T|}\exp[-o(n)]$ and normalized vector overlap at least $\exp[-o(n)]$. A uniform exponential loss for this joint overlap under the seven path constraints would prove the strict gap.

These suffix codes must also have many rotation-rich cross pairs. Removing the full-word pairs with $t\le n/70$ costs an exponentially small fraction of their **total** weighted mass, by the sparse estimate. For a typical noisy prefix, the count on any one undirected edge per full physical site approaches $\rho\,2\beta/[7(7/\theta)]=0.00641540\ldots$ at $c=\theta$. The prefix and suffix are separately balanced. With a sufficiently small fixed tolerance, the remaining pairs therefore have more than $3n/400$ disjoint complete rotations in the suffix itself. The preceding averaging argument gives two typical prefix fibers with at least $c^{n-|T|}\beta^{-21n/400}\exp[-o(n)]$ such ordered suffix pairs. The extra factor has growth base $1.03139812\ldots$ per full site.

A single pair of large suffix codes can already realize a large overlap. For balanced ordinary codes $C,D$ of length $7d$, randomly permute the coordinates of $D$. For any fixed $x\in C,y\in D$, the permuted $y$ is uniform on the balanced type. Under the ordinary row distribution $K(x,\cdot)/(7/\theta)^{7d}$, take exactly $k$ forward and $k$ backward changes at each letter with $k$ the nearest integer to $d\beta/(7/\theta)$. The remaining positions stay fixed. This exact conditional type has polynomially small or larger row probability by the multinomial formula and has balanced output. It contains $2k$ disjoint rotations. Dividing its unnormalized row mass by the balanced type size shows that some permutation gives total weight on these pairs at least $|C||D|\theta^{-7d}\exp[-o(d)]$. At $c=\theta$ this meets the overlap exponent for two near-capacity suffix codes. An argument using the prefix fibers must exploit their simultaneous path constraints.

## Verification

Conditioning all prefix fibers on a single cut-path observation forces short alternating cycles between different ordinary suffix codebooks. The equality case requires these cycles across exponentially many pairs of labels. A construction in the same analysis attains the partner counts at one chosen message. [Short cycles and complete rectangles](PREFIX-PATH-CELLS.md)

The exact replay reconstructs all 13,180 balanced transition tables for $d=1,2,3,4$, enumerates the permutation case and checks the finite slice bound on all 23,137 ordered pairs of two explicit codes. It also checks a grouping by predicted differences against 2,649 sign words with up to two mistakes. Rational intervals certify the spectral and entropy comparisons. Lean verifies the finite flow, packing, cross-mass, slice, exceptional-size, Gram-test and prefix-fiber statements. The asymptotic estimates and the compound construction are proved in the text. [Exact replay](disjoint-boxes/rotation_packets.py) · [Replay output](disjoint-boxes/rotation-packets-replay.json) · [Lean lemmas](disjoint-boxes/RotationPackets.lean) · [Guard receipt](rotation-packets-verification.json)
