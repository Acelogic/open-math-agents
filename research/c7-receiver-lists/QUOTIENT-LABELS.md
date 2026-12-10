# Fixed five-input, two-symbol summaries cannot meet the 33-check target

Consider a zero-error seven-cycle encoder at the submitted $53t$ raw, $33t$ check dimensions. Choose $q$ disjoint five-letter raw blocks. Replace each by any fixed function of its five letters with at most 49 possible values. The functions can differ across blocks. The final encoder may use any joint function of all labels and all $53t-5q$ remaining raw symbols.

**Every such encoder satisfies $6q<29t$.** At scale one, at most four disjoint blocks can be compressed this way. In particular, replacing each of ten blocks by two symbols and keeping the full tail cannot work at any scale, even with nonlinear, unevenly sized label classes. The unrestricted collision theorem remains open. The proof uses the published bound $\alpha(C_7^{\boxtimes5})\le392$, small-graph classifications, and exact rational certificates. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544) · [Five-site independence bound](https://charlesponeill.com/maths-releases/seven-cycle-five/) · [Runnable certificate checker](disjoint-boxes/quotient_spectrum.py)

For **every unrestricted 53-to-33 encoder**, at least 1,906,884 of the 2,869,685 choices of five input positions would each require 50 or more distinct responses to the other 48 inputs. A response here is the whole function of the remaining inputs after fixing the five letters. [Counting the choices of five inputs](#how-many-five-site-choices-are-hard-for-an-unrestricted-encoder)

## The graph on one block's labels

Let $V_i$ denote the nonempty five-letter fiber of label $i$. Each $V_i$ is independent. Otherwise two distinct nearby words of the same label could be substituted with all other inputs fixed, giving exactly the same check word. Form a simple graph $H$ on the used labels. Join $i$ and $j$ if there is **no** nearby raw pair across $V_i,V_j$. Thus a clique of $H$ gives an independent union of raw fibers. A stable set of $H$ gives labels for which every pair has nearby representatives.

Write $A(H)$ for the maximum of $\sum_i x_i$ over nonnegative vertex weights satisfying $\sum_{i\in C}x_i\le1$ on every clique. Its linear programming dual covers each vertex to weight at least one using nonnegative weights on cliques. The actual raw fiber sizes make $x_i=|V_i|/392$ feasible, so

$$A(H)\ge 7^5/392=343/8.$$

Take an optimal weight vector. Keep its $\ell$ entries equal to one and the $m$ entries strictly between zero and one, deleting entries of weight zero. The unit vertices are isolated in this induced graph, since every edge has weight sum at most one. Let $J$ be the graph induced by the $m$ interior entries. Then $A(H)=\ell+A(J)$. Any better weights on $J$ would extend by ones and zeros to improve $H$.

Every vertex of $J$ is covered to weight exactly one by an optimal dual solution, by complementary slackness. Every clique of positive dual weight has at least two vertices, since each singleton has primal weight strictly below one. Summing the vertex cover equations yields $m\ge2A(J)$. In particular $m\le2(|H|-A(H))$. There are at most ten interior vertices when $|H|\le48$, and at most twelve when $|H|\le49$.

## Applying the small chromatic-gap classification

Use $\kappa(J)$ for the ordinary minimum number of cliques needed to cover $J$, and $\alpha(J)$ for its stability number. Gyárfás, Sebő and Trotignon prove that every graph on at most nine vertices has $\kappa-\alpha\le1$. On ten vertices the unique graph attaining gap two is the disjoint union of two five-cycles. The first graph with gap three has 13 vertices. On two five-cycles, $\alpha=4$ and $A=5$, since weight one half on every vertex and weight one half on every edge give matching primal and dual solutions. Since $A(J)\le\kappa(J)$, this gives

$$A(J)-\alpha(J)\le1\quad(m\le10),\qquad A(J)-\alpha(J)\le2\quad(m\le12).$$

The unit vertices extend every stable set of $J$. Since $A(H)\ge42.875$, at least 42 labels have pairwise nearby representatives whenever $|H|\le48$, and at least 41 do when $|H|\le49$. [Gyárfás, Sebő and Trotignon, Theorems 5.2 and 5.4](https://arxiv.org/abs/1108.3444)

Suppose the maximum number of mutually confusable labels is 41. Then $A(H)\le43$ and $m$ must be 11 or 12. If $m=11$, the bound $\ell+m/2\ge42.875$ forces $\ell\ge38$, while if $m=12$ it forces $\ell\ge37$. In both cases $\ell+m=49$, so the deleted set is empty and these 38 or 37 unit vertices are isolated in the whole graph. On the remaining $m$ fibers the actual weights $|V_i|/392$ are feasible on $J$. Their total raw size is at most $392(43-\ell)$. Hence

$$\sum_{i\ {\rm isolated}}\bigl(392-|V_i|\bigr)\le43\cdot392-7^5=49.$$

At most 24 isolated fibers can have size at most 390, and at most one can have size at most 367. This gives at least 13 disjoint codes with 391 or more words and at least 36 with 368 or more. If $\alpha_5\le390$ then $|V_i|/390$ makes the fractional packing exceed 43 outright, so at least 42 mutually confusable labels always exist.

In a 391-word fiber, fix any of its five coordinates. For each of the seven adjacent pairs of letters, keep the words with that coordinate in the pair and project away the coordinate. The result is a four-site independent code. Each word is retained twice across the seven pairs. Against the published upper bound $\alpha_4\le112$, the seven sizes have total deficit $7\cdot112-2\cdot391=2$. At least five pairs in **every coordinate** give 112-word four-site codes. At 392 words, every one of the seven pairs does. [Finite upper bounds](https://charlesponeill.com/maths-releases/seven-cycle-five/)

## Counting the blocks using only nearby representatives

Let $h$ count the blocks on which a largest set of mutually confusable labels has size exactly 41. Retain 41 choices on those blocks and 42 on the rest. Whenever two tails are near, every pair of retained records has nearby raw representatives, by making the choices separately on each physical block. For a zero-error encoder the full $3t$-letter tail and $33t$ check word must therefore distinguish all retained records. They form an independent code of size at least $343^t42^{10t-h}41^h$ on $36t$ sites. Thus

$$343^t42^{10t-h}41^h\le\theta^{36t}.$$

The rational upper bound $\theta<33176673/10^7$ verifies $343^{10}42^{83}41^{17}>\theta^{360}$. If $10h\le17t$, raise the record bound to the tenth power and use $41/42<1$ to obtain a contradiction. Lean checks the counting implication, its application to raw records, and the deduction of 13 large fibers from the total deficit. The chromatic-gap classification and the five-site bound enter through the cited papers. [Formal statements](disjoint-boxes/QuotientLabels.lean) · [Lean receipt](quotient-labels-verification.json) · [Exact replay](disjoint-boxes/quotient-labels-replay.json)

## What the fiber sizes alone permit

There is an abstract 49-label graph with raw sizes summing to $7^5$, every clique having total size at most 391, and largest stable set 41. Take 37 isolated labels of size 391. On the remaining 12 labels of size 195, use the circulant graph on $\mathbb Z_{13}$ with steps $\pm1,\pm5$ and delete vertex zero. The replay verifies that this graph is triangle-free and has stability number four. The model shows why the 391 case requires more information about actual five-letter words. Realizing these fibers as a partition of $\mathbb Z_7^5$ is open. [Executable checks](disjoint-boxes/quotient_labels.py)

## The remaining 11- and 12-vertex graphs

Among optimal packing vectors on $H$, choose one minimizing the number of strictly fractional coordinates. The edge relaxation on its interior graph $J$ keeps the inequalities $0\le x_i\le1$ and $x_i+x_j\le1$ on edges. Its extreme points have entries $0,1/2,1$. Indeed, on each connected component of tight edges among fractional coordinates, the values alternate between $a$ and $1-a$. An odd cycle forces $a=1/2$. A bipartite component allows a small perturbation of opposite signs on its two sides in both directions, contrary to extremality.

The all-halves vector is the unique optimal extreme point of the edge relaxation on $J$. To see this, take an optimal extreme point and call its unit and zero vertex sets $O,Z$. Every neighbor of $O$ belongs to $Z$. There is a matching from $Z$ into $O$ covering $Z$. Otherwise Hall's theorem gives a subset of $Z$ with fewer neighbors in $O$. Increasing its coordinates slightly and decreasing those neighbors by the same amount improves the edge objective. The matching gives $\sum_{i\in O\cup Z}x_i\le|O|$ for every feasible clique packing. Setting all of $O$ to one and all of $Z$ to zero, and keeping the other coordinates, preserves feasibility for every clique. If $O\cup Z$ were nonempty this would give an optimum on $H$ with fewer strictly fractional entries.

Every other extreme point therefore has sum at most $m/2-1/2$. If $J$ contains a triangle, its three entries in a feasible clique packing have sum at most one. In any convex combination of edge extreme points representing that packing, the all-halves point can thus have coefficient at most $2/3$. It follows that $A(J)\le m/2-1/6$. In the 12-vertex case $A(J)\ge343/8-37=47/8>6-1/6$, so $J$ must be triangle-free. Its independence number is at most four.

In the 11-vertex case $\alpha(J)\le3$ and $A(J)\ge39/8$. Since $R(3,4)=9$, the graph contains a triangle. Deleting it leaves an eight-vertex graph with independence number at most three and $A\ge31/8$. The following exact finite check rules out this case.

1. In any graph of independence number at most three, the neighbors of a triangle vertex outside the triangle must meet every independent triple outside it. Delete edges from that vertex to retain a minimal set meeting all those triples. This only increases the fractional packing number. It suffices to extend each base graph by a triangle using multisets of three minimal such neighbor sets.
2. Starting from every five-vertex graph of independence number at most three gives 199 minimal eight-vertex extensions. Each has a fractional clique cover of cost strictly below $31/8$. This proves the eight-vertex base for the 11-vertex case must itself be triangle-free.
3. McKay's complete catalogue contains three triangle-free eight-vertex graphs with independence number at most three. Their 1,575 minimal triangle extensions all have a fractional clique cover of cost strictly below $39/8$. This contradicts the required size of the 11-vertex packing. The replay proves 1,676 of the 1,774 cover inequalities by searching for integer covers and verifies explicit rational covers for the remaining 98. [McKay's Ramsey catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Exact certificates](disjoint-boxes/quotient-spectrum-certificates.json)

## A strict increase in complementary Lovász theta

Write $G_b=C_7^{\boxtimes b}$ and $Q=\overline H$. The actual raw labeling is a graph homomorphism $G_5\to Q$. Adjacent raw words have different labels, and the two words themselves witness adjacency of their labels in $Q$. Monotonicity of complementary theta and vertex transitivity of $G_5$ give $\vartheta(H)\ge(7/\theta)^5>41.8144$. When the graph has 42 mutually confusable labels we already have $\vartheta(H)\ge42$.

In the remaining case $H$ is a disjoint union of 37 isolated vertices and a triangle-free 12-vertex graph $J$ with independence number at most four. McKay catalogues exactly twelve such graphs. For eleven, an explicit positive definite rational matrix $X$ with zero entries on edges satisfies $\langle{\bf1}{\bf1}^{T},X\rangle/\operatorname{tr}X>48429/10000$. Hence $\vartheta(J)>4.8429$. For the twelfth graph a symmetric rational matrix $B$ equals one on the diagonal and all nonedges, and $(481/100)I-B$ is positive definite. It gives $\vartheta(J)<4.81$. All positivity tests use integer leading principal minors. The graph with this upper certificate cannot come from the raw labeling, because additivity on disjoint unions would give $\vartheta(H)<41.81$. Consequently every actual fixed summary on at most 49 labels satisfies

$$\vartheta(\overline Q)>37+48429/10000=418429/10000.$$

The replay includes the original graph6 entries and SHA-256 digests of both McKay catalogue files. The minimum certified lower objective among the eleven matrices is $242147779/50000072$. [McKay's 12-vertex catalogue](https://users.cecs.anu.edu.au/~bdm/data/r35_12.g6) · [Exact replay](disjoint-boxes/quotient-spectrum-replay.json) · [Lovász's theta bound](https://doi.org/10.1109/TIT.1979.1055985)

## Returning to the 53-to-33 map

Let $d=53t-5q$ and $Q_i$ be the confusability graph on each block's labels. Any zero-error decoder produces a graph homomorphism

$$Q_1\boxtimes\cdots\boxtimes Q_q\boxtimes G_d\longrightarrow\overline{G_{33t}}.$$

For any two adjacent records, nearby raw representatives can be chosen in every physical block, independently. Since the records are distinct, so are the inputs. Their check words must be distinct and nonadjacent. Complementary theta is monotone for this homomorphism and multiplicative on the strong product, using multiplicativity of theta on the disjunctive product. With $S=418429/10000$, this gives

$$S^q(7/\theta)^d\le\theta^{33t},\qquad
[S(\theta/7)^5]^q\le[\theta^{86}/7^{53}]^t.$$

Here $S(\theta/7)^5>1$ and $S^{29}7^{173}>\theta^{371}$. Equivalently the 29th power of the left base exceeds the sixth power of the right base. This proves $6q<29t$. Lean checks this last implication from the stated product bound. The finite classifier replays separately in Python's standard library. [Theta multiplicativity, Theorem 6](https://repository.tudelft.nl/file/File_ba4189b6-875a-4d93-839e-7e4374fabb68) · [Lean theorem](disjoint-boxes/QuotientLabels.lean) · [Lean verification](quotient-labels-verification.json)

## How many five-site choices are hard for an unrestricted encoder

Start with any proposed zero-error encoder $F$ at the original dimensions, regardless of how it computes. For five input positions $B$ and each assignment $u$ to those positions, form the **response function** $z\mapsto F(u,z)$, where $z$ runs through all settings of the other input positions. Write $R(B)$ for the number of distinct functions obtained. A fixed summary on at most 49 labels suffices on $B$ exactly when $R(B)\le49$. In one direction, assignments sharing a label have identical responses. In the other direction, the response function itself is a label.

On disjoint sets with $R(B)\le49$, these summaries can all be used at once. Choose a representative for each label on each block. Replace the blocks one at a time by their representatives. Each replacement preserves the output for every setting of the other inputs, including settings with earlier replacements. The final decoder can therefore evaluate $F$ on representatives and the raw tail.

The family of five-sets with $R(B)\le49$ has matching number at most $m=\lfloor(29t-1)/6\rfloor$. Frankl's matching theorem bounds the size of such a family by $\binom n5-\binom{n-m}5$ when $n\ge9m+5$. Here $9m+5\le 261t/6+5\le53t$ for every positive scale. Thus **at least $\binom{53t-m}5$ choices satisfy $R(B)\ge50$**. At scale one this is $\binom{49}5=1{,}906{,}884$ choices, about $66.45\%$ of all five-sets. As $t$ tends to infinity the guaranteed proportion tends to $(289/318)^5$, about $61.99\%$. Different response functions can differ on different settings of the other inputs. [Frankl, *Improved bounds for Erdős’ Matching Conjecture*](https://doi.org/10.1016/j.jcta.2013.01.008)

The response-count test has a concrete limit. Choose 53 distinct points $(a,b,c)$ over $\mathbb F_7$ including $(0,0,0),(1,0,0),(0,1,0),(1,1,0)$. Give each raw symbol a column $(1,a,b,c,a^2,b^2,c^2)$ and use the linear combination of columns as seven checks, padded to 33. Any three columns are linearly independent. A nontrivial affine combination of two distinct points fails the square-coordinate identity in any coordinate where the points differ. Every five-set therefore has at least $7^3=343$ responses. Yet the first and fourth corner columns sum to the second and third, so the distinct nearby messages differing by $(1,-1,-1,1)$ there have identical checks. The replay checks all affine lines on the selected columns and evaluates both original messages. [Collision replay](disjoint-boxes/quotient-spectrum-replay.json)

## How much side information the block maps need

Keep the ten five-site groups per scale and allow the untouched $3t$ raw letters to select the local partitions used on every group. The decoder still sees the full tail. Suppose $K$ distinct tuples of partitions occur as the tail varies. Some tuple is used on a set $T$ of at least $7^{3t}/K$ tail words. Over $T$ all five-input maps are fixed, up to relabeling their outputs. The record homomorphism therefore holds with the induced tail graph $G_{3t}[T]$ in place of $G_{3t}$.

For any graph $P$, its diagonal is independent in $P\boxtimes\overline P$, so $|P|\le\vartheta(P)\vartheta(\overline P)$. The induced tail graph has theta at most $\theta^{3t}$, which gives $\vartheta(\overline{G_{3t}[T]})\ge |T|/\theta^{3t}$. Applying the record bound yields

$$K\ge G^t,\qquad G=\frac{343S^{10}}{\theta^{36}}>\frac{10035285}{10000000},\qquad K^{197}>2^t.$$

Thus a single yes-or-no hint cannot select enough local maps once $t\ge197$. This also gives a test for any unrestricted encoder. Fix the groups and, for each tail, form the canonical response partition on each group with respect to the other groups. Either some partition has more than 49 classes, or the number of distinct tuples of partitions across the tails satisfies the displayed bound. [Lean implication from the induced-tail bound](disjoint-boxes/QuotientLabels.lean) · [Exact constants](disjoint-boxes/quotient-spectrum-replay.json)

There is a stronger conclusion when the encoder obtains its hint by querying actual raw letters. Allow it to select the next position from earlier answers, and to choose the grouping and local maps after its queries. At any reachable leaf with $a$ distinct queried positions, fixing the answers leaves every other raw letter free. Let $b\le a$ be the number of five-site groups meeting a queried position. Give the decoder all the remaining letters of those $b$ groups. The $10t-b$ intact groups still have fixed quotients, and there are $53t-a-5(10t-b)$ other free raw letters. With $B=S(\theta/7)^5>1$ the same product bound gives

$$G^t\le (7/\theta)^a B^b\le (S(\theta/7)^4)^a.$$

The exact arithmetic gives $G^{213}>S(\theta/7)^4$. Consequently **every reachable leaf needs $213a>t$**. If all queried positions belong to the eventual raw tail, $b=0$ and $G^{212}>7/\theta$ gives **$212a>t$**. These statements allow arbitrary computation after the queries. They apply when the block maps have been fixed by the time the queries finish.
