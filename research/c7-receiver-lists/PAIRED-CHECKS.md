# How many differences must a pair of seven-cycle checks separate?

At the submitted dimensions, choose any disjoint pairs among the $33t$ output checks of a zero-error encoder on $53t$ raw letters. Assign every distinct confusable raw pair to a block that separates it, allowing the unpaired checks as blocks too. A two-check block can separate in 20 ways, counting a difference vector and its negative together. If $q$ blocks use **at most eleven** of these differences, then **$12q<t$**. For $t\le12$, every choice of two checks must exhibit at least twelve different differences on pairs for which all the other checks are near. This follows by assigning pairs to other checks first. These conditions on a hypothetical encoder leave the unrestricted collision theorem open. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544)

## The complete two-site calculation

Let $P=C_7\boxtimes C_7$ on $\mathbb F_7^2$. Its four undirected nonzero confusable differences have representatives $(0,1),(1,-1),(1,0),(1,1)$. Write $G_S$ for the graph obtained by making any subset $S$ of the remaining 20 differences confusable at every translate. A difference here includes its magnitude, so $(2,2)$ and $(3,3)$ specify different classes. Put $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$.

Of all $2^{20}=1,048,576$ choices, exactly **3,639** have $\vartheta(G_S)=\theta^2$. All other choices strictly decrease the Lovász number. Every one-class addition preserves the value. Of the 190 two-class additions, 20 decrease it. The number of equality cases by the number of added differences is

| Added differences | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 or more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Equality cases | 1 | 20 | 170 | 698 | 1,237 | 936 | 442 | 120 | 15 | 0 |

The minimal strict sets consist of 20 pairs, 156 triples, 277 quadruples and 90 sets of five. Thus each strict case has a witness using at most five added differences. Every strict case has a certified upper bound below $10.992$. With at least nine added differences the bound improves to $2450000000/231593647<10.579$, compared with $\theta^2=11.006915699\ldots$. These rational numbers are upper bounds. The classification determines equality or strict decrease exactly. [Certificates](disjoint-boxes/paired-direction-certificates.json) · [Exact output](disjoint-boxes/paired-checks-replay.json)

One example connects to the existing matched-pair construction. Adding $(3,3)$ and $(3,-3)$ together permits two simultaneous length-three jumps and gives a bound below $9.256$. Adding just one of these classes leaves the value unchanged. The invertible map $(u,v)\mapsto(3(u+v),3(u-v))$ identifies the joint graph with the graph joining points at Lee distance at most two on the $7\times7$ torus. In this form the two additional classes are $(2,0)$ and $(0,2)$. A matched-pair window of five points gives the simpler upper bound $49/5$. The same joint Fourier certificate improves it. [Lee-metric codes](https://arxiv.org/abs/1103.3933)

## Proof and exact replay

The method uses the Fourier formulation of the Lovász number for abelian Cayley graphs. We tested classes jointly and supplied a certificate for each extreme case. This mirrors the simultaneous-edit method used in Feng's lower-bound construction. [DeCorte, de Laat and Vallentin](https://arxiv.org/abs/1307.5703) · [Feng's joint-edit search](https://github.com/kelvinfkr/tao-9a-certificate-20261207/tree/0cc9ad59538b87a8c089091a45f668d2ecd75fc8)

For an upper bound, take a real symmetric translation-invariant matrix $K$ with diagonal one, supported on the allowed differences, and verify all its Fourier eigenvalues are positive. If its constant row sum is $r$, then $K-(r/49)J$ is positive semidefinite. For a feasible matrix $Y$ in the primal theta program, $\operatorname{tr} Y=1$ and $Y$ vanishes on graph edges, so $1=\langle K,Y\rangle\ge (r/49)\langle J,Y\rangle$. This gives $\vartheta(G_S)\le49/r$. Each strict certificate lists rational off-diagonal entries. A certificate for $S$ also works for every superset.

For the lower bound in an equality case, the checker constructs
$$
F(d)=1+\sum_k y_k\cos(2\pi k\cdot d/7),\qquad y_k\ge0.
$$
The real matrix $F(x-y)$ is positive semidefinite, has row sum 49, vanishes at all required nonzero confusable differences, and has diagonal $(7/\theta)^2$. Dividing it by its trace gives a primal feasible value $\theta^2$. Monotonicity and $\vartheta(P)=\theta^2$ give equality. This witness works for every subset. The certificate specifies the frequencies and the checker solves the vanishing equations exactly. Its arithmetic takes place in $\mathbb Q(\beta)$, where $\beta=2\cos(2\pi/7)$ satisfies $\beta^3+\beta^2-2\beta-1=0$. A rational isolating interval verifies every sign. The checker expands coordinate symmetries, propagates both certificate families, and verifies that they classify every mask without overlap. The replay uses 47 representatives on the equality side and 149 on the strict side. [Standard-library verifier](disjoint-boxes/paired_checks.py)

## From a local matrix to an encoder bound

For any block, add precisely the differences that never occur on a pair assigned to it. Every two distinct codewords remain distinguishable in their assigned block or an ordinary coordinate. Thus the code is independent for the strong product of these enlarged block graphs and the ordinary seven-cycles. Tensoring the local matrices bounds its size by the product of their Lovász bounds. With at most eleven used directions on $q$ blocks this gives
$$
7^{53t}\le (10.579)^q\theta^{86t-2q}.
$$
The exact comparison $10.579\,\theta^{1030}<7^{636}$ gives $12q<t$. The same bound holds on any retained subset after replacing the left side by its cardinality. Consequently it would suffice to prove that every hypothetical large-scale encoder can retain a $\exp(-o(t))$ fraction of its messages and find $q\ge t/12$ disjoint such blocks for an allocation on the retained set. This thinning assertion is open. The Lean module checks the general product bound and the numerical implication. The finite catalogue has a separate exact Python replay. [Lean source](disjoint-boxes/PairedChecks.lean)

A different use of the number eleven concerns labels. If a single proper eleven-coloring handles all assigned edges in each of $q$ disjoint pairs, then $7^{53t}\le11^q\theta^{86t-2q}$ and $4q<21t$. Here an entire block receives eleven labels. The directional theorem counts which of the physical symbol differences separate pairs. [Two coloring bounds](disjoint-boxes/PairedChecks.lean)

The directional bound also forces many word-disjoint witnesses. Prescribe any $t$ disjoint check pairs and, independently at each, any eleven distinguishing differences to retain. Connect two messages if their raw and unpaired coordinates are near and none of the $t$ blocks separates them by a retained difference. Any independent subset has size at most $10.579^t\theta^{84t}<(193/200)^t7^{53t}$. The uncovered words of a maximal matching form an independent set. Hence a matching covers at least a $1-(193/200)^t$ fraction of all raw words. In a zero-error encoder each matched pair has an actual distinguishing check, and every such distinction is in one of the prescribed blocks outside its chosen eleven classes. This conclusion holds for every choice of the blocks and prescriptions.

Randomizing the eleven retained directions gives a weighted form. Let $N=7^{53t}$ and use any $t$ fixed disjoint check pairs. Give weight zero to distinct words that are far in any raw or unpaired position. For every other pair $x,y$ use weight $(9/20)^{k(x,y)}$, where $k$ counts blocks in which the two-site difference is nonconfusable. Give each diagonal entry weight one. For every message subset $T$,
$$
\sum_{x,y\in T} W(x,y)\ \ge\ \frac{|T|^2}{N(193/200)^t}.
$$
Indeed, select the eleven directions independently and uniformly at every block. The probability a pair survives is its weight. Every resulting collision graph on $T$ has independence number at most $N(193/200)^t$. The elementary average-degree bound $\alpha\ge |T|^2/(|T|+2|E|)$ gives the inequality including its diagonal. Therefore all but at most a $(38793/40000)^t$ fraction of the input words have off-diagonal weighted row sum at least $(201/200)^t-1$. Apply the inequality to words of smaller row sum and use $193\cdot201=38793$.

There is a joint model for these tests in which each near message pair is given a physically separating difference. In every table of the model, masking even one difference at any chosen pair of checks makes all but a fraction smaller than $4^{-t}$ of the messages coverable by a matching. The exact pair marginals also pass the Fourier positivity test. Every table violates a triangle identity that genuine check words satisfy. Thus large masked matchings across all these tests can coexist with incompatible pair labels. [Construction and exact bounds](PAIR-MASK-MODEL.md)

## What attaining the threshold of twelve would mean

In all 15 equality patterns with exactly eight added directions, $G_S$ is linearly isomorphic to the disjunctive product $H=C_7\vee C_7$. In $H$ two vertices are adjacent if at least one of their coordinates is cyclically adjacent. The replay enumerates invertible pairs of linear forms $a,b$ over $\mathbb F_7$. It keeps the pairs for which each original confusable difference has $a(d)=\pm1$ or $b(d)=\pm1$ and checks equality of the resulting 15 masks with the certificate list.

This identifies an asymptotic subcase. There exist codes on $2p$ ordinary coordinates with rate tending to $\theta$, with a pairing and allocation using at most twelve directions on all but $o(p)$ blocks, **if and only if** $\Theta(H)=\theta^2$. Indeed any fixed positive fraction of strict blocks costs exponentially, since their individual costs are uniformly below $10.992<\theta^2$. The remaining minimum-size equality blocks each become $H$ after the indicated change of coordinates. Fixing the $o(p)$ exceptional blocks loses a factor at most $49^{o(p)}$. Conversely, every code for $H^{\boxtimes p}$ is already a code for $P^{\boxtimes p}$ and has an allocation using at most twelve directions at every block. The full seven-cycle problem also allows more directions on a positive fraction of the blocks.

## Checks on actual codes

Both 367-word, five-site codebooks use all twenty private directions at all ten coordinate pairs. For each pair and direction the verifier builds a matching of word pairs having that difference and remaining near everywhere else. Eliminating that direction requires deleting at least one endpoint per matching edge. Eliminating any nine directions therefore costs at least the ninth-smallest matching size. Across the twenty checks on the two codebooks these certified lower bounds range from **135 to 151 deletions out of 367**. These are lower bounds on the deletion cost. They do not assume that the greedy matchings are maximum. [Per-pair readback](disjoint-boxes/paired-checks-replay.json)

## How large a patch of the original strong square must be

Let $P=C_7\boxtimes C_7$, $c=\Theta(C_7)$, and let $U$ be any nonempty subset of the 49 two-site words. Translating $U$ gives the upper bound
$$
c^2=\Theta(P)\le \frac{49}{|U|}\Theta(P[U]).
$$
Indeed, intersect any length-$n$ code in $P$ with an independently and uniformly translated copy of $U$ at each coordinate. Each codeword survives with probability $(|U|/49)^n$. Some choice of translates retains at least the expectation. Undoing those translations gives a code in $P[U]^{\boxtimes n}$. Take $n$th roots and pass to capacity.

**For every $1\le |U|\le31$, even the exact local capacity gives $(49/|U|)\Theta(P[U])\ge343/31>\vartheta(C_7)^2$.** A strict improvement from this bound therefore requires at least 32 of the 49 words. The conclusion applies to an arbitrary induced patch and any method for bounding its capacity.

Write $r=\alpha(P[U])$ and $u=|U|$. If $r\ge7$, use $\Theta(P[U])\ge r$ and $u\le31$. For $r=1,\ldots,6$ the same argument works respectively up to $u=4,8,13,17,22,26$. To check the remaining orders, assign each row the independence number of its set of second-coordinate symbols. A row of independence number $k\in\{0,1,2,3\}$ has at most $2k+\mathbf 1_{k=3}$ points. On any stable triple of first-coordinate symbols, the three row independence numbers sum to at most $r$ because independent sets from those rows can be combined. The seven stable triples are the translates of $\{0,2,4\}$. These restrictions also apply to the columns.

Enumerating the possible seven row numbers gives ceilings $4,8,14,18,24,28$ on $u$ at the six respective values of $r$. No 23-word patch has independence number at most five, which also excludes every larger such patch. For the four other exceptional orders, the following induced subgraphs occur in every surviving array. Components in each listed union have no edges between them.

| Patch size | Independence limit | Surviving normalized arrays | Induced subgraph | Capacity lower bound |
| ---: | ---: | ---: | --- | ---: |
| 14 | 3 | 1 | $C_7$ | $c$ |
| 18 | 4 | 2 | $C_7\sqcup K_1$ | $c+1$ |
| 27 | 6 | 56 | $C_7\sqcup\overline K_3$ | $c+3$ |
| 28 | 6 | 2 | $C_7\sqcup C_7$ | $2c$ |

Rotations and reflections of the two axes normalize row and column profiles independently. Exchanging the axes orders the two profiles. For each profile pair the verifier fills all compatible row masks, keeping a partial column only when a full column with the specified independence number can extend it. A clique search on the nonedges tests the independence limit, then a direct search checks the stated cycles and isolated points. The table counts surviving arrays after this normalization. [Finite search](disjoint-boxes/small_strong_patches.py) · [Exact counts and example masks](disjoint-boxes/small-strong-patches-replay.json)

For $s$ isolated vertices beside $C_7$, the number of independent words in a maximum length-$n$ code is $\sum_{j=0}^n\binom{n}{j}s^{n-j}\alpha(C_7^{\boxtimes j})$. The $n$th root tends to $c+s$ by the binomial theorem and convergence of the capacity roots. Two disjoint copies of $C_7$ give $2^n$ disjoint copies of $C_7^{\boxtimes n}$, hence capacity $2c$. A verified 367-word code of length five gives $c>13/4$. Substitution into the four rows proves the claimed lower bound. Finally, $\cos(\pi/7)$ is a root of $8x^3-4x^2-4x+1$, which is positive and increasing for $x\ge83/92$. Thus $\vartheta(C_7)<83/25$ and $(83/25)^2<343/31$. [Length-five code](phase-patterns/seed367.json)

Replay the certificate with `python3 -I disjoint-boxes/small_strong_patches.py | cmp - disjoint-boxes/small-strong-patches-replay.json`.

## A binary rank obstruction for the disjunctive square

A fitting matrix of a graph has nonzero diagonal and zeros at its nonedges. For a vertex-transitive graph on 49 vertices, a rank-$r$ fitting matrix on an induced $u$-vertex subgraph gives the fractional Haemers upper bound $49r/u$. To see this, translate the local matrix 49 times and take their direct sum. Each vertex occurs exactly $u$ times, yielding an identity diagonal block of size $u$ after normalizing the diagonal entries. This makes a small fitting matrix one possible way to settle the disjunctive-square branch. [Bukh and Cox](https://arxiv.org/abs/1802.00476)

Over $\mathbb F_2$, for **each $r=1,2,3$** the largest induced subset with a rank-at-most-$r$ fitting matrix has size **exactly $4r$**, for both $C_7\boxtimes C_7$ and $C_7\vee C_7$. Thus translates of such patches cost at least $49/4$, even if different patches are mixed in a fractional cover.

Here is the finite obstruction. In any graph with clique number at most four, write a binary rank-at-most-$r$ matrix as $M_{ij}=a_i\cdot b_j$, where the two $r$-bit vectors at each vertex have dot product one. A pair of types $(a,b),(c,d)$ with $a\cdot d=1$ or $c\cdot b=1$ forces an edge in the graph, and repeated copies of a type also force edges. In every clique of this graph on types, their total multiplicity is at most four. For $r=3$ there are 28 types. The complete list of maximal cliques consists of 700 of size six, 120 of size seven, and 84 of size eight. The exact search checks all possible multiplicity profiles of total 13 consistent with those inequalities and finds none. In ranks one and two it likewise excludes orders five and nine. The replay tries each possible type of maximum multiplicity and every multiplicity from one to four, pruning only when a clique would exceed four or the remaining multiplicities cannot reach the required total. Both 49-vertex products have clique number four, and $r$ disjoint unit squares give a matching example with a block diagonal matrix of rank $r$. [Finite verifier](disjoint-boxes/binary_patches.py) · [Exact counts](disjoint-boxes/binary-patches-replay.json)

Reproduce the rank obstruction and the $193/200$ matching comparison with `python3 -I disjoint-boxes/binary_patches.py`. Its output can be compared byte for byte with `disjoint-boxes/binary-patches-replay.json`.

## Ranks through five over all fields on the disjunctive square

Bukh and Cox prove $\mathcal H_f(C_7;\mathbb F)=7/2$ for every field and multiplicativity under the **strong** product. Hence $\mathcal H_f(C_7\boxtimes C_7;\mathbb F)=49/4$ for every field. For the original strong square these results exclude a gain from any translated ordinary fitting patch, at every rank. For the **disjunctive** square $H$, restricting an arbitrary $d$-representation to the second symbols $0,2,4$ gives a $3d$-representation of $C_7$, so $\mathcal H_f(H;\mathbb F)\ge21/2$. Its graph-specific upper-bound question remains relevant to the twelve-direction subcase. [Bukh and Cox, Theorem 3 and Proposition 4](https://arxiv.org/pdf/1802.00476)

For $H$, no translated fitting patch of rank at most **five** on any field can beat $\theta^2$. The finite proof below also supplies the rank-specific obstructions. A subsequent all-field certificate excludes every translated ordinary patch on a proper subset at every rank. Only a rank-eleven matrix on all 49 words can improve the squared Lovász bound by this method, and it must break translations along both axes. [All-field rank certificate](DISJUNCTIVE-SQUARE-RANK.md)

| Rank | Smallest patch that would improve $\theta^2$ | Candidate arrays after margin normalization | Survived projective identifications | Survived coordinate-support test |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 14 | 28,784 | 0 | 0 |
| 4 | 18 | 2,237,238 | 0 | 0 |
| 5 | 23 | 2,222,110 | 12 | 0 |

**Counting the arrays.** Let $U$ be a patch of order $u$ with a fitting matrix of rank at most $r$. Each triple of mutually nonadjacent rows $i,i+2,i+4$ contains at most $2r$ of its points. Restrict the matrix to that triple and translate its column-coordinate labels seven times. The direct sum gives a representation of $C_7$ with block size equal to the point count on the triple and rank at most $7r$. The bound $\mathcal H_f(C_7)=7/2$ gives the assertion. The same holds for columns. Intersecting a stable triple of rows with a stable triple of columns gives an independent rectangle, which contains at most $r$ points since its matrix is an identity after diagonal normalization.

Write $w_i$ for the row counts and $d_i=2r-w_i-w_{i+2}-w_{i+4}$. Then $D=\sum_i d_i=14r-3u$ and
$$
w_i=(u-2D)/7+d_{i+1}+d_{i+2}.
$$
Subtract consecutive triple equations two sites apart and use $\sum_i w_i=u$ to obtain this formula. For the three orders in the table, $D$ is respectively $0,2,1$. The verifier enumerates all distributions of these deficits, applies rotations and reflections on the two axes independently, and exchanges the axes. It fills the arrays row by row, checking the margins and all 49 stable rectangles including those across the boundary. The counts need only cover every array up to the stated symmetries.

**Eliminating the arrays.** Form a graph $Q$ by joining distinct patch vertices at which the fitting matrix must be zero in both directions. A rank-$r$ fit gives nonzero row functionals and column vectors in dimension $r$, paired nontrivially at each vertex. A clique in $Q$ gives independent row functionals and independent column vectors, because their mutual evaluation matrix is diagonal and nonsingular.

For any clique of order $r-1$ in $Q$, the columns of all its common neighbors lie on one line and their row functionals lie on one line in the dual space. Identify those vertices, take the union of their required-zero neighbors, and repeat. If an identification forces a loop the original fit is impossible, since proportional copies must have nonzero evaluation. This eliminates every candidate in ranks three and four and all but twelve in rank five.

For each remaining array, choose an $r$-clique as a coordinate basis, with the reciprocal dual basis after normalizing the diagonal. Each vertex has a set of allowed coordinate indices for both its row and column. Initially remove every index forced to zero by its required-zero relations with the basis. For another clique $A$ take the union $T$ of its allowed supports. If $|T|<|A|$, independence fails. If $|T|=|A|$, both its rows and columns span the respective coordinate spaces on $T$. Its common neighbors must omit $T$ from their supports. Repeating these deductions forces a contradiction on all twelve remaining arrays. The argument uses only vector spaces, duality and the zero pattern of the matrix.

In rank one every patch is a clique, of size at most four. In rank two all neighbors of any vertex of $Q$ have proportional columns. Along an odd cycle this would make the column of a vertex proportional to that of its neighbor, contradicting the diagonal requirement. Thus $Q$ is bipartite and the patch is a union of two cliques of $H$, of total size at most eight. For larger patches at any of the excluded ranks, restrict to the indicated threshold order.

The verifier also checks matrices coming from disjoint unit squares as positive controls and pairwise required zeros as negative controls. The exact catalogue uses Python. This finite search uses C++17 and runs on one worker. [Finite search](disjoint-boxes/or_square_patches.cpp) · [Exact replay](disjoint-boxes/or-square-patches-replay.txt)

```sh
c++ -O2 -std=c++17 disjoint-boxes/or_square_patches.cpp -o /tmp/c7-or-square-patches
/tmp/c7-or-square-patches | cmp - disjoint-boxes/or-square-patches-replay.txt
```

Run `python3 verify.py --pairs` in the public research directory for the exact catalogue and codebook replay. Add `--mathlib-project PATH --repo PATH` to check the Lean modules and upstream sources. The upstream unconditional high-rate assertion remains open.
