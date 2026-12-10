# Fitting matrices for the disjunctive square of the seven-cycle

The graph $H=C_7\vee C_7$ has the 49 ordered pairs of residues modulo seven as vertices. Two vertices are adjacent when at least one coordinate changes by $1$ or $-1$. It occurs among the extremal twelve-direction patterns in the two-check reduction. Write $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$. The open upstream claim concerns the capacity of the original seven-cycle. [Connection to the two-check reduction](PAIRED-CHECKS.md) · [Upstream problem](https://lefttosolve.com/p/itp-shannon-capacity-c7)

**Every field gives a fractional Haemers bound of at least 285,880,985/26,064,066 (greater than 10.968) on this graph.** The same lower bound holds for its zero-error index-coding broadcast rate. A translated ordinary fitting matrix that improves the squared Lovász bound must have rank eleven on all 49 vertices. Such a matrix must break translation symmetry along each coordinate. Its existence remains open. The certificate uses 409 explicitly checked inequalities. All coefficients on proper nonempty boards cancel exactly.

## A rank lower bound over every field

A block fitting matrix has a $d\times d$ identity at every diagonal block and zero blocks between distinct nonadjacent vertices. Its fractional cost is its rank divided by $d$. Factoring a fitting matrix of rank $n$ gives a space $V_v$ of dimension $d$ at each vertex in an $n$-dimensional ambient space. The $d$ row functionals at $v$ recover its coordinates and annihilate the spaces at its nonneighbors. This applies also to infinite fields. [Bukh and Cox, Sections 2 and 3](https://arxiv.org/pdf/1802.00476)

Put $R(S)=\dim(\sum_{v\in S}V_v)/d$. It is monotone, submodular, zero on the empty set and at most $|S|$. If $J$ is independent, disjoint from $S$, and has no edges to $S$, then

$$R(S\cup J)=R(S)+|J|.$$

Indeed, apply the row functionals at each member of $J$ to a relation among its spaces modulo the span of $S$. This kills all the other terms and recovers that member's coordinates. Average $R$ over the dihedral symmetries of each coordinate and over coordinate exchange. All these inequalities survive and the rank of the full board is unchanged.

The same inequalities apply to a general zero-error index code on $H$. Give each vertex an independent uniform message of entropy $h$, give each receiver the messages at its neighbors, and let $Y$ be the deterministic broadcast. Use $R(S)=H(Y\mid X_{V\setminus S})/h$. The entropy of a collection of independent input messages is modular, so conditional entropy here gives a submodular function of $S$. For the displayed equality, every receiver in $J$ can decode from the broadcast and the messages outside $S\cup J$. Their joint conditional mutual information with the broadcast is $|J|h$. Thus a lower bound on $R(V)$ also lower-bounds the broadcast rate. [Blasiak, Kleinberg and Lubetzky, Section 2](https://arxiv.org/pdf/1004.1379)

## Exact replay

Each board is an integer with bit $7i+j$ representing the cell $(i,j)$. The certificate lists positive rational multiples of elementary inequalities. The checker validates each independent witness against the actual graph, computes the orbits, and adds coefficients using rational arithmetic. For a submodular row the checker verifies $Z\subseteq X\cap Y$, $W\subseteq X\cup Y$, and verifies any independent extra cells in the union that have no edge to $W$. This proves $R(X)+R(Y)\ge R(Z)+R(W)+|J|$. Single-set bounds use $0\le R(S)\le |S|$ and $R(T)-R(S)\le |T\setminus S|$ for $S\subseteq T$. A positive residual coefficient on a proper board can be upper-bounded by its size. A negative one contributes at most zero.

```sh
python3 -I disjoint-boxes/disjunctive_rank.py | cmp - disjoint-boxes/disjunctive-rank-replay.json
```

[Standard-library checker](disjoint-boxes/disjunctive_rank.py) · [Rational inequalities](disjoint-boxes/disjunctive-rank-certificate.json) · [Exact output](disjoint-boxes/disjunctive-rank-replay.json)

Lean 4.33.1 checked the two integer parameter cutoffs and the strict arithmetic margin at every positive scale. The rational certificate above verifies the graph-specific rank bound. [Lean source](disjoint-boxes/DisjunctiveRank.lean) · [Guard and axiom audit](disjunctive-rank-verification.json)

## Translated ordinary matrices

A scalar fitting matrix of rank $r$ on $u$ vertices gives a block representation of cost $49r/u$ by summing its 49 translates. Each vertex occurs in exactly $u$ translates. Consequently every single-patch cost must respect the fractional lower bound. A fractional combination of such patches cannot improve on the cheapest ratio, since each patch contributes $u$ vertex occurrences at cost $r$.

For the comparison, $x=\cos(\pi/7)$ is the root of $8x^3-4x^2-4x+1$ in $(3/4,1)$. The polynomial increases there, and its signs at $0.90096$ and $0.90098$ bracket that root. These endpoints imply $11<\theta^2<11.01$. The checker compares all integer pairs $1\le r\le u\le49$ against the sharper interval obtained from the same endpoints.

## Direct comparison of the raw and check graphs

The original systematic collision problem also admits a direct check on this method. Write $G_k=C_7^{\boxtimes k}$. A zero-error systematic encoder at scale $t$ would be a graph homomorphism $G_{53t}\to\overline{G_{33t}}$. The corresponding comparison under maps that preserve distinct nonedges is $\mathcal H_f(\overline{G_{53t}})\le\mathcal H_f(G_{33t})$. **This necessary inequality holds over every field, with an exponential margin, at every positive scale.**

Indeed, ten copies of the 367-word code and three stable triples give an independent code of size $A=367^{10}3^3$ on 53 sites. In the complement graph its translates are cliques. At scale $t$, translating the $t$-fold code gives a fractional clique cover of cost $7^{53t}/A^t$. The fractional Haemers bound is at most that cost. Its value on the check graph is exactly $(7/2)^{33t}$ by strong-product multiplicativity and the value on the odd cycle. Therefore

$$
\frac{\mathcal H_f(G_{33t})}{\mathcal H_f(\overline{G_{53t}})}
\ \ge\ \left(\frac{367^{10}3^3}{2^{33}7^{20}}\right)^t
\ >\ (87/50)^t.
$$

The exact checker verifies all pairs of the 367 source words and the rational comparison. The same calculation tells what a different graph parameter would have to improve. If it is monotone under maps preserving distinct nonedges, multiplicative on strong products, bounded above by fractional clique cover, and has single-cycle value $b$ with $b^{33}\ge7^{53}/A$, this direct comparison passes for every $t$. [Length-five code](phase-patterns/seed367.json) · [Bukh and Cox, Theorem 3 and Proposition 4](https://arxiv.org/pdf/1802.00476)

## A direct obstruction for matrices invariant along one coordinate

A scalar fitting matrix on all 49 vertices that is invariant under simultaneous shifts of the row and column vertices in one coordinate has rank at least **12**, over every field. It suffices to take shifts in the first coordinate. The entries are then blocks of a circulant matrix. Its diagonal can be normalized to one by scaling each second-coordinate row type, preserving shift invariance.

First, every scalar matrix fitting $C_7$ has rank at least four. A stable triple gives three independent columns. If the rank were three, the row functionals at $i$ and $i+1$ would both annihilate the independent columns at $i+3$ and $i+5$. Their common annihilator is a line, so successive row functionals would all be proportional. That contradicts the stable triple.

Write the circulant as multiplication by a polynomial matrix $A(z)$ over $K[z]/(z^7-1)$. At any diagonal position or nonadjacent pair of second symbols, the entry is of the form $a_{-1}z^{-1}+a_0+a_1z$, with $a_0$ equal to one on the diagonal and zero on the nonedge.

If the characteristic differs from seven, pass to a splitting field. The scalar rank is the sum of the ranks of $A(z)$ at the seven distinct seventh roots. Given any three roots, there are weights whose sums against $1,z,z^{-1}$ are $1,0,0$, respectively. Multiplying the columns of this interpolation system by their roots gives a Vandermonde matrix up to row order. The weighted sum fits $C_7$, so every triple of ranks sums to at least four. Seven nonnegative integers with that property sum to at least twelve. If any is zero, average over the pairs of the other six. If all are positive, either at most two equal one or a triple sums to three.

In characteristic seven put $z=1+X$ in $K[X]/(X^7)$ and multiply $A$ by the unit $z$. On each entry apply the functional $L(B)=[X]B-2[X^2]B$. Its values on $1,z,z^2$ are $0,1,0$, so the resulting matrix fits $C_7$. Over this truncated ring, invertible row and column operations diagonalize the polynomial matrix into powers $X^v$, with $v=7$ for a zero term. To see this, choose an entry of least valuation, make its leading unit one and clear its row and column by divisibility. Repeat on the residual block.

Each diagonal term contributes $7-v$ to the scalar rank of the multiplication operator. After undoing the operations its summand has the form $X^v a(X)b(X)^T$. The image after applying $L$ lies in the span of the first $\max(3-v,0)$ coefficient vectors of $a$. If $\sum(7-v)\le11$, then $\sum\max(3-v,0)\le3$. Indeed, a single nonzero contribution is at most three, and two contributions cost at least five each before subtracting four per term. Three positive contributions would cost at least fifteen. This contradicts the required rank four of the matrix fitting $C_7$.
