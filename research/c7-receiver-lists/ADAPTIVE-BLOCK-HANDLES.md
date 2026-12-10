# Choosing a Lovász test after seeing the path code

Cutting one edge of the seven-cycle gives balanced path capacity $A=4^{4/7}3^{3/7}$. Write $c=\Theta(C_7)$ and $\theta=\vartheta(C_7)$. There are balanced path codes $F$ of growth base $A$ whose largest ordinary-independent subset has growth base $c$. The construction below makes a whole family of upper bounds for that subset return the Lovász growth base $\theta$. It allows the tests, their weights and their handles to be chosen after seeing $F$. There is also a finite example where a joint choice of vectors gives a strict improvement. [Cut-edge construction](ONE-EDGE-REPAIR.md) · [Parent problem](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1)

## Which tests are allowed

Write $G_k=C_7^{\boxtimes k}$. An orthonormal representation of $G_k$ assigns a real unit vector to each raw $k$-word so that distinct, nonconfusable words get orthogonal vectors. Representations on the projected alphabet of a code extend to the full alphabet by giving each missing word a fresh orthogonal unit vector.

A test partitions the physical coordinates into consecutive, nonempty pieces. In each piece it chooses any orthonormal representation of the ordinary graph on that piece. The tensor product of the vectors gives a unit vector $u_x$ for each word $x$. The test may choose any unit handle $h$ on the entire tensor space, including one that does not split across the pieces. It assigns the score $p(x)=|\langle h,u_x\rangle|^2$. Any ordinary-independent set $I$ has $\sum_{x\in I}p(x)\le 1$ by Bessel's inequality.

For each test $t$ choose a weight $w_t\ge0$. If $\sum_t w_t p_t(x)\ge1$ on every $x\in F$, then every independent subset of $F$ has size at most $\sum_t w_t$. Let $T_q(F)$ be the infimum of this cost over all finite covers with pieces of length at most $q$. The partitions may differ between tests and the number of tests is unrestricted. This includes positive density matrices of trace one as handles, by spectral decomposition. It also includes covering overlapping subsets of $F$ with different certificates, since additional nonnegative scores outside the chosen subset can be retained.

**Result.** For every prescribed integer width $1\le q(n)\le n$ with $q(n)/n\to0$, there are lengths $n\to\infty$ and balanced codes $F\subseteq G_n$ with
$$
 |F|^{1/n}\to A,\qquad \alpha(G_n[F])^{1/n}\to c,\qquad
 T_{q(n)}(F)^{1/n}\to\theta .
$$
The codes still pass all seven cut-path tests and attain the simultaneous clique, spectral and coloring rates from the preceding construction. The order of coordinates in the width assumption is fixed. The unrestricted SDP on the induced graph can choose vectors depending jointly on the entire word. Whether it produces a uniform strict improvement on full-rate path codes remains open. [Lovász](https://doi.org/10.1109/TIT.1979.1055985) · [Abiad and Zhou, Lemmas 2.5–2.6](https://doi.org/10.1137/25M1746057)

## Uniform score bound on the same code

For one representation $u$ write $S_F(u)=\sum_{x\in F}u_xu_x^{\mathsf T}$. Suppose every allowed product representation obeys $\|S_F(u)\|\le D$. Every one of the adaptive tests then has total score at most $D$ on $F$. Summing its covering constraints gives $|F|\le D\sum_t w_t$. The uniform weight $1/D$ on each word is a feasible dual certificate. The canonical tensor representation and its constant-overlap handle always give the other bound $T_q(F)\le\theta^n$. It therefore suffices to make $D^{1/n}\to A/\theta$. For a fixed canonical representation the same argument already rules out improvements from changing the handle alone.

For any orthonormal representation of $G_k$ the operator $\sum_x u_xu_x^{\mathsf T}$ has norm at most $\vartheta(\overline{G_k})=(7/\theta)^k$. The eigenvalue characterization of theta gives the first inequality. The equality follows from vertex transitivity, $|G_k|=7^k$, and multiplicativity of theta on strong powers. The corresponding Gram matrix has the same nonzero eigenvalues.

Use the balanced block alphabet, tags and checksum grid of the [cut-edge construction](ONE-EDGE-REPAIR.md). The raw block length is $m$, the balanced block alphabet is $V_m$, and there are $t=\lceil(A/c)^m\rceil$ tags. Put $N=t|V_m|$. Each of eight receivers has an independent set of size at least $M$ with $M^{1/m}\to A$. Each has a proper coloring into $K=\lceil(N/M)(1+\ln N)\rceil$ bins. The ninth map independently assigns each tagged symbol to one of those $K$ bins uniformly. We strengthen the simultaneous requirements on this last map.

Let $s=s_m=o(m)$ be the maximum piece length. Inside one raw $m$-block allow disjoint consecutive pieces of length at most $s$ and at most $2s$ ignored coordinates. Represent each ignored letter by the same scalar unit vector. For now fix all the piece representations. In a given bin the expected sum of tensor projectors on the tagged balanced symbols has norm at most
$$
 B_m={t\over K}(7/\theta)^m\theta^{2s}.
$$
Removing the type restriction increases the positive sum. A retained piece of length $k$ contributes a factor at most $(7/\theta)^k$ and an ignored letter contributes seven. Since $|V_m|^{1/m}\to7$, $B_m^{1/m}\to A/\theta=1.06581541\ldots>1$.

We need this bound simultaneously for a continuum of tests. Put $\eta=1/m$. For alphabet size $d=7^k$, all candidate real Gram matrices are positive semidefinite with diagonal one, specified zeros and Frobenius norm at most $d$. An $\eta$-net in Frobenius norm with feasible centers has size at most $(1+2d/\eta)^{d(d+1)/2}$ by Euclidean ball packing. For a matrix $G$ near center $H$,
$$
 G\preceq H+\eta I=(1+\eta)\widehat H,\qquad
 \widehat H=(H+\eta I)/(1+\eta).
$$
The normalized center is again a valid Gram matrix with the same required zeros. Tensor products preserve positive order, as does restriction to any list of tagged words, including repeated raw blocks. Replacing every piece by its normalized center thus costs at most $(1+\eta)^m$ in the norm of the restricted Gram matrix.

The number of layout and center choices inside one block has logarithm at most $O(m7^{2s}\log(m7^s)+m\log(s+1))=\exp(o(m))$. For example, at each coordinate one can record an ignored letter, the start of a piece and its length and center, or an interior marker. For each fixed choice the center vectors need dimension at most $7^m$. Matrix Chernoff bounds the probability that a bin exceeds $2B_m$ by $7^m\exp[-(2\ln2-1)B_m]$. The exponent $B_m$ grows as $\exp(m\log(A/\theta)+o(m))$. This dominates the log of the number of tests and the $O(m)$ log of the number of bins. Hence some ninth map satisfies all the center bounds and the ordinary list bound of the earlier construction. For the latter, the original scalar Chernoff estimate suffices. [Tropp, Theorem 5.1.1](https://tropp.caltech.edu/books/Tro14-Introduction-Matrix-FnTML-rev.pdf)

Use this map in the nine-dimensional grid. Regard each raw $m$-block as contiguous in the physical word. Given a test on the full word, discard all pieces that cross an $m$-block boundary. Each $m$-block loses at most $2s$ coordinates once $s<m$. For a single word the discarded product projector is bounded above by the identity on its factors. Consequently the norm of the sum on the original code is bounded by the norm for the retained projectors. For the remaining choices the per-bin operator bound is $2B_m(1+1/m)^m$. The prefix induction for the ninth map tensors these bounds across the grid, even when each site uses a different representation. For grid side $b$ this gives
$$
 \sup_u\|S_F(u)\|\le [2B_m(1+1/m)^m]^{b^9},\qquad n=mb^9 .
$$
The canonical handle gives the matching lower bound $|F|/\theta^n$.

To cover the prescribed $q(n)$, take grid sides $b=j\to\infty$. For each $j$ choose a sufficiently large admissible $m_j$ with $q(m_j j^9)/(m_j j^9)\le j^{-11}$. Thus $s=q(m_j j^9)\le m_j/j^2$. The extra boundary checksums have vanishing rate because $b\to\infty$. The code size, coloring, clique and independent-set conclusions of the previous construction still hold. This proves the stated limit for adaptive score covers.

## A whole-word test that improves the bound

Let $F$ be the seven rotations of $(0,1,2,3,4,5,6)$. On any nonempty subset of the coordinates the projected rotations are distinct and their ordinary conflict graph is $C_7$. In particular the two neighbors of a given rotation are mutually nonconfusable on every piece.

For any test with at least two pieces, look at the absolute inner products of the vector at rotation $i$ with the vectors at its two neighbors. In the first piece call these $a,b$, and in the second call them $c,d$. Bessel gives $a^2+b^2\le1$ and $c^2+d^2\le1$. Hence $ac+bd\le1$. All further factors have magnitude at most one. The full Gram matrix has diagonal one, zero entries off the cycle and absolute row sums at most two. Its operator norm is at most two. The uniform dual weight $1/2$ on all seven rotations gives a lower bound of $7/2$ on the total cost of every adaptive cover using split tests. The same conclusion holds for arbitrary nonconsecutive splits of this example.

The split optimum is exactly $7/2$. For each ordinary edge of the rotation graph choose single-coordinate representations identifying the two projected endpoints with one basis vector and giving a fresh orthogonal vector to each other letter. The product handle on the shared vectors scores one on the two endpoints and zero elsewhere. Half the weight on each of the seven edge tests covers every rotation.

One joint piece has optimum $\theta$. On the rotations choose the canonical $C_7$ vectors, extending to the remaining raw words with fresh orthogonal vectors. The canonical handle scores $1/\theta$ on each rotation. Conversely, any whole-word representation restricts to a representation of $C_7$ on the rotations. Its frame norm is at most $7/\theta$, which proves the matching bound by the same dual sum. The actual largest independent set in this example has size three.

The improvement compounds. For a product of $r$ rotation blocks, single-coordinate tests have optimum $(7/2)^r$. The frame norm is at most $2^r$ by product factorization, and tensoring the fractional edge covers attains the dual bound. Tests of width seven have optimum $\theta^r$. The product of the joint handles gives the upper estimate, while every representation of the induced $G_r$ has frame norm at most $(7/\theta)^r$, giving the matching lower estimate. Thus the two upper certificates differ by the exponential factor $(7/(2\theta))^r$.

This also yields codes at any sufficiently small fixed rate loss from the balanced path optimum with an exponential gain from joint tests. Use a body $F_0$ from the uniform construction, of length $n_0$, followed by $r$ rotation blocks with $7r/(n_0+7r)\to\delta$ for some $0<\delta<1$. The code passes all seven cut paths and has growth base $A^{1-\delta}7^{\delta/7}$. A single-coordinate frame on this product has norm at most $D_0 2^r$, where $D_0^{1/n_0}\to A/\theta$. Thus the single-coordinate certificate costs at least $(|F_0|/D_0)(7/2)^r$. Width-seven certificates cost at most $\theta^{n_0+r}$ by using the canonical representation on the body and the joint handles on the rotations. The lower growth base of the ratio between these certificate costs is at least $(7/(2\theta))^{\delta/7}>1$. This construction's guaranteed gain tends to one as its path rate tends to $A$. A fixed improvement uniformly at full path rate remains open.

Reordering the coordinates exposes complete rotations on disjoint sevens for exponentially many partners of almost every root. These groups give an explicit joint test and a quantitative condition on how many choices would imply the strict gap. [Seven-coordinate rotations](ROTATION-PACKETS.md)

## Verification

The exact replay checks every nonempty coordinate subset and all 877 set partitions of the seven rotations. It verifies the matching edge weights, all 29 ordinary-independent subsets, 2,209 rational overlap cases and 1,328 boundary layouts. The continuous row inequality, weighted-cover inequality, tensor monotonicity and exact cycle edge cover have finite Lean proofs. The continuum net, probabilistic construction and asymptotic statement are proved in the text. [Exact replay](disjoint-boxes/adaptive_block_handles.py) · [Replay output](disjoint-boxes/adaptive-block-handles-replay.json) · [Lean lemmas](disjoint-boxes/AdaptiveBlockHandles.lean) · [Guard receipt](adaptive-block-handles-verification.json)
