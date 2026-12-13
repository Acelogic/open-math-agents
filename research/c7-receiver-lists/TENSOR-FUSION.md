# Scalar tests that keep working under repetition

Consider a finite simple confusability graph $G$ with vertex set $V$. Two letters are *near* if they are equal or adjacent and *far* otherwise. A code of length $t$ is a set of words in $V^t$ in which every distinct pair is far in some coordinate.

Let $T:V^k\to K$ be a tensor over a field, $k\ge2$, with nonzero entries $T(x,\ldots,x)$ for every $x$. Require the following property for every $t\ge1$.

> If the rows of a $k$ by $t$ array belong to a common code, and every column lies in the support of $T$, then all the rows are equal.

Thus restricting the repeated test to a code leaves a diagonal tensor. Row repetitions are allowed. A single failing array disproves this property.

**Theorem.** If $G=C_7^{\boxtimes m}$, every such test has partition rank at least $\lceil 7^m/2^m\rceil$ over every field. This is the inequality `SevenCycle.TensorFactors.all_fields` in [TensorFactors.lean](disjoint-boxes/TensorFactors.lean). A partition term is a product of two functions of complementary nonempty sets of positions. The split may vary between terms.

For comparison, the [clique-fitting result of Mergen](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.html) assumes all the different symbols in each supported tuple form a clique. Here even one pair allowed to be far rules out that assumption. Our proof uses a sequence of identifications and works with a larger class of supports. It also gives a statement for any graph, using minrank over the algebraic closure. See the geometric proof below.

The exponent is sharp. A translate of $\{0,1\}^m$ is a clique of size $2^m$. Greedily choose a translate covering at least the average fraction $(2/7)^m$ of the remaining vertices, then assign newly covered vertices to it. After at most $\lceil(1+m\ln7)(7/2)^m\rceil$ translates all vertices have been assigned. The test for all symbols having the same assigned class is a sum of at most that many simple tensors. It works at every length.

## Finding the first pair

Pick two positions $i,j$ that are always near on the support. Such positions must exist. Otherwise select one supported column separating each pair of positions. The rows of the resulting array are a code of $k$ distinct words, a contradiction.

On rows in a common code this forces equality of positions $i,j$. Keep only columns with $x_i=x_j$ and erase $j$. The reduced support has the same property, since an array can be lifted by duplicating row $i$. Conversely, if a pair is always near and the reduced support passes the test, so does the original support. This gives a finite decision procedure. It also explains why one may restrict the common value of the two labels to any subset when applying the induction. The Lean definition `Safe` quantifies over sets of columns. A finite array can discard repeated columns, and every set of columns here is finite.

The test for a single use is weaker. On three letters accept if all are equal or some two **distinct** letters are adjacent. It passes for one use. The columns $(0,1,3)$ and $(0,2,1)$ are both accepted and the rows $00,12,31$ form a code in $C_7^{\boxtimes2}$.

## Geometric proof for an arbitrary graph

Work over the algebraic closure of $K$. Write $\nu(S)$ for the minimum rank of a matrix on $S\subseteq V$ with nonzero diagonal and zeros at far pairs. Use $\nu(\varnothing)=0$. Taking block diagonal sums gives $\nu(S)\le\nu(D)+\nu(S\setminus D)$.

Use geometric rank in the sense of [Kopparty, Moshkovitz and Zuiddam, Theorem 5 and the preceding discussion](https://arxiv.org/abs/2002.09472). It is the codimension of the set of choices of vectors on all but one leg that contract a tensor to zero. The distinguished leg may be chosen arbitrarily. Geometric rank is bounded above by partition rank. We prove that the geometric rank of a test is at least $\nu(S)$ if the diagonal is nonzero on $S$. Outside $S$ no diagonal requirement is needed.

For two legs this follows by restricting the matrix to $S$. For higher order, take the first always-near pair as legs one and two. Let $M(z)$ be the matrix left after contracting all other legs against the tuple $z$. For each subset $D\subseteq S$ take the stratum where exactly the diagonal entries in $D$ vanish among the labels in $S$. Then

* $\operatorname{rank} M(z)\ge\nu(S\setminus D)$, since the far entries vanish identically.
* This stratum has codimension at least $\nu(D)$. Indeed its points satisfy $M(z)_{xx}=0$ for all $x\in D$. These are precisely the vanishing equations for the contraction of the tensor with the first two labels identified and their common value restricted to $D$. One can keep the full alphabet on that merged leg and put zero on the other labels. The preceding identification argument and induction apply to this tensor.

Over each $z$, the vectors on the second leg producing a zero output on the first leg form a kernel of codimension $\operatorname{rank} M(z)$. Subdivide by that rank and a nonzero pivot minor. On each piece one can solve for the pivot coordinates, so the two lower bounds on codimension add. There are finitely many pieces. The resulting codimension is at least $\nu(S)$, as required.

## Finite counting proof and transfer to any field

Here is the version used for the Lean proof. Over $\mathbb F_q$ let $B(T)$ be the probability that contraction on all but one leg by independent uniform vectors gives zero. If all legs are evaluated, the probability of a zero scalar is $q^{-1}+(1-q^{-1})B(T)$. This proves independence of the distinguished leg.

Suppose a function $\nu$ on subsets has nonnegative integer values, is zero on the empty set, and for every matrix $M$ vanishing at far pairs satisfies

$$
\nu(S)\le\operatorname{rank}M+\nu(\{x\in S:M_{xx}=0\}).
$$

If the diagonal of $T$ is nonzero on $S$, then
$$
q^{\nu(S)}B(T)\le (k-1)^{|S|}.
$$
For one leg the probability is zero when $S$ is nonempty, and at most one otherwise. For more legs take $M(z)$ as before. Conditional on $z$, the chance of zero is $q^{-\operatorname{rank}M(z)}$. With $D$ its set of zero diagonal entries in $S$, the rescaled contribution is at most $q^{\nu(D)}$. The event that the zero set is exactly $D$ is contained in the event of vanishing throughout $D$. The latter has probability $B(T_D)$ for the merged test above. Induct and sum over $D$ to obtain
$\sum_{D\subseteq S}(k-2)^{|D|}=(k-1)^{|S|}$.

Conversely if $T$ is a sum of $r$ partition terms then $B(T)\ge q^{-r}$. Orient each product so that its first factor omits the distinguished leg. Expose the other vectors in any order. When exposing a vector, require vanishing of every first factor whose last variable is being exposed. These are homogeneous linear constraints costing at most one factor $q$ apiece. If all vanish, the contraction is zero.

For $C_7^{\boxtimes m}$ take $\nu(S)=\lceil |S|/2^m\rceil$. To verify deletion, take the dimension of the span of a subset of columns as a monotone submodular function. A column with nonzero diagonal contributes one dimension beyond any set of columns far from its label, by looking at its own row. The [seven-cycle dimension inequality](TENSOR-CUTS.md) gives at most $2^m\operatorname{rank}M$ such columns. Hence the deletion inequality holds, including for a partially zero diagonal. For $q>(k-1)^{7^m}$ the two probability estimates force $r\ge\nu(V)$.

Finally any given decomposition can be transferred to such a finite field while preserving the support. In an infinite algebraic closure, adjoin to the integers all finitely many tensor entries and factor values, inverses of the nonzero entries, and more than $(k-1)^{7^m}$ distinct auxiliary elements together with inverses of their nonzero differences. Reduce this finitely generated ring modulo a maximal ideal. Its residue field is finite by the Jacobson property of the integers and the finite type form of Zariski's lemma. The inverses protect all required nonzeros and the auxiliary elements remain distinct. The finite sum and product identities for the tensor survive. There is no assumption that a field homomorphism on the entire original field exists.

## A sharp example beyond clique supports

On the letters $0,\ldots,6$ set $p(x)=\lfloor x/2\rfloor$. Use the following three-position test.

1. Require $a,b$ near.
2. If $a=b$, require $p(c)=p(a)$. If $a\ne b$, require $p(c)=p(a+3\bmod 7)$.

This accepts 39 triples, 26 of which contain a far pair. The first identification leaves 13 triples and forces the remaining pair to be near. Splitting by the four possible values of $p(c)$ gives four partition terms. The theorem proves optimality. Independently, over $\mathbb F_5$ the observed probability of a zero contraction is $95693/48828125<5^{-3}$, already excluding three terms over that field. The [replay](disjoint-boxes/tensor_fusion.py) checks all 343 triples and all 78,125 contractions, grouped by their four class sums. See [exact counts](disjoint-boxes/tensor-fusion-replay.json).

## Verification scope

The finite proof uses [support identification](disjoint-boxes/TensorFusion.lean), [finite averages](disjoint-boxes/TensorBias.lean), the [upper](disjoint-boxes/TensorBiasUpper.lean) and [lower](disjoint-boxes/TensorBiasLower.lean) bounds for the zero probability, the [cycle deletion bound](disjoint-boxes/TensorPartition.lean), [specialization](disjoint-boxes/TensorSpecialization.lean), and [the all-fields conclusion](disjoint-boxes/TensorFactors.lean). `Splits` expresses a sum of at most $r$ terms using functions of complementary variables, with the side omitting a fixed leg listed first. Unused terms may be zero. The geometric argument, the covering estimate and the translations to network prices are mathematical arguments outside the Lean statement.

This obstruction applies to tests required to work under all repetitions. It leaves open tests built separately for each block that need only work once, as well as tests depending on the particular code. It does not prove a strict Shannon capacity gap.
## One balanced length suffices for a quantitative obstruction

The [balanced target on Left to Solve](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) only requires a bound at selected factorial lengths. A test might be designed for just one such length and see only codes with equal symbol counts. The following variant applies without appealing to its behavior at any other length.

Let $b$ be the required count of each letter, in particular $b=j!$ in the target. Suppose $m\ge 1$, $m$ divides $7b$ and $k^2m\le b$. Consider a $k$-position scalar tensor $T$ on $m$-letter blocks. It has nonzero diagonal and must enforce equality on every balanced code of length $7b$ when repeated over the $7b/m$ blocks. If its partition rank is $r$, then

$$
7^m\le (m+1)^7\,2^m r.
$$

**In particular $10^m<3^m r$ for every $m\ge1000$ under these hypotheses.** This rules out a per-symbol partition cost below Lovász's $3.317667\ldots$ for those tests. The statement concerns the cost of a proof method. It gives no lower bound of $10/3$ on the actual capacity.

Partition the $7^m$ words by their seven counts. Take a largest class $D$, with counts $c_a$. Zero out every tensor entry that uses a label outside $D$. This cannot increase partition rank since the mask splits across both sides of each term. We claim the resulting tensor satisfies the unrestricted repetition property.

Given any accepted array with each pair of rows identical or far somewhere, keep one separating column for each ordered pair of different rows, using an arbitrary accepted column for each unused slot. The $k^2$ chosen columns retain all differences between rows. Every row now has counts $k^2 c_a$. Append identical columns of blocks in all rows to supply $b-k^2 c_a$ copies of each letter $a$. These quantities are nonnegative and sum to $7b-k^2m$, a multiple of $m$. Padding is allowed by the original tensor's nonzero diagonal even if some padding blocks are outside $D$. The final rows belong to a balanced code and the original test accepts, so all rows must coincide. This proves the claim.

The partial-diagonal version of the theorem yields $|D|\le 2^m r$. Counting classes proves the stated bound. For the strict numerical version use $(1001)^7 20^{1000}<21^{1000}$ and induct on $m$ by $(m+2)/(m+1)\le201/200$ and $20(201/200)^7\le21$.

[TensorBalanced.lean](disjoint-boxes/TensorBalanced.lean) checks the partial-diagonal extension, padding, restriction, and the numerical corollary `strict_rate`. Its finite indexing for the blocks is an ordered pair of positions or a padding index. Reindexing blocks has no effect on the test.

The same reasoning applies after bundling $t$ successive uses of a smaller test into an $m$-letter tensor. In that case $r$ is the rank of the **bundled** tensor. Partition rank is not assumed submultiplicative. For a sum of products of wires one can bound that rank separately by expanding the sum and choosing a cheap cut independently for each expanded term.

The [finite replay](disjoint-boxes/tensor_fusion.py) also constructs three rows of length $7\cdot8!=282240$ from the failing one-use test above. Each has exactly 40,320 copies of each letter. Every pair separates in 4,536 positions. The array has nine witness blocks and 271 common padding blocks of 1,008 letters each. The replay checks each column and records the hash of the three rows in [the artifact](disjoint-boxes/tensor-fusion-replay.json).
