# Repeated tensor tests for the Shannon capacity of the seven-cycle

The [open target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) is a strict improvement on
$\theta=7\cos(\pi/7)/(1+\cos(\pi/7))=3.317667\ldots$.
This note investigates a possible use of the December release of [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) and two related November manuscripts. It proves obstructions for specified tests. **The capacity gap remains open.**

| Test | Consequence | Scope |
|---|---|---|
| One product of shared labels | Net cost at least $m\log_2(7/2)$ per unit of surplus | Exact, arbitrary returned product, all fields |
| A sum with a scalar return | Partition rank at least $(7/2)^m$ | Exact, any arity, valid under every repetition |
| A sum for one balanced length | Partition rank at least $(7/2)^m/(m+1)^7$ | Exact, length $7b$, $m\mid7b$, $k^2m\le b$ for $k$ positions |
| Three individual sites with a returned product | Total normalized slice cost at least $(7/2)^m$ | Exact, valid under every repetition |
| A noisy dyadic matrix with partial prescriptions | $(b+1)r\ge(1-\epsilon^2)(7/2)^m d/512$ | $b$ denominator bits, $d$ bits per label, rank $r$, relative error $\epsilon$ |

The scalar statement extends beyond clique-supported tensors. [The proof by merging positions](TENSOR-FUSION.md) includes a concrete example. The noisy result [uses an index code and integer amplification](TENSOR-ERRORS.md). The assumptions in the table matter. In particular, the results do not rule out all uses of the new tensor geometry.

## From a code to a common label

Labels are $m$-letter words over $\mathbb Z/7$. Two words are near if all coordinate differences belong to $\{0,\pm1\}$ and far otherwise. A shared label of size $d$ on sites $A$ is $\sum_{j=1}^d\bigotimes_{s\in A} e_j$. Independent shared labels correspond to a tensor product.

Partition a finite set of sites $S$ into at least two control groups $P_1,\ldots,P_k$. A chosen word in each group controls a linear map at each of its sites. The input resource $R$ and the required nonzero return $Q$ are products of shared labels. Equal controls must always return $Q$. A test works on a code if every nonconstant choice of words of that code returns zero. A test used in multiple blocks must have this property for the whole array, with the maps applied separately in each block.

Here is why the model could have given a capacity bound. The comparison in [An exponential bound for sunflowers, Proposition 2.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf) supplies an independent codeword label to each group, controls the maps with it, and keeps the control labels. On a code of size $M$ only the common label survives. For the prices in [Euclidean geometry in the asymptotic spectrum of tensors, Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) the resulting comparison for one use is
$$
\rho\log_2 M\le h(R)-h(Q),\qquad
\rho=w(S)-\sum_a w(P_a)>0.
$$
A shared label on $A$ costs $w(A)\log_2 d$. In the plane $w$ is half the perimeter of the convex hull. For a sum of $\ell$ alternatives with the same controls, direct sum before applying the maps replaces $h(R)$ by at most $\max_j h(R_j)+w(S)\log_2\ell$. When the code uses $t$ blocks the comparison uses the full repeated test and $Q^{\otimes t}$.

For the obstructions one only needs weights of the form
$$
w(A)=\sum_c\mu_c\,\mathbf1\{c\text{ splits }A\},\qquad \mu_c\ge0,
$$
where $c$ ranges over nontrivial cuts of $S$. Project the points onto a line, integrate the threshold cuts over the projected interval, then average over directions with the prescribed normalization. This is the mean-width representation on the finite point set. It concerns products of shared labels. An average of log ranks need not be a spectral point for sums.

## A single product

The log rank of a product $R$ across cut $c$ is
$L_R(c)=\sum_{A\text{ split by }c}\log_2 d_A$, counting all labels with multiplicity. Thus $h(R)=\sum_c\mu_c L_R(c)$. Call a cut clean when it splits no control group. The total clean weight is at least $\rho$, because a cut splitting $s$ groups contributes $\mu_c(1-s)$ to $\rho$.

Across any cut, equal controls show $L_R(c)\ge L_Q(c)$. On a clean cut put $x$ on one side and $y$ on the other. For far $x,y$ the code $\{x,y\}$ forces zero. Factor the input flattening through a space of dimension $r=2^{L_R(c)}$. The controlled maps give blocks $g_x u_y$ which vanish at far pairs and have rank $d=2^{L_Q(c)}$ on the diagonal. It follows that
$$
7^m d\le 2^m r.
$$
Integration gives $h(R)-h(Q)\ge\rho m\log_2(7/2)$.

The matrix obstruction is sharp. With two single-site controls, share an edge label of size seven. Control $x$ retains only edges $x,x+1\bmod7$, in that order. Equal labels return a shared bit. Far labels give zero. Tensor this construction over $m$ coordinates.

### The dimension inequality

Here is a conditional form of the odd-cycle argument behind [Bukh and Cox's fractional Haemers bound](https://arxiv.org/abs/1802.00476). Let $H$ be monotone submodular on subsets of words and suppose
$$
H(B\cup\{x\})\ge H(B)+g_x
\quad\text{whenever every member of }B\text{ is far from }x.
$$
Then $\sum_x g_x\le2^m(H(V)-H(\varnothing))$. For one letter, start from $\{0,1\}$ and add $3,5$, then start from $\{1,2\}$ and add $4,6$. Twice the full value dominates the two starting values plus those four gains. Submodularity bounds the sum of the starting values below by $H(\{0,2\})+H(\{1\})$, which pays the remaining gains and two empty-set values. For the induction group words by first letter. In the marginal of an entire bucket beyond buckets far from it, apply the tail bound with those other buckets already included. Apply the one-letter bound to the resulting full-bucket gains.

Use $H(B)=\dim\sum_{y\in B}\operatorname{im}u_y$. The map $g_x$ in the factorization kills all the far images, so the gain is at least the rank of $g_xu_x$. [TensorCuts.lean](disjoint-boxes/TensorCuts.lean) checks both the dimension proof and the submodular variant.

## Sums and variable cuts

For a scalar return collapse all the sites in each control group. A product $R_j$ contributes a scalar tensor of the control words. Across any clean cut its rank is at most the rank of $R_j$ there, since stacking the controlled maps on each side is linear. Choose the best cut **separately for each term**. The [partition theorem](TENSOR-FUSION.md) gives
$$
(7/2)^m \le \sum_j \min_{c\ \mathrm{clean}} 2^{L_{R_j}(c)}
\le \ell\,2^{\max_j h(R_j)/\rho}.
$$
The last inequality uses nonnegative log ranks and clean weight at least $\rho$. A fixed nonzero simple output can also be evaluated by local covectors. For a single balanced length the left side loses at most $(m+1)^7$ under the table's conditions. For tests repeated over $t$ blocks, apply the same argument to the $\ell^t$ products in the expansion. It does not require multiplicativity of partition rank.

For arbitrary returns define $L_*(c)=\max_j L_{R_j}(c)$. A sum has rank at most $\ell\,2^{L_*(c)}$ by subadditivity, so every $j$ satisfies
$$
\rho m\log_2(7/2)\le h(R_j)-h(Q)
+\sum_c\mu_c(L_*(c)-L_{R_j}(c))+w(S)\log_2\ell.
$$
The extra sum matters when different alternatives pay for different cuts. [TensorCuts.lean](disjoint-boxes/TensorCuts.lean) proves the weighted inequalities given their cut hypotheses.

## Three sites returning shared labels

Suppose there are three individual sites. Let $d_A,d_B,d_C$ be the three flattening ranks of $Q$ and let $r_A,r_B,r_C$ count the terms in a slice decomposition of the controlled output with both controls and output indices retained at each leg. We prove
$$
r_A/d_A+r_B/d_B+r_C/d_C\ge (7/2)^m .
$$
This statement requires the test to work under repetition. Its support consists of the control triples with a nonzero output tensor. Repetition is an ordinary tensor product, so nonzero entries in this support give nonzero products. The [first-pair argument](TENSOR-FUSION.md) permits relabeling so that $A,B$ always carry near words.

Remove local-only labels of $Q$ by a local contraction. To balance the sizes, tensor the test with a wire of size $d_A$ on $BC$, size $d_B$ on $AC$, and size $d_C$ on $AB$. The new flattening sizes all equal $d=d_A d_B d_C$. A slice across $A$ expands to at most $d_B d_C$ slices there, and likewise for $B,C$. Thus it suffices to prove $r_A+r_B+r_C\ge d(7/2)^m$ in the balanced situation. Restrict local outputs to the supports of $Q$, retaining dimension $d$ on each leg. Extend scalars to an infinite field if necessary.

* The $C$-slices give $r_C$ linear forms on contracting vectors $z=(z_x)_x$, each $z_x$ of dimension $d$. Bundle the forms as $\sum_x l_x z_x$. Write $Z_x=\sum_{y\text{ far from }x}\operatorname{im}l_y$ and $W_x=l_x^{-1}(Z_x)$. By the dimension inequality, $\sum_x(d-\dim W_x)\le2^m r_C$.
* Contract the last leg with a vector in the kernel of these forms. The resulting matrix $M(z)$ has rank at most $r_A+r_B$ and zero blocks at far pairs. Any $v\in W_x$ can occur as $z_x$ with other nonzero components only at far words, by the definition of $Z_x$. On this choice $M(z)_{xx}=Q(\cdot,\cdot,v)$, since a tuple $x,x,y$ with $y$ far gives zero.
* The property of $Q$ proved below gives some such $v$ with rank at least $\dim W_x$. For each $x$ fix one witnessing minor. Their product is a nonzero polynomial on the kernel, so one vector works for all $x$ simultaneously. The dimension inequality now gives $\sum_x\dim W_x\le2^m(r_A+r_B)$.

Adding proves the result. For products $R_j$ choose for each its best normalized slice cut, so $\sum_j\min_i 2^{L_{R_j}(i)-L_Q(i)}\ge (7/2)^m$. All three cuts are clean. Their weighted average log ratio is $(h(R_j)-h(Q))/w(S)$, giving the same obstruction on net price as for scalar returns, up to the number of alternatives.

**Property of the balanced return.** Its three pairwise wires have equal dimension $p$, since its local dimensions are equal. Write $l$ for the dimension of the label shared across all three sites, so $d=lp^2$. In suitable bases contraction on the last leg gives $l$ blocks $I_p\otimes Z_j$, with $Z_j$ arbitrary $p$ by $p$ matrices up to transpose. For a subspace $W$ of last-leg vectors, let $W_j$ be the projected spaces of matrices. If $s_j$ is the largest rank in $W_j$, then $\dim W_j\le p s_j$. To see this, order the matrix entries by distinct sums of integer row and column weights. A row-echelon basis of $W_j$ has $\dim W_j$ distinct leading positions. Among the $p$ cyclic diagonals one contains at least $\dim W_j/p$ leading positions. These positions form a matching. Scale rows and columns by powers of an indeterminate and divide each selected basis matrix by its own leading power. Their sum specializes at zero to that matching matrix. The corresponding minor is nonzero before specialization. Hence a matrix of at least that rank exists over the infinite field. A single vector in $W$ achieves all the projected maxima by the same polynomial argument. Its contraction has rank $p\sum_j s_j\ge\sum_j\dim W_j\ge\dim W$.

[TensorReturns.lean](disjoint-boxes/TensorReturns.lean) checks the two dimension charges and their combination conditional on the stated rank supply. The slice setup, balancing and nonzero-minor arguments are given above on paper.

## Related explicit code

[Tomar, Euclidean Prices for Tensors and Graphs, Theorem 9.1 and Table 6](https://www.mefyi.com/papers/euclidean-prices-tensors-graphs/) gives a 35-word code for the **complement** of the seven-cycle in five positions. Multiplication by five modulo seven converts the separating steps in that table to $\pm1$. All 595 pairs also have some coordinate with step $\pm2$ or $\pm3$. Thus the same set works for both graphs. There are 98 pairs using absolute step set $\{1,2\}$, 77 using $\{1,3\}$, and 420 using all three. This provides neither a new upper bound nor a large all-near set for the ordinary cycle. A pairwise-near set has at most two choices per coordinate, hence at most 32 words in length five.

The [replay](disjoint-boxes/tensor_cuts.py) reconstructs the cosets and checks the decoder from [the arithmetic note](TENSOR-ERRORS.md). Run `python3 -I disjoint-boxes/tensor_cuts.py` and `python3 -I disjoint-boxes/tensor_fusion.py` from this package and compare the outputs to [the first artifact](disjoint-boxes/tensor-cuts-replay.json) and [the second artifact](disjoint-boxes/tensor-fusion-replay.json). There is no external data dependency.
## Rebuilding the formal package

From the package directory use a Lean 4.33.1 environment with the project's mathlib available. Run

```sh
python3 -I disjoint-boxes/tensor_verify.py > tensor-checks.local.json
cmp tensor-checks.local.json disjoint-boxes/tensor-checks.json
```

The [rebuild script](disjoint-boxes/tensor_verify.py) compiles the 14 modules in a new directory with a single worker. It verifies the source hashes, the stated dependencies and the printed axioms of all 135 theorems against the individual verification records. It then runs both exact replays and compares their complete output. The [rebuild artifact](disjoint-boxes/tensor-checks.json) includes source and replay hashes. The all-fields partition theorem and its balanced-length version are independent of the analytic price theorems in the manuscripts.
