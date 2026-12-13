# Rank with divisible errors and unknown nearby entries

[Arithmetic tensor geometry, Theorem 2.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) compares a shared-label tensor with a dyadic approximation in the presence of both norm error and a divisible error. Its determinant proof uses an entire identity block. For coding we may have **no prescription** on nearby off-diagonal blocks. Here is a different argument for this setting using the [index coding viewpoint](https://arxiv.org/abs/1004.1379) and [the dimension inequality](TENSOR-CUTS.md).

Let $I$ be a set of $L$ bits, each labeled by an $m$-letter word in $\mathbb Z/7$. A pair $i,j$ is prescribed if their labels agree or are far. Far means that in some position the difference is outside $\{0,\pm1\}$. On prescribed pairs suppose
$$
Z_{ij}+2G_{ij}=\mathbf1_{i=j}-E_{ij},\qquad Z=2^{-b}M,\qquad M,G\text{ integral},\quad b\ge0.
$$
Put $E=0$ elsewhere. The unprescribed entries of the numerator $M$ are arbitrary integers. Write $r$ for its rank over the rationals, equivalently the rank of the column lattice over the integers. Write $R=2^m(b+1)r$. Then

$$
L/2 - 2\|E\|_F^2 \le R,\qquad L-\|E\|_F^2 \le 512 R. \tag{1}
$$

The first bound has better constants for small errors. The second works at every fixed relative error below one. In particular, with $d$ bits at each of the $7^m$ labels and $\|E\|_F^2\le\epsilon^2 7^m d$,

$$
(b+1)r \ge (7/2)^m (1-\epsilon^2)d/512.
$$

The order of the exponent is sharp if $\log(b+1)=o(m)$ and $\epsilon<1$ is fixed, by the two-site construction in [the cut note](TENSOR-CUTS.md). At $\epsilon=1$ the zero matrix meets the error threshold. No size bound on $G$ is used. The loss $b+1$ differs from the denominator-to-congruence dependence in the paper. We do not cover every sequence with $b/q\to0$ when an error is divisible by $2^q$.

## The broadcast

Take independent uniform bits $X_i$. Choose an integral basis of the image lattice of $M$. Broadcast the $r$ coordinates of $MX$ in that basis modulo $2^{b+1}$. The message $Y$ has at most $2^{(b+1)r}$ values. Equal messages imply coordinatewise congruence of the two images. A receiver at $i$ knows every bit at every distinct near label. It can therefore compute
$$
X_i-\sum_{j}E_{ij}(X_j-1/2)\pmod 2
$$
by dividing its residue by $2^b$, subtracting the known terms, and adding the fixed centering correction. The even integers have disappeared. Two possible inputs with the same receiver information and with
$|\sum_j E_{ij}(2X_j-1)|<1$ must have the same bit $X_i$. The expected square of this signed sum is $\sum_j E_{ij}^2$ by reversing one bit in each cross term. No independence between different receivers' errors is needed.

Write $H(S)=H_2(Y\mid X_{\mathrm{outside}\ S})$, where $S$ is a set of labels. This is monotone and submodular by independence of input bits and submodularity of joint entropy. It vanishes at $\varnothing$ and is bounded by $(b+1)r$. When adding a label to a set of labels far from it, expand the gain one bit at a time. A predictor using the broadcast and all the known near bits can err only on inputs outside the good event. To see a quantitative bound, assign probabilities $4/5$ to the predicted bit and $1/5$ to the other. The expected negative log score upper bounds the conditional entropy. Against a uniform prior the pointwise log gain is at least $1/2-2\mathbf1_{\mathrm{wrong}}$ bits since $\log_2(8/5)>1/2$ and $\log_2(2/5)=\log_2(8/5)-2$.

The sum of gains over labels is at most $2^m(b+1)r$ by the seven-cycle inequality. This proves the first part of (1). [TensorInformation.lean](disjoint-boxes/TensorInformation.lean) proves the entropy calculation by counting fibers and summing logarithms. [TensorDecoder.lean](disjoint-boxes/TensorDecoder.lean) constructs the lattice message, proves the signed second moment and excludes a pair of inconsistent good inputs in the same receiver fiber.

## Sampling and amplification

More generally suppose the diagonal target is $a_i$ with $|a_i|\le1$, and $E$ has zero diagonal. Write
$$
D=\sum_i a_i^2,\quad P=\sum_i|a_i|,\quad F=\sum_{i,j}E_{ij}^2.
$$
The two residues for a bit now have circular separation $|a_i|$. A predictor is correct if the absolute signed error is below $|a_i|$. Weight the gain bound by $a_i^2$, using nonnegativity of the true gain. This gives at least $a_i^2/2-2\sum_j E_{ij}^2$, including when $a_i=0$.

Apply this to each principal submatrix, whose rank is at most $r$. Activate bit $i$ independently with probability $p_i$ and average the bounds. The result, equivalently obtained by multilinear interpolation, is
$$
\frac12\sum_i p_i a_i^2 - 2\sum_{i,j} p_i p_j E_{ij}^2\le R. \tag{2}
$$
The zero diagonal of $E$ matters. With constant $p=D/(D+8F)$ we get $D^2\le(2D+32F)R$, trivially true also if $D=0$. These inequalities are checked in [TensorSampling.lean](disjoint-boxes/TensorSampling.lean).

For the second bound in (1), the diagonal $1-E_{ii}$ may first be reduced modulo even integers to $a_i\in[-1,1]$. This changes $G$ only on the diagonal. We have $1-E_{ii}^2\le2|a_i|$. Move the remaining off-diagonal errors into a zero-diagonal matrix, retaining the notation $F$ for their squared sum.

Choose the positive integer $s_i=\lfloor |a_i|^{-1/2}\rfloor$ if $a_i\ne0$, and $s_i=1$ otherwise. Then
$$
s_i^2 |a_i|\le1,\qquad |a_i|\le4s_i^2a_i^2.
$$
Multiply row and column $i$ by $s_i$. Rank cannot increase and even integers stay even. The new diagonal is $s_i^2 a_i$, and the off-diagonal errors are multiplied by $s_i s_j$. Take $p_i=t/s_i^2$ in (2), with $0\le t\le1$. The squared factors cancel from the noise term, giving
$$
tP/8-2t^2 F\le R.
$$
Taking $t=1/32$ gives $L-\|E_{\rm original}\|_F^2\le2P-F\le512R$. See [TensorAmplification.lean](disjoint-boxes/TensorAmplification.lean), especially `linear_defect` and `relative_error`.

## Application to controlled networks

For a clean cut, stack the controlled flattenings for every pair of word labels. Only equal and far blocks are prescribed. On equal blocks the desired tensor is $Q$, a product of shared labels, and on far blocks it is zero. After reordering and deleting inconsistent rows and columns, the flattening of $Q$ is a grid of copies of the identity of size $d$, its cut rank. If the total prescribed squared error is at most $\epsilon^2 7^m\|Q\|_F^2$, the same internal row and column block can be selected across all controls so its total error is at most $\epsilon^2 7^m d$, by averaging. The resulting matrix has rank bounded by the input cut rank for one product. Apply (1). On a cut that splits a group, choose one equal-control output with at most the allowed average error and use the same argument with $m=0$.

Thus each clean log-rank difference is at least $m\log_2(7/2)-\lambda$, and each other difference at least $-\lambda$, where $\lambda=\log_2(512(b+1)/(1-\epsilon^2))$. For fixed placement and fixed positive surplus the total price loses at most $w(S)\lambda$. This applies under the stated **aggregate** error condition. Small error for each individual code need not give small error when every far pair is stacked at once. The cut reduction is outside the formal matrix theorem.

## A possible route and a further restriction

For a code $C$ alone and a dyadic matrix $Z$ with unit diagonal, take just the rows and columns of $C$ and give them all the same label of length zero. Put
$F_C=\sum_{x\ne y\in C}\operatorname{dist}(Z_{xy},2\mathbb Z)^2$.
The sampling inequality gives, for nonempty $C$,
$$
|C|\le(2+32F_C/|C|)(b+1)\operatorname{rank}Z. \tag{3}
$$
To prove a gap by this route one could look for matrices of rank $\le a^m$ with $\log(b+1)=o(m)$ and $1+F_C/|C|\le c^m$ for every target code, where $ac<\theta$. Control of the average on the actual code is enough. The following obstruction shows why one natural product estimate fails.

Take a fixed dyadic matrix $A$ indexed by the $N=7^m$ words, with unit diagonal and rank $r$. Suppose nonnegative weights $h_{xy}$ satisfy $h_{xx}\ge1$ and, on all far pairs of $k$-block words,
$$
\operatorname{dist}\left(\prod_{i=1}^k A_{x_i y_i},2\mathbb Z\right)^2
\le 2^{o(k)} \prod_{i=1}^k h_{x_i y_i}
$$
uniformly. There are two possibilities.

* If every far entry is zero, the ordinary fitting rank bound gives $r\ge(7/2)^m$. If every far entry is even and the matrix is integral, reduction modulo two gives the same conclusion since reduction cannot increase rank.
* Otherwise there is a fixed finite prefix of pairs with at least one far pair and product $z\notin 2\mathbb Z$. Use a far entry that is already non-even, or use a nonzero even far entry followed by enough copies of any nonintegral entry. For dyadic rationals the latter eventually gives a negative two-adic valuation.

In the second case the prefix makes **every** continuation a far pair. Apply the sampling bound to $z A^{\otimes k}$ with length-zero labels, reducing the common diagonal modulo two. Now $D=N^k\operatorname{dist}(z,2\mathbb Z)^2$, the denominator has $O(k+1)$ bits, rank is at most $r^k$, and $F\le2^{o(k)}(\sum h)^k$ after absorbing the fixed prefix. Taking roots in $D^2\le(2D+32F)R$ gives $N^2\le r\max(N,\sum h)=r\sum h$.

Suppose the proposed bound on the product weights uses real symmetric matrices $K,H$ with $H\ge h$ entrywise, $K\pm H$ positive semidefinite, $K$ zero on far pairs, and constant diagonal $\gamma$. These assumptions give $K^{\otimes k}\succeq H^{\otimes k}$ by expanding in $K+H,K-H$. The code restriction of $K^{\otimes k}$ is diagonal, so this would pay $\gamma$ per block in (3). But $\gamma\ge1$, and in the prefix case
$$
N^2/r\le\sum h\le\mathbf1^\top K\mathbf1\le N^2\gamma/\theta^m.
$$
For the last inequality, let $c=\cos(\pi/7)$ and $D_1(i,j)=1+\cos(6\pi(i-j)/7)/c$. Then $D_1\succeq J$, the all-ones matrix, by a two-dimensional Gram representation of the cosine term. It vanishes at steps $\pm1$ and its diagonal is $7/\theta$. Pair $K\succeq0$ with $D_1^{\otimes m}\succeq J$ to obtain the claim, since all off-diagonal products vanish. Either case forces $r\gamma\ge\theta^m$. This last obstruction is a mathematical argument for the specified product comparator, not a restriction on general code-dependent estimates.

## Exact decoder replay

The [replay](disjoint-boxes/tensor_cuts.py) sends 14 bits via seven edge labels. It enumerates all 16,384 inputs in three cases. For the $1/8$ drift the squared error per bit is $5/32$ and the exact worst bit error rate is $3/256$. In the weak-signal case a diagonal of $1/256$ is amplified by 16 on each side and decoded without error. Divisible terms exceed $10^{90}$ in magnitude. All decisions and ranks use integers or rationals. See [the resulting counts](disjoint-boxes/tensor-cuts-replay.json).
