# Repeated dyadic tests with code-dependent errors

The [arithmetic tensor argument](TENSOR-ERRORS.md) leaves open whether the errors need only be small on the code itself. Here is a limitation on using [projected pair counts](PAIR-CYLINDERS.md) to prove such an estimate. It applies directly to the squared distances of products from even integers. No factorization of the error majorant is required.

Let $N=7^m$, and let $A$ be a dyadic matrix on $m$-letter words with diagonal one, common denominator $2^b$, and rank $r$. Assume $m\ge1$. At length $n=mk$ use the actual nonnegative weights
$$
 W_k(x,y)=1_{\text{far}(x,y)}\,
    \operatorname{dist}\left(\prod_{i=1}^k A_{x_i y_i},2\mathbb Z\right)^2.
$$
Here $x_i,y_i$ are blocks of length $m$. The prefix $1_{\text{far}}$ tests the whole word pair. The procedure would bound the energy on a code $C$ by maximizing $\langle X,W_k\rangle$ over the pair relaxation. For a genuine code matrix this is $\sum_{x,y\in C} W_k(x,y)/|C|$. The sampling bound of [the error note](TENSOR-ERRORS.md) gives
$$
 |C|\le (bk+1)r^k\big(2+32\langle X_C,W_k\rangle\big).
$$

**Result.** Let $Z$ be the best separate upper bound in the [pair theorem](PAIR-CYLINDERS.md) at length $mk$. Either $r\ge(7/2)^m$, or there is a constant $c_A>0$ such that for every sufficiently large $k$ the same feasible full-domain matrix $X$ of score at least $3Z/4$ satisfies
$$
 (bk+1)r^k\langle X,W_k\rangle\ \ge\ c_A Z.
$$
Thus a uniform energy upper bound proved with this relaxation cannot supply a new exponential saving by the displayed sampling inequality. This result concerns a fixed repeated matrix. It does not establish feasibility after adding exact rank inequalities to the program, or rule out energy estimates based on features specific to genuine codes.

## Counting all separating coordinates

Let $L=7^n$ for a general positive length $n$. The witness in the [pair theorem](PAIR-CYLINDERS.md) satisfies
$$
 2n L^2 X_{xy}\ge Z\ \#\{i:x_i-y_i\notin\{0,1,-1\}\}. \tag{1}
$$
In the first-coordinate recurrence, each such coordinate contributes at least $(2/3)u^n$ before averaging, since $3D(t)\ge2u$ on the four separated letters. Multiply by $\eta/L=3Z/(4\tau^n L)$. For a nonnegative weight $W$ let $W^{[i]}$ be its restriction to pairs separated at position $i$. For any set of distinct positions $J$ this gives
$$
 Z\sum_{i\in J}\sum_{x,y}W^{[i]}(x,y)
 \le 2n L^2\langle X,W\rangle. \tag{2}
$$
The same pair may contribute at more than one marked position.

## A far rectangle

Take a dyadic matrix $B$ on $\ell$ labels with denominator $2^q$ and rank at most $R$. Suppose each diagonal entry has distance $\delta$ from the even integers. Then
$$
 \ell^2\delta^4\le 32(q+1)R\sum_{x,y}\operatorname{dist}(B_{xy},2\mathbb Z)^2. \tag{3}
$$
Indeed use [TensorSampling.robust_rank](disjoint-boxes/TensorSampling.lean) with length-zero labels, diagonal signals in $[-1,1]$ given by the signed residues, and errors only off the diagonal. The factor $2\ell\delta^2+32F$ is at most 32 times the complete squared error including the diagonal. The same conclusion holds when the cost on a rectangle dominates these squared distances entrywise.

If every far entry of $A$ vanishes, the exact fitting rank bound gives $r\ge(7/2)^m$. If all entries are integral and all far entries even, reduction modulo two gives the same bound. The [exact tensor result](TENSOR-FUSION.md) includes these two-site tests, and reduction cannot increase the rank of an integer matrix.

In all other cases fix a finite list of $t$ pairs of blocks, including a far pair, whose product $z$ has distance $\delta>0$ from $2\mathbb Z$. A single far entry outside $2\mathbb Z$ suffices. Otherwise multiply a nonzero even far entry by sufficiently many copies of any nonintegral entry. The product eventually has negative two-adic valuation.

Place the fixed list in $t$ specified block positions of the $k$-fold product and allow all remaining row and column labels. This rectangle has matrix $zA^{\otimes(k-t)}$, rank at most $r^{k-t}$, denominator dividing $2^{bk}$, and diagonal entries $z$. Mark a separating letter of the fixed far pair. Every entry of this rectangle appears in the weight restricted to that position. Repeat for each of the $k$ cyclic placements of the list. The $k$ marked letters are distinct even when rectangles overlap. Equations (2) and (3) give
$$
 Z k N^{2(k-t)}\delta^4
 \le 64mkN^{2k}(bk+1)r^{k-t}\langle X,W_k\rangle.
$$
Thus $c_A=\delta^4 r^t/(64mN^{2t})$ works for $k\ge t$. The distinct-position count removes the extra length factor that using a single rectangle would cost.

[PairEnergy.rectangle](disjoint-boxes/PairEnergy.lean) formalizes the general signed-residue estimate for embedded rectangles, with the actual fit and entrywise cost supplied. [PairSlices](disjoint-boxes/PairSlices.lean) proves (1), (2) and the combined bound given the rectangle inequalities. The selection of a dyadic list, tensor-rank evaluation and cyclic placements above are mathematical arguments in this note.
