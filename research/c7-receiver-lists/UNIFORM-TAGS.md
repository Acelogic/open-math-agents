# Uniform local statistics at the same Shannon capacity

Let $C$ be a set of words over $\mathbb F_7$ where distinct words have circular distance at least two in some position. Say that $C$ has **strength $t$** if the projection of its uniform distribution onto every set of at most $t$ positions is uniform. This is the usual orthogonal-array definition. It concerns the columns. Exact balance of the seven letter counts in each row is a different requirement.

There are two reductions here for the [Shannon capacity of the seven-cycle](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1).

* The supremum of the exponential rates of codes of strength two equals the ordinary Shannon capacity. This remains true when the prescribed strength is **any sublinear function of length**, in the sense of limsup growth.
* For the strict gap it would suffice to handle a **fixed positive fraction** of positions. For every sufficiently large integer $q$, consider lengths $N=2193000q$. It suffices to bound all strength-$40q$ codes at those lengths by $7^{1351500q}$. This is strength $N/54825$ and the bound is $7^{53N/86}$. It even suffices to handle the special codes with a group of translations described below. **This last upper bound is open.**

The second reduction gives a precise conditional conclusion. Such a bound would imply
$$
 \Theta(C_7)\le 7^{1351216/2192470}<3.3176665<
 \frac{7\cos(\pi/7)}{1+\cos(\pi/7)}.
$$
No independence assumption among the rows of an arbitrary initial code is needed.

## A short tag and a counterexample to taking products

Take the five-letter code from [the uniform-pair theorem](UNIFORM-FIVE.md),
$$
 T(a,b,c)=(a,b,c,a+b+3c,2a+4b+c).
$$
Concatenate $r$ independent copies to get a tag on a key $s\in\mathbb F_7^{3r}$. All $5r$ columns are nonzero and pairwise nonproportional. Choose another $n$ such columns, avoiding the tag directions. This is possible if
$$
                 n+5r\le (7^{3r}-1)/6.
$$
Write $Ps$ for their values and $Ts$ for the tag. Replace any length-$n$ code $C$ by
$$
          D=\{(x+Ps,Ts):x\in C,\ s\in\mathbb F_7^{3r}\}.
$$
Different keys separate in the tag. At equal keys the original difference is unchanged. Hence $|D|=343^r|C|$. For fixed $x$, any pair of columns maps $s$ onto the entire plane with equal fibers. Averaging over $x$ preserves uniformity. One may take $r=O(\log(n+1))$. Applying this to arbitrarily large powers of a single code proves the capacity statement at strength two.

For example use the [367-word code](disjoint-boxes/pair-five.txt), one copy of $T$, and the five additional forms $b+jc$ for $j=1,\dots,5$. There are **125,881** words at length ten. In each of the 45 column pairs each of the 49 pairs of symbols occurs exactly 2,569 times. The product of two largest five-letter codes of strength two has only $343^2=117,649$ words. Thus the sharp five-letter upper bound cannot be iterated by dividing words into five-letter pieces.

[The direct replay](disjoint-boxes/uniform_tags.py) enumerates every row and every two-column histogram. It checks all pairs by the two separation cases, testing 67,161 pairs in the initial code and 58,653 pairs of keys. Together they cover $343\binom{367}{2}+367^2\binom{343}{2}=7,922,950,140$ pairs of new words.

## Arbitrary sublinear strength

Here and below use $k$ key symbols, $m$ tag positions and $n$ original positions, with $N=n+m$. The two required properties of the linear map $s\mapsto(Ps,Ts)$ are

1. $Ts$ has a symbol outside $\{0,1,-1\}$ for every nonzero $s$.
2. Any at most $t$ columns of the array of linear forms are linearly independent.

The first property gives separation. The second makes the restriction to each such set of positions surjective, so every assignment occurs equally often. Equivalently the linear subspace has dual distance greater than $t$, a [standard characterization of linear orthogonal arrays](https://wires.onlinelibrary.wiley.com/doi/10.1002/wics.70029). The new code is a disjoint union of translates of this subspace. It is invariant under translation by every one of its vectors. In particular, on any $t$ positions one can realize every prescribed translation by a permutation of the whole code.

For independent uniformly random columns, a union bound puts the failure probability at most
$$
 (7^k-1)(3/7)^m+7^{-k}V(N,t),\qquad
 V(N,t)=\sum_{j=1}^t\binom Nj 6^j. \tag{1}
$$
A fixed nonzero key has independent random letters on the tag. For a fixed nonzero relation with support of size at most $t$, the combination of columns is uniform in $\mathbb F_7^k$. No independence of the failure events is assumed.

To handle any integer $t(N)=o(N)$, start with $n$ original symbols. Put $u=\max(1,\max_{n\le d\le 2n}t(d))$, so $u=o(n)$. Take $k=\lceil\log_7(4V(2n,u))\rceil$ and $m=3k$. Indeed $V(2n,u)\le (12en/u)^u$ by evaluating $(1+6z)^{2n}$ at $z=u/(12n)$ and retaining the terms through degree $u$. Thus $k=o(n)$ and $n+m\le2n$ eventually. The second term of (1) is at most $1/4$ and the first is bounded by $(27/49)^k$. This proves the claim by taking powers of the original code. One may discard the additional factor $7^k$ in its size when taking growth rates.

## Linear strength with a smaller tag

The following construction has exact integer parameters for all $q\ge4$.

| Quantity | Number of symbols |
|---|---:|
| Original length | $2192470q$ |
| Final length | $2193000q$ |
| Strength | $40q$ |
| Tag length | $530q$ |
| Key dimension | $284q$ |

For $0<z\le1$ we use $V(d,t)\le z^{-t}(1+6z)^d$. Set $t=40q$ throughout.

**First tag.** Choose $205q$ columns on $89q$ key symbols. Put $z=4/99$, so $1+6z=41/33$. By (1) with no original positions, the probability of failure is at most $p^q+r^q$ where
$$
 p=7^{89}(3/7)^{205}<61/100,\qquad
 r=(41/33)^{205}(99/4)^{40}/7^{89}<3/4 .
$$
Their fourth powers sum to less than one.

**Successive five-letter tags.** Repeat $65q$ times. At step $j+1$, with $0\le j<65q$, append three new key symbols and five new positions. In these positions put $T$ of the three new symbols plus five random linear forms on the preceding $89q+3j$ key symbols. All preceding positions ignore the three new symbols. A nonzero key is separated at its first nonzero block.

The old columns are already good. A relation involving at least one new column gives a nontrivial combination of the new independent random forms on the previous key space. Even if its last three entries vanish, its probability of vanishing on the preceding space is $7^{-89q-3j}$. Thus the probability of any new relation on at most $t$ positions is at most
$$
 r^q(41/33)^5\left(\frac{(41/33)^5}{7^3}\right)^j <1.
$$
The bound holds at $q=4,j=0$ and decreases in both parameters. Choose a successful extension at **each** step. This gives $205q+5\cdot65q=530q$ tag positions and $89q+3\cdot65q=284q$ key symbols.

**Original positions.** Choose all $2192470q$ remaining columns independently on the whole key space. Relations supported in the tag alone were excluded already. Every other proposed relation has probability $7^{-284q}$. With $z=1/(6\cdot54825)$ the union bound is at most
$$
 \frac{V(2193000q,40q)}{7^{284q}}
 \le\left(\frac{(6\cdot54825\cdot 11/4)^{40}}{7^{284}}\right)^q
 < (1/50)^q .
$$
Here $(1+1/54825)^{54825}\le e<11/4$. The last inequality follows by bounding the exponential series from its fourth order on by a geometric tail of ratio $1/5$.

This proves the two required properties. For every initial code $C$ at the stated original length we get a strength-$40q$ code with exactly $7^{284q}|C|$ words. The maps can be chosen without knowing $C$.

## Implication for the open upper bound

Suppose the stated bound on the lifted codes holds for all sufficiently large $q$. For any nonempty length-$d$ code of size $M$ with $d>0$, use $q$ an arbitrarily large multiple of $d$. Taking $2192470q/d$ copies of the code and applying the construction gives
$$
            7^{284q}M^{2192470q/d}\le7^{1351500q}.
$$
Taking roots gives the claimed capacity bound, with no rounding loss. The reduction needs only an unbounded set of eligible $q$ divisible by each fixed $d$.

The [integer check](disjoint-boxes/uniform-tags.json) records a lower bound for $(3.3176665)^{2192470}/7^{1351216}$ above 1.37, obtained by binary powering with downward rounding. For the comparison with Lovász theta it uses $0.90096886<\cos(\pi/7)$, checked by the sign of $8x^3-4x^2-4x+1$ on its increasing branch above $3/4$.

Uniformity across columns is compatible with a large collection of codes. It cannot be imposed on the **same** nonempty exact row-balanced code even at strength two. Under strength two the count of any particular letter in a random row has variance $6N/49$, whereas exact row balance makes this count constant. The reduction first bounds ordinary capacity. This suffices for the balanced target.

## Verification

[UniformTags](disjoint-boxes/UniformTags.lean) proves separation, exact cardinality and uniformity from a separating linear tag and surjectivity on each selected set. [UniformMasks](disjoint-boxes/UniformMasks.lean) gives a logarithmic construction using two distinguished blocks and one scalar from each other block. [UniformRates](disjoint-boxes/UniformRates.lean) proves the strength-two transfer at every length by taking powers. The probabilistic existence proof at linear strength is a mathematical argument above. The executable checks the constants. It does not enumerate the random matrices.

Run `python3 -I disjoint-boxes/uniform_tags.py` and compare with [the receipt](disjoint-boxes/uniform-tags.json). The [combined replay](disjoint-boxes/uniform_verify.py) also rebuilds the Lean files.
