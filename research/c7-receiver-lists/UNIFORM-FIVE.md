# Five-letter codes on the seven-cycle with uniform pairs

**Theorem (computer-assisted).** Among length-five zero-error codes on the seven-cycle in which every two positions display every ordered pair of letters equally often, the largest size is **343**.

The alphabet is $\mathbb Z/7$. Two letters are near if their difference is $0,1,-1$. Every two distinct messages must be far in at least one position. The extra hypothesis is the orthogonal-array condition of strength two. The [367-word construction of Polak and Schrijver](https://arxiv.org/abs/1808.07438) does not satisfy it, since $49\nmid367$. A [tag construction](UNIFORM-TAGS.md) shows that this sharp bound fails to multiply across blocks. It also gives a reduction to codes with uniform projections onto a linear number of positions. The [strict Shannon capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open.

We use the four-letter bound $\alpha_4\le112$ of [O’Neill, Kirkby, Astra and Fable](https://charlesponeill.com/maths-releases/seven-cycle-five/). All subsequent numerical tests can be replayed from the [source and data](disjoint-boxes/uniform). The lower bound and some reductions have [Lean proofs](#verification). The large upper-bound computations are outside the Lean kernel.

## Construction and first reductions

Use all $7^3$ choices of $a,b,c$ in
$$
  (a,b,c,a+b+3c,2a+4b+c).
$$
Any two of the five linear forms have rank two, so each ordered pair occurs seven times. To check separation, the first three differences would all have to be in $\{0,1,-1\}$. Among those 27 differences only the zero difference gives two near check symbols. One can also verify the 58,653 unordered pairs directly.

Call the restriction to two adjacent values of one coordinate, followed by deletion of that coordinate, a **band**. Projection is injective on the restriction and the result is still a code. The seven bands in one direction cover each word twice. Therefore $2|C|\le7\cdot112$. Since $49\mid|C|$, the only remaining possibility above 343 is 392.

Suppose $|C|=392$. Every band has size 112. In particular two words cannot differ by three at just one position. Otherwise rotate and reflect their letters there to $0,3$. Their common projection can be added to the band on $1,2$, since every competing word there must be separated from one of the original two on another position. This would give 113.

Each pair of letter values in two specified positions occurs eight times. In any band $Q$ of size 112, each remaining letter occurs 16 times in its position, and each further band has size 32. We call these three-dimensional codes **double bands**. They have 490 indices, one per choice of two positions and two band starts. Distinct indices can give identical codes.

Fix the first band and move the second one from $r,r+1$ to $r+1,r+2$. Write $A,B$ for the two double bands, $H$ for the projected middle layer, and $e=|A\cap B|-16$. The three layers of $Q$ are
$$
                      A\setminus H,\quad H,\quad B\setminus H.
$$
They have size 16 each. The extra $e$ overlapping points come from the two outer layers. There are $5\cdot4\cdot7^2=980$ transitions, including all choices of which coordinate moves. Each endpoint is distributed uniformly on the 490 indices.

Write $t,u$ for the numbers of unordered pairs of words in $C$ with sorted circular distances $00002,00012$. Then
$$
                        \sum e=8t+u.
$$
The position that moves must have distance two, with a unique directed start. All positions outside the two restricted ones must agree. In the first case any of four stationary coordinates works at either of two starts. In the second case the stationary position and its start are forced.

## A numerical test on consecutive bands

The [weight file](disjoint-boxes/uniform/rate.txt) defines a rational number $q(D)$ for each three-dimensional 32-set. We prove
$$
  \mathbb E\,[q(A)+(17/10)e]
  \ \le\ \frac{93750000005511}{62500000000000}\ <\ \frac{33}{20}. \tag{1}
$$
The mean is over the 980 transitions. By equality of the two endpoint distributions, some transition satisfies
$$
                  q(A)+q(B)+(17/5)e\le33/10. \tag{2}
$$
The finite search below excludes every such transition. There are two distinct parts to this proof. The certificate for (1) deals only with triples of words. The crossing argument for (2) requires agreement of several bands of the same code.

### Labels and weights

All triples are ordered, with repetitions allowed. At one coordinate of a triple $(x,y,z)$ put $d=y-x$, $f=z-x$. If $d=0$ the label is the circular size of $f$ in $0,1,2,3$. Otherwise reflect both offsets, when necessary, to put $d$ in $1,2,3$. Use the digit $4+7(d-1)+f$ with the resulting $f$ in $0,\dots,6$. Sort the digits across coordinates. This is the **ordered label**. It retains the order of the three words. For a **folded label**, minimize lexicographically over all six permutations of the three words.

Retain labels for which each pair of words coincides or has a coordinate of distance at least two. In dimension five reject single-coordinate distance three as proved above. There are 109,574 ordered and 18,897 folded labels in dimension five. In dimension three there are 423 folded labels. The first number of the weight file is $\beta$, followed by $W_j$ in increasing order of the folded three-dimensional labels. With $P=10^{12}$ define
$$
 q(D)=\frac{1}{P}\left(\frac1{32}\sum_{x,y,z\in D} W_{j(x,y,z)}-\beta\right).
$$

### The exact certificate for (1)

The method uses three-point counts, as in [Gijswijt, Schrijver and Tanaka](https://ir.cwi.nl/pub/13374). The following verification needs no numerical optimizer.

For each ordered label $k$ put $x_k=\#\{(x,y,z)\in C^3:\mathrm{label}=k\}/392$. All ordered labels with the same fold have equal counts by permuting the words. When combining coefficients, add the coefficient for each **distinct** ordered label once. Write $d(k)$ for the sorted circular distances of the first two words, and $y_p$ for their ordered count at distance pattern $p$, divided by 392. Thus $y_p=x_{k(p)}$ where the third word equals the first. In particular $y_{00002}=2t/392$ and $y_{00012}=2u/392$.

A digit $l$ admits $\rho(l)$ adjacent bands containing all three letters, where $\rho(0)=2$, $\rho(1)=\rho(4)=\rho(5)=1$, and the other values are zero. The mean on the left of (1), plus $\beta/P$, is the linear form
$$
 \sum_k x_k\frac1{40P}
       \sum_{i<j}\rho(k_i)\rho(k_j)W_{\mathrm{fold}(k\setminus\{i,j\})}
       +\frac{136}{50}y_{00002}+\frac{17}{50}y_{00012}.
$$
Omit zero summands before looking up a weight. The factor $1/40$ is $392/(490\cdot32)$. The terms in $y$ use the overlap identity above.

We add multiples of the following identities $Ax=b$. The [multipliers](disjoint-boxes/uniform/eqterms.txt) have denominator $10^{16}$, in the order specified in [checkprice.py](disjoint-boxes/uniform/checkprice.py). Start with $x_{0^5}=1$, $\sum_p y_p=392$. For each $p$ use $\sum_{d(k)=p} x_k=392y_p$, then one- and two-position equations.

For fixed first-pair distances at one or two **ordered distinct** slots, prescribe the digit at each selected slot. The slots with equal first-pair distances need not be given an intrinsic order. Sum over all ways of selecting them. On the left, count how many selections realize the prescribed digits at each $k$ with $d(k)=p$, multiply by $x_k$ and sum. On the right use
$$
   y_p \cdot \#\{\text{selections with the prescribed first-pair distances}\}
       \cdot (56\ \text{or}\ 8)\cdot 2^b ,
$$
where $b$ counts slots having first distance zero and nonzero second offset. These slots have two possible third letters. All others have one after fixing the first pair. The factors 56 and 8 count third words with specified letters on one and two positions. For equal first-pair distances the reversed order of two different prescribed digits gives the same equation, so include it only once. There are 7,073 multipliers in all.

Finally, [the square coefficients](disjoint-boxes/uniform/powers.txt.gz) list integers for **all** 118,755 nondecreasing five-digit lists on $0,\dots,24$, in lexicographic order, including invalid labels. Define $B_{v,w}$ for $v,w\in(\mathbb Z/7)^5$ by the entry at the ordered label of $(0,v,w)$ divided by $10^{14}$. For $k$ represented by $(0,v,z)$ put $G_k=\sum_w B_{v,w} B_{z,w}$. Simultaneously permuting and reflecting coordinates merely reindexes this sum. In particular
$$
 \sum_k G_kx_k
 = \frac1{392}\sum_{a\in C}\sum_w\left(\sum_{b\in C} B_{b-a,w}\right)^2\ge0.
$$

Add this nonnegative term and the signed multiple $\lambda^\top Ax$ to the stated linear form. At denominator $10^{28}$ the **largest** folded coefficient is $-39683413867453806152$. The first checker sums the ordered coefficients. The second evaluates the six orderings of a triple directly, correcting for the common repetition factor. Both give the same maximum. Hence the left side of (1) is at most $-\beta/P-\lambda^\top b$, the rational in (1). The scalar products use 16,807 terms of absolute size below $(2\cdot10^{14})^2$ in signed 128-bit arithmetic. The rest of the certificate check uses arbitrary-precision integers.
## Excluding the transitions

### Enumerating 32-sets in three dimensions

For a planar code the sum over seven consecutive row pairs is twice the size, with at most three points per pair. Hence its size is at most ten. In a 32-set on three coordinates the band sizes on each axis sum to 64. Their deficits from ten sum to six, so some band has size ten. Each layer contains at least two points, since the other six layers split into three bands. It contains at most eight by pairing with a neighbor.

The first builder, [catalog.cpp](disjoint-boxes/uniform/catalog.cpp), adapts [the MIT-licensed atlas](https://github.com/charlieoneill11/maths-releases/tree/df499d7f102b99d02b0d596fc01eeff966f0b902/seven-cycle-five/code/round25/multiplicities/atlas). It enumerates all compositions of the deficit. The layer heights are forced since the cycle is odd. Keep a lexicographically greatest sequence of band sizes over the 42 choices of axis, sign and start. It starts with ten. Split a normalized planar ten-set into the specified first two layers and choose subsequent layers from the complement of the preceding closed neighborhood. For a full band one can equivalently look up the complement in each containing ten-set. Closing the cycle checks the last layer against the first.

For pruning, on a transverse band the occupied sites in each layer form an independent subset of a seven-cycle. A path recurrence bounds the maximum number of additional sites between the current layer and the first layer with the prescribed number of layers still missing. If the sum of these upper bounds plus the current counts is below 64 in either direction, completion is impossible. All ties in the oriented comparison are checked at the end, including every plane symmetry that normalizes the ten-set. Summing orbit sizes gives the labelled count.

The [second builder](disjoint-boxes/uniform/second_catalog.cpp) uses a different order on height profiles, normalizes with a different convention and fills the remaining arc from both ends. Normalizing and sorting the first list in the second convention gives byte-identical lists. The control at size 33 uses total deficit four.

| Size | Classes | Labelled sets |
|---:|---:|---:|
| 33 | 1,016 | 16,672,544 |
| 32 | 7,266,200 | 119,617,597,736 |

### Aligning the two endpoints

[prices.cpp](disjoint-boxes/uniform/prices.cpp) computes $32Pq$ directly from every set. It counts each unordered distinct triple six times, the six nonconstant triples of each two-set together and each constant triple once. It retains the 148,521 sets with $q+q_{\min}\le 33/10$. The smallest numerator is $-253305911060316$, so (2) requires $e\le5$.

[hunt.cpp](disjoint-boxes/uniform/hunt.cpp) takes unordered pairs of retained classes, including equal classes. Reversing the three layers interchanges the endpoints. A joint symmetry can put the second endpoint in its stored position. The relative motion of the first ranges over all $3!\cdot 2^3\cdot7^3=16,464$ possibilities. For intersection size $16+e$ with (2) valid, take every choice of 16 points in the intersection for $H$.

For each of the other three axes in $Q$, take every adjacent pair of levels. Restrict the three layers to this band and delete that axis. The result must appear as three consecutive layers of some 32-set. [The lookup](disjoint-boxes/uniform/crossings.hpp) includes all three directions and all seven centers of every catalogue entry. It normalizes the middle plane under the planar symmetries, uses all tied normalizers on the ends and allows reversal. A collision of two stored fingerprints could only let an additional candidate through.

| $e$ | Eligible class pairs before alignment | Aligned intersections | Middle-layer choices | Passing all 21 lookups |
|---:|---:|---:|---:|---:|
| 0 | 11,196,294 | 12,267,128 | 12,267,128 | 6 |
| 1 | 1,439,842 | 928,672 | 15,787,424 | 6 |
| 2 | 144,133 | 56,590 | 8,658,270 | 0 |
| 3 | 10,768 | 2,646 | 2,563,974 | 0 |
| 4 | 534 | 96 | 465,120 | 0 |
| 5 | 15 | 4 | 81,396 | 0 |

### The last twelve

Write the four positions as $X,Y,Z,W$, with the layers fixed on $X=0,1,2$. The [last computation](disjoint-boxes/uniform/finish.cpp) takes bands on $Y=0,1$ and $Z=s,s+1$ for $s=1$ or $4$. For each band it constructs every completion to a 32-set. Choose layers 3 and 6 independently subject to their known neighbors, then take an independent planar set for the union of layers 4 and 5. Split it in all ways compatible with layers 3 and 6. All layer sizes are between two and eight and each adjacent sum is at most ten.

Each completion reports the set of $(X,W)$ with $X=3,4,5,6$ that remain after also imposing the other band. An actual common extension would give the same report from both sides. In each of the twelve cases at least one of the two choices of $s$ gives **disjoint** report families, even though both families are nonempty. The [receipt](disjoint-boxes/uniform/replay.json) records their sizes. This excludes all 39,823,312 choices, proving the theorem.

## Verification

Use Python 3.11 or later with assertions and a 64-bit C++17 compiler with `__int128` and the usual bit-count builtins. All files are rebuilt in temporary directories. The full search takes appreciably longer than the arithmetic check. From the published research directory run

```sh
CXX=clang++ python3 -I disjoint-boxes/uniform/replay.py --short
CXX=clang++ python3 -I disjoint-boxes/uniform/replay.py --independent > uniform-new.json
cmp disjoint-boxes/uniform/replay.json uniform-new.json
```

The first line checks the construction and (1). The second also regenerates both catalogues and repeats the entire search. The two Gram implementations use different coordinate orders and sign conventions. [othergram.cpp](disjoint-boxes/uniform/othergram.cpp) and [otherprice.py](disjoint-boxes/uniform/otherprice.py) run in the combined check below.

With Lean 4.33.1 and mathlib on `LEAN_PATH` run

```sh
CXX=clang++ python3 -I disjoint-boxes/uniform_verify.py > uniform-current.json
cmp disjoint-boxes/uniform-checks.json uniform-current.json
```

Add `--redo` just after the script name to recompute the full search as well. Without that flag the combined check verifies the hashes of the recorded search, both integer checks and all Lean proofs.

* [UniformFive](disjoint-boxes/UniformFive.lean) verifies the 343-word witness, the uniform multiple of 49 and the reduction to index eight.
* [UniformBands](disjoint-boxes/UniformBands.lean) formalizes puncturing an adjacent pair, saturation and a conditional implication for the unrestricted question. If every 112-set in four dimensions has 16 words at each level and the index-eight case is excluded, then $\alpha_5\le391$. The 112-set hypothesis is **not used** to prove the uniform result.
* [UniformLocal](disjoint-boxes/UniformLocal.lean) proves the single-distance-three exclusion and the sizes of transverse bands.
* [UniformEnergy](disjoint-boxes/UniformEnergy.lean) checks the algebra of the Gram sum, symmetrization over the six orders, signed charges and the inference from a mean to an adjacent pair.

The four modules above contain 50 checked declarations. Another 26 in the [tag argument](UNIFORM-TAGS.md) are rebuilt by the same command. The formal verification leaves the four-letter cap, the instantiation of the label identities and the exhaustive exclusions external. No statement here assumes an upper bound on arbitrary powers from one finite block.
