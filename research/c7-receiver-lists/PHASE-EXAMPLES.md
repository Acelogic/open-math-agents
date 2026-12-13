# Limits of the simultaneous grid condition

The [grid theorem](PHASE-GRIDS.md) gives one large relative subset of the received words. Every grid meeting that subset has a full projection on more than $11k/3$ positions, including more than $7k/6$ of the $53k$ data positions and more than $k/12$ of the $33k$ check positions. These conclusions can all hold at much lower rates. We give two examples, including one with exactly balanced messages. The examples do **not** meet the size hypothesis $7^{53k}$ or encode every possible data word.

## Six words suffice as a building block

Use the two-letter code
$$
 (1,4),(3,4),(4,1),(4,6),(5,3),(6,5).
$$
Among its 24 possible received words are all 12 points of the cross
$$
 E=\{(a,b):\text{exactly one of }a,b\text{ equals }5\}.
$$
The indicator of $E$ is $\delta_5(a)+\delta_5(b)$ in the binary field. Thus its sum against $g_1(a)g_2(b)$ vanishes whenever both one-letter functions have even sum.

Put $8k$ independent copies of this code in the first group and $k$ in the second. Fix all unused transmitted letters. This gives $6^{9k}$ messages of length $86k$, at rate $6^{9/86}<1.207$. Retain exactly the received words with more than $10k/3$ cross memberships in the first group and more than $k/3$ in the second.

Each product test in the three budget families has even sum on the retained set. Indeed, partition that set by the exact list of cross memberships. Each part is a Cartesian product. A test with too few pins in one group has a cross factor untouched by any pin there. If the total number of pins is too small, the same holds on the union. That factor forces the product sum to vanish. By the minimal-pin proof all the projection conclusions follow.

Under the uniform distribution on received words the cross events are independent with probability $1/2$. For a binomial count $Y$ on $m$ copies and $0<q<1$, the probability of $Y\le t$ is at most $q^{-t}((1+q)/2)^m$. Take $q=2/3$ and $1/2$ for the two groups respectively. Their two failure probabilities are bounded by the $k$th powers of
$$
 (5/6)^8(3/2)^{10/3},\qquad (3/4)2^{1/3}.
$$
Both bases are below $20/21$, so the combined deletion fraction is at most $2(20/21)^k$.

## Balanced words at lengths $7j!$

Let $k$ be a positive multiple of seven, and later take it large. Use $8k$ independent copies of the [367-message five-letter code](https://arxiv.org/abs/1808.07438) in the first group and $5k$ in the second. This occupies $40k$ and $25k$ positions respectively. Fill the remaining $13k$ and $8k$ positions by fixed words balanced within each part. The total length is $86k$, including $7j!$ for all sufficiently large $j$ by taking $k=7j!/86$.

In each group of active blocks split the copies into seven equal subgroups of size $m$. Use all seven rotations, adding $s$ to every transmitted letter in subgroup $s$. Within each subgroup require the same frequency vector of the underlying 367 messages before rotation. Choose a frequency vector of maximum multiplicity for that group size. Summing across the seven subgroups now gives the same count of every letter. Both parts are individually balanced. Rotation and deleting messages preserve separation.

There are at most $(m+1)^{367}$ frequency vectors per subgroup. The balanced choice therefore keeps a fraction at least $1/F$ of the original messages and of their disjoint output boxes, with
$$
 F=(1+8k/7)^{7\cdot367}(1+5k/7)^{7\cdot367}\le(2k)^{5138}.
$$
The rate tends to $367^{13/86}<2.442$.

### Rank cost after limiting the messages

On the 11,744 output points of one five-letter block, the space of products of even-sum one-letter tests has span of dimension at most $6^5=7776$. Extend that space to dimension 7776 and then to a basis of all functions. This leaves 3968 extra basis vectors. The same argument works on every rotated block.

A product test with at most $t$ pins in a designated group of coordinates needs extra basis vectors on at most $t$ of the active blocks there. On the unused coordinates allow unrestricted functions. Thus, on the output set before balancing, the dimension of the span of such tests divided by the output volume is at most
$$
 \sum_{i\le t}\binom{N}{i}p^i(1-p)^{N-i},
 \qquad p=3968/11744,
$$
where $N$ counts the active blocks in the designated group. This follows by counting product basis vectors. It does not assume independent pin choices. Restricting to the balanced subset cannot increase dimension, and costs a factor of at most $F$ in the relative bound.

For the three rows in the next table the upper bound $(1-p+pq)^N q^{-t}$ is below $(11/12)^k$.

| Group | $N$ | $t$ before rounding down | $q$ |
|---|---:|---:|---:|
| All | $13k$ | $11k/3$ | $3/4$ |
| Data | $8k$ | $7k/6$ | $1/3$ |
| Checks | $5k$ | $k/12$ | $1/10$ |

Apply the maximal parity subset argument to the union of the three test spaces restricted to the balanced output set. Its deletion fraction is at most $3F(11/12)^k$. For all sufficiently large $k$ this is at most $3(20/21)^k$. One explicit sufficient threshold is $k\ge10^8$. Indeed $(2k)^{5138}\le (80/77)^k$ there. At $10^8$ use $2k<2^{28}$ and $(80/77)^{20}>2$ with $28\cdot5138<10^8/20$. For the induction step use $(1+1/k)^{5138}\le k/(k-5138)<80/77$, from the geometric series.

Thus even exact balance and all three simultaneous projection requirements with the same retained fraction allow a rate below three. This leaves open whether the rate hypothesis, the full family of data words or additional consistency conditions yield a contradiction.

## Arithmetic checks

The [replay](disjoint-boxes/phase_walks.py) checks the cross, the rate comparisons, all rational inequalities after clearing fractional exponents, and the sufficient threshold. It also computes binary ranks directly. On the five-letter [input](disjoint-boxes/pair-five.txt) the test rank is exactly 7776 with zero pins, and already 11,744 with at most one pin. These two finite ranks are useful checks on extrapolation. The balanced construction uses only the upper bound $6^5$ on the first rank. The two constructions here are written arguments. See the [grid note](PHASE-GRIDS.md) for the formal theorem and replay instructions.
