# Which separating patterns must occur around short walks?

Consider the [systematic reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544). At a positive integer scale $t$, a hypothetical zero-error encoder transmits every raw message $x\in(\mathbb Z/7)^{53t}$ and $33t$ checks $f(x)$. Two messages are **near** if all their letters have cyclic distance at most one. On every near pair form the binary vector
\[
 s(x,y)_i=\mathbf 1\{\text{the cyclic distance between }f_i(x),f_i(y)\text{ is at least two}\}.
\]
Zero error says $s(x,y)\ne0$ for distinct near messages. The label is symmetric and is zero on loops. The **sum of a walk** is the XOR of its edge labels.

**Short walks.** Delete any set of at most $7^{53t}/16384$ messages. In the remaining near graph, the sums of closed walks of length at most seven span a space of codimension **strictly less than $t/154$** in $\mathbb F_2^{33t}$. All the walks needed can pass through one common remaining message. Before any deletion that message may be prescribed arbitrarily. In particular at every scale $1\le t\le154$ the span is the entire space.

**Local triangles.** In *every* product of adjacent raw pairs, the sums of triangles through any prescribed corner span a space of dimension **greater than $27.39t$**. This part concerns the original encoder before deletion.

**Ordinary codes.** For an arbitrary independent seven-cycle code $C$ of length $n$ and size $M>0$, label every pair by its exact set of separating positions. The triangle sums through any chosen word span a space of codimension at most
\[
 \frac{\log(\theta^n/M)}{\log(\theta/2)},\qquad
 \theta=\frac{7\cos(\pi/7)}{1+\cos(\pi/7)} .
\]
In particular the codimension is $o(n)$ on any sequence approaching the Lovász rate. This counts independent sums of triangles, without requiring that each vector itself occurs on one triangle.

These are necessary conditions. The existence of an unrestricted systematic encoder at some positive scale and the [upstream capacity question](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remain unresolved.

## Deleting checks using parity information

Take a set $U$ of raw messages and a rank-$k$ binary linear map $\Phi$ on the checks, with target $\mathbb F_2^k$. Choose $k$ pivot columns $P$ of $\Phi$ and write $J$ for all other check positions. Suppose a function $h:U\to\mathbb F_2^k$ satisfies
\[
 \Phi s(x,y)=h(x)+h(y)
 \quad\text{whenever }x,y\in U\text{ are near and their checks on }J\text{ are near}. \tag{1}
\]
We only need this relation on pairs for which the separating positions lie entirely in $P$.

Within each class of constant $h$, delete all $k$ pivot checks. If a pair is near on the raw and remaining check positions, (1) gives $\Phi s(x,y)=0$. The pivot columns are independent, so $s(x,y)=0$ and $x=y$. Each projected class is an independent code. The finite Lovász bound now gives
\[
 |U|\le 2^k\theta^{86t-k}. \tag{2}
\]
The logic is the same as in [the colour bound](SEPARATOR-COLOURS.md). The binary labels can encode linear combinations involving all the checks.

For ordinary codes, replace the near graph by the complete graph, omit the raw positions, and keep the nonpivot positions. The same reasoning gives $M\le 2^k\theta^{n-k}$ whenever projected labels are differences of vertex labels. For a chosen root $r$ take $\Phi$ with kernel equal to the span of the triangle sums $s(r,x)+s(x,y)+s(y,r)$. Then $k$ is exactly the codimension, and $h(x)=\Phi s(r,x)$ works. This proves the ordinary code result. The connection between cycle sums and vertex signs in one binary dimension is the classical [balance criterion for signed graphs](https://davinci.fmph.uniba.sk/~matok1/diplomovka/sources/Zaslavsky-former.pdf#page=5).

## Three steps from a common message

Any two raw messages can be connected in three near steps by moving all coordinates simultaneously along shortest paths, staying in place when necessary. Fix a root $r$ and a path $p_x$ of three steps from $r$ to each $x\in U$. For a near pair $x,y\in U$, concatenate $p_x$, the edge $xy$ and the reverse of $p_y$. This closed walk has seven steps counting stays.

Take $\Phi$ with kernel the span of the sums of these walks. The value $h(x)$ is the image under $\Phi$ of the sum along $p_x$. The walk equations give (1), so (2) applies. More precisely, for **any** rank-$k$ map and any chosen set of pivots, when $|U|>2^k\theta^{86t-k}$ some walk has nonzero projected sum and its middle edge has all separating positions in the pivots. This follows by applying (2) only to middle edges of that form.

To avoid deleted messages, fix a three-step path from zero to every displacement. Use its translate from $r$ to $x$. For uniform independent $r,x$ the displacement is independent of $r$, so all four vertices of the path are individually uniform. The union bound shows that some surviving root has paths entirely outside the deleted set to a set $U$ of at least $(4095/4096)7^{53t}$ endpoints. This argument also works when some steps are stays. With no deletions every root reaches all endpoints.

Let $a=\theta^{86}/7^{53}>1$. The exact comparison
\[
 (2/\theta)a^{154}<4095/4096
\]
shows that if $k\ge t/154$, then
\[
 2^k\theta^{86t-k}/7^{53t}=(2/\theta)^k a^t
 \le ((2/\theta)a^{154})^k<4095/4096,
\]
contradicting (2). This proves the short-walk statement. As a consequence one can repeatedly find a family of at most $33t$ walks giving the stated rank, remove their vertices and start over while the deletion budget allows. Each family uses at most $231t$ vertices. The resulting families are mutually vertex-disjoint, although walks in a single family can share vertices.

## Triangles inside a raw box

Fix a product of adjacent pairs in the raw coordinates. The $2^{53t}$ messages are pairwise near, so their check words are all distinct and form an independent code of length $33t$. Apply the ordinary triangle result to those words. If the triangle span has codimension $k$, then $2^{53t}\le2^k\theta^{33t-k}$. The exact comparison $2^{561}\theta^{2739}<2^{5300}$ gives $k<5.61t$. This argument applies on every box and to every choice of root.

## A limitation of counting partners alone

The [exact separating set estimate](EXACT-SEPARATORS.md) also forces many partners per word at the proposed rate. A simple product construction illustrates why the multiplicity alone is insufficient. Take the following ten independent two-letter words.
\[
 (0,0),(6,5),(6,3),(5,1),(4,6),(4,4),(3,2),(2,6),(2,4),(1,2).
\]
Across the ten starting words the minimum partner counts for masks $00,01,10,11$ are $1,3,3,2$. In a product of $4m$ copies take masks in which each two-bit pattern occurs $m$ times. Every word then has at least $18^m>1.419^{8m}$ partners for each such mask. There are at least $2^{8m}/(4m+1)^4$ such masks, by the largest multinomial coefficient. Yet the code has rate $\sqrt{10}<\theta$. This example addresses the bare counts only. The partition and prediction requirements in the other result are additional restrictions.

## Verification

The [Lean file](disjoint-boxes/ExactSeparators.lean) proves **puncture**, **three_steps**, **walk_witness** and **full_walk**. The formal statements accept any binary edge label that detects distinct pairs still near after projection. They include the counting implication (2) and the construction of a seven-step witness when its size bound fails. The linear-algebra specialization, deletion averaging, triangle corollaries and numerical thresholds are written arguments. See the [axiom audit](exact-separators-verification.json).

The [exact replay](disjoint-boxes/exact_separators.py) checks the two numerical comparisons and the ten-word example. It also uses the first two columns of the [five-column syndrome](SYSTEMATIC-35.md) to solve for two checks on three raw inputs. This small encoder is outside the target ratio. For its 343 messages the replay enumerates all 8,918 distinct ordered near pairs and constructs the seven-step walks through zero. It checks each rank-one binary map with every valid pivot and verifies that the resulting walk sums span both directions. The [recorded counts](disjoint-boxes/exact-separators-replay.json) include the number of witnesses for each choice.

