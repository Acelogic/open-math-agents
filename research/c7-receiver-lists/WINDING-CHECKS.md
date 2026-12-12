# Winding around the seven-cycle

Write $[a]$ for the integer in $[-3,3]$ representing $a\bmod7$. A pair is near if every coordinate difference has absolute representative at most one. Three letters $a,x,y$ **wind** when
\[
 [x-a]+[y-x]+[a-y]\ne0 .
\]
The sum is then $7$ or $-7$. Equivalently the lifts $[x-a]$ and $[y-a]$ differ by more than three. This is a property of the original cyclic order. Relabelling letters by a general permutation need not preserve it.

Consider the [systematic reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544). At a positive integer scale $t$ an encoder appends $33t$ checks to every $53t$-letter raw message. Distinct near raw messages must have a non-near pair of check words. A check is **flat** if its three outputs never wind on a triangle of pairwise near raw messages.

**Theorem 1, verified in Lean.** If $q$ checks are flat, then $71q<t$. In particular, through scale 71 **each check must wind on some near triangle**, even when each check can use all the inputs. The triangle can depend on the check.

**Theorem 2, written proof.** In every product of adjacent raw pairs, fix any corner and sample two independent uniform messages in the product. Over a uniform random check as well, the probability of winding on this triangle exceeds $0.029$. More than $27.39t$ checks each wind somewhere in the product through the specified corner.

**Theorem 3, written proof with exact matrix certificates.** For any independent code $C$ of length $n$ with $|C|\ge7^{53n/86}$, choose an arbitrary reference word $a$ in advance. For an ordered pair of independent uniform codewords $x,y$ let $W_a$ count coordinates where $a_i,x_i,y_i$ wind. Then
\[
 \Pr(W_a\le 0.16n)\le 0.999971^n,\qquad
 \Pr(W_a\ge n/3)\le 0.999971^n .
\]
The bounds hold separately for every $a$. The reference word may be outside the code. The exceptional pairs may depend on it. For the systematic encoder, counting only the $33t$ checks, the same conclusion holds with thresholds $0.155$ and $0.34$ of those checks and upper bound $0.999^t$ per tail.

**Limitation.** A linear family below can pass all these tests while confusing zero with the all-ones input. The [strict capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open. Nothing here gives an improved unconditional numerical upper bound for the capacity.

## 1. From local winding to a five-letter check

The geometric operation is to lift short displacements on a quotient to signed coordinates and keep track of how the lift changes on closed paths. Winding methods for graph maps also appear in [Wrochna's work on graph homomorphisms](https://arxiv.org/abs/1601.04551). Here the quotient is simply the integers modulo seven.

Take $n$ raw positions and a flat check $f$. Put $V=(\mathbb Z/7)^n$, $N=7^n$, $D=\{0,1,-1\}^n$. For $d\in D$ write
\[
 B(x,d)=[f(x+d)-f(x)],\qquad A(d)=\sum_{x\in V} B(x,d).
\]
Flatness is exactly the addition rule
\[
 B(x,u)+B(x+u,v)=B(x,u+v)\qquad(u,v,u+v\in D).
\]
For any positive coordinate step $e_i$ and any $d\in D$, the square with steps $e_i,d$ has a near diagonal. Adding the two triangle equations gives
\[
 B(x+e_i,d)-B(x,d)=B(x+d,e_i)-B(x,e_i).
\]
For each translation $h$ integrate along any fixed path of positive coordinate steps from zero to $h$, translated to start at $x$, and call this sum $T_h(x)$. Summing the square identity along that path gives $B(x+h,d)-B(x,d)=T_h(x+d)-T_h(x)$. Thus $p(x)=-\sum_h T_h(x)$ satisfies
\[
 p(x+d)-p(x)=N B(x,d)-A(d).
\]

Going seven times around axis $i$ gives $7A(e_i)=N\sum_{j=0}^6 B(je_i,e_i)$. The sum on the right is divisible by seven because the increments telescope modulo seven. Hence $a_i=A(e_i)/N$ is an integer. Sum the triangle addition rule over starting points to get $A(d)=N\sum_i a_i[d_i]$. Choosing all signs to agree with those of $a_i$ proves
\[
 \sum_i|a_i|\le3
\]
since every increment has magnitude at most three. In particular the set of axes with nonzero degree has size at most three. The check can still depend on all other axes.

Restrict those axes to letters $0,1$. On the restricted domain define
\[
 h(x)=\left\lfloor\frac{p(x)+\sum_i A(e_i)\operatorname{val}(x_i)}{N}\right\rfloor,\qquad
 g(x)=h(x)\bmod5 ,
\]
where $\operatorname{val}$ takes values $0,\ldots,6$. For near $x,y$ the correction has difference $A(y-x)$ because the active axes cannot cross the cut. Therefore $h(y)-h(x)=B(x,y-x)$. Among differences in $[-3,3]$, exactly $0,\pm1$ give near letters modulo five. Replacing $f$ by $g$ preserves separation on every remaining near pair.

For $q$ flat checks restrict the union of the active axes, of size $b\le3q$. Each restricted raw coordinate is redundant because its two choices are near. Delete these raw positions. The resulting mixed code is still independent and has no repeated words. Write $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$. Tensoring the [Lovász bounds](https://doi.org/10.1109/TIT.1979.1055985) for the two cycles gives
\[
 2^b7^{53t-b}\ \le\ \theta^{86t-b-q}(\sqrt5)^q .
\]
The Lean proof constructs both Gram representations and proves this counting step. Put $\Delta=\theta^{86}/7^{53}>1$. Since $7/(2\theta)>1$, we obtain
\[
 \left(\frac{\theta}{\sqrt5}\left(\frac{2\theta}{7}\right)^3\right)^q\le\Delta^t .
\]
The base on the left exceeds $\Delta^{71}$ by $5\theta^{12204}<2^6 7^{7520}$. This proves Theorem 1.

## 2. Winding inside every binary box

In a raw box there are $2^{53t}$ messages, all pairwise near, with distinct independent check words. Fix a corner. At a single check, center the seven letters on its value at the corner. All the values fit in a four-letter interval containing zero exactly when there is no winding triangle through that corner. Indeed the largest and smallest signed lifts then differ by at most three. Such an interval is a union of two near pairs. If $k$ checks have this property then fixing the pair labels on them leaves an independent code on the other checks. Thus
\[
 2^{53t}\le 2^k\theta^{33t-k}.
\]
The comparison $2^{561}\theta^{2739}<2^{5300}$ gives $k<5.61t$.

For the frequency claim, at check $j$ let $\delta_j$ be the smallest mass outside a four-letter interval containing zero in this centered order. Use the distribution of a uniform message from the box. Each of the chosen interval and its complement can be partitioned into at most two near classes. Recording one membership bit plus one class bit per check distinguishes every message. By entropy subadditivity and concavity of binary entropy $h$ in natural units,
\[
 53t\log2\le33t\log2+\sum_j h(\delta_j)
 \le33t(\log2+h(\bar\delta)).
\]
Since $h(37/250)<(20/33)\log2$, the average $\bar\delta$ exceeds $37/250$.

At one check write $u_i,v_i$ for the probabilities of $+i,-i$ respectively for $1\le i\le3$. A winding pair has opposite signs with magnitudes summing to at least four. Put $\delta=\delta_j$. The four interval choices give
\[
 \delta=\min_{0\le k\le3}\left(\sum_{i>k}u_i+\sum_{i>3-k}v_i\right).
\]
Match mass $\delta$ from the positive side to the negative side along $i+l\ge4$. To see feasibility, give each positive vertex capacity $u_i$ from the source and each negative vertex capacity $v_l$ to the sink, with unlimited crossing edges. A finite cut retaining positive vertices with largest index $k$ must retain all their negative neighbors. Its cost is minimized by retaining all positive indices up to $k$, giving exactly the displayed expression, including the empty choice $k=0$.

Let $d_i$ be the matched mass at positive index $i$. The negative neighbors of $i$ receive at least $\sum_{h\le i}d_h$ by nesting. The winding probability is therefore at least
\[
 2\sum_i d_i\sum_{h\le i}d_h
 =\delta^2+\sum_i d_i^2\ge \tfrac43\delta^2 .
\]
Averaging gives at least $(4/3)\bar\delta^2>0.029$. The argument allows an arbitrary reference letter at each site, even if the resulting reference is outside the box.

## 3. Pair estimates for unrestricted codes

For one reference letter translate the two random letters so that the reference is 3. In the order $0,\ldots,6$ the winding indicator $w(i,j)$ is then $\mathbf1\{|i-j|>3\}$. Index matrices by the 49 ordered pairs, in lexicographic order. For each row of the table the [integer data](disjoint-boxes/winding-matrices.json) specify a symmetric matrix $M$ with
\[
 M-J\succeq0,\qquad M_{uu}=L z^{-w(u)},\qquad
 M_{uv}=0\quad\text{if } u,v\text{ are far in either coordinate}.
\]
Here $J$ is all ones. The diagonal and off-diagonal constraints are exact.

| $z$ | $L$ | tail | check-only tail |
|---|---|---|---|
| $97/100$ | $10.952204$ | at most $4n/25$ | at most $0.155(33t)$ |
| $51/50$ | $11.078643$ | at least $n/3$ | at least $0.34(33t)$ |

Numerical semidefinite optimization supplied the candidate entries. The replay fills the 196 unordered adjacent off-diagonal entries in lower-triangle row order, divided by $10^9$. It reconstructs the diagonals from $L,z$ and fills all required zeros. After clearing denominators of $M-J$, fraction-free elimination checks positivity of all 49 leading principal minors of each matrix, including exact division at every step. Thus the proof needs no numerical tolerance or optimizer.

Use the product of the matrices, translating the reference separately at each position. It dominates the all-ones matrix since each factor is the sum of $J$ and a positive semidefinite matrix. Distinct elements of $C\times C$ have zero cross entry by independence. Evaluating the quadratic form on weights $z^{W_a(x,y)}$ and cancelling one positive factor gives
\[
 \sum_{x,y\in C} z^{W_a(x,y)}\le L^n .
\]
For the corresponding threshold $d$ in the third column expressed as a fraction of $n$, the replay verifies $L<0.999971\cdot 7^{53/43}z^d$ by integer powers. Each pair in the indicated tail contributes at least $z^{dn}$. Dividing by $|C|^2$ proves both bounds.

For the systematic check-only variant, keep the ordinary two-copy seven-cycle Gram bound of cost $\theta^2$ on each raw position. Thus the right side becomes $\theta^{106t}L^{33t}$. For the fraction $e$ in the final column, $\theta^{106}L^{33}<0.999\cdot7^{106}z^{33e}$, giving the stated probability. No independence between the raw and check portions of a random word is assumed.

## 4. Two limitations

### Two simultaneous inputs break the one-step repair argument

The [causal repair theorem](CAUSAL-REPAIR.md) forces edits when two near prefixes have one input and one output left. With two inputs and two checks computed simultaneously, zero edits can suffice. Define $s=(0,1,2,3,4,0,1)$ indexed by the seven letters. For a prefix bit $b$ and two inputs $x,y$, use index $5b+((s(x)+2s(y))\bmod 5)$ into
\[
 (0,0),(6,5),(6,3),(5,1),(4,6),(4,4),(3,2),(2,6),(2,4),(1,2).
\]
The palette is independent and every pair of distinct near grid points receives different colours. The two bits have disjoint palettes. The Lean theorem **two_inputs** verifies this obstruction. The replay checks all 4,753 unordered pairs of messages.

### The winding tests alone cannot certify zero error

Strengthen the [linear counterexample](CAUSAL-REPAIR.md) by requiring at least ten nonzero coefficients in each row of $T$. Write the raw message as $(x,y)$ of lengths $33t,20t$ and use checks $2x+Ty$ modulo seven. Choose independent uniform rows conditioned to sum to $-2$. The all-ones and all-zero words collide. Nonetheless there is a choice passing the following tests simultaneously.

* Every nonzero near raw displacement of weight at most $8.85t$ is separated.
* Every check winds on every binary box through every prescribed corner, with probability at least $0.03$ for two independent uniform messages in that box.
* Both full-word moment bounds and both check-only bounds hold for every fixed reference.

Indeed the earlier first-moment estimate bounds the probability of a short failure by
\[
 \left[8^{177/20}(5/4)^{20}2^{-33}\right]^t < 0.993^t .
\]
The probability of any sparse row is at most
\[
 33t\cdot 7^{1-20t}\sum_{j=0}^{9}\binom{20t}{j}6^j .
\]
It is below $0.006$ at $t=1$ and decreases since successive individual summands have ratio at most $2\cdot3^9/7^{20}$. The two probabilities sum to less than one.

In each raw box, any check is a translate of a sum of at least eleven independent fair binary choices with nonzero coefficients. A nonconstant Fourier coefficient at frequency $h$ has absolute value equal to a product of factors $|\cos(\pi h b/7)|$ for the nonzero input coefficients $b$. Retain eleven factors. For each factor, multiplication by $b$ permutes the six nonzero frequencies. Hölder with eleven equal exponents and Fourier inversion give a lower bound for **every** letter probability of
\[
 \frac{1-2\sum_{j=1}^3\cos^{11}(j\pi/7)}7 > 1/20 .
\]
For each fixed reference letter there are twelve ordered pairs making a turn, giving probability at least $12/400$.

Finally the check block of a uniform raw message is uniform because $2x$ is uniform even after conditioning on $y$. The raw block is also uniform. Within either block the number of turns against any fixed reference is binomial with parameter $12/49$ for two independent messages. Cauchy-Schwarz between the blocks gives
\[
 \mathbb E z^{W_a}\le ((37+12z^2)/49)^{43t}.
\]
The replay verifies $7^{106}((37+12z^2)/49)^{43}<L^{86}$ for each matrix. The check-only test follows from $7^{106}((37+12z)/49)^{33}<\theta^{106} L^{33}$. Thus the geometric conditions impose real constraints while allowing this specific global failure.

## Verification

The [Lean source](disjoint-boxes/WindingChecks.lean) and [axiom audit](winding-checks-verification.json) cover Theorem 1, the five-letter lift, the mixed product estimate, the numerical cutoff and the two-input counterexample. Theorems 2 and 3 and the linear family are written proofs with [exact checks](disjoint-boxes/winding_checks.py). From this directory run `python3 -I disjoint-boxes/winding_checks.py` and compare against the [recorded replay](disjoint-boxes/winding-checks-replay.json). It includes all 134,689 ordered pairs from a [367-word code](phase-patterns/seed367.json) at three reference words. This finite code is used to check the moment calculation, independently of the high-rate hypothesis.

