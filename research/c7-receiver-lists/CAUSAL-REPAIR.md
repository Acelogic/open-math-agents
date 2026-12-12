# How many messages must change in a causal seven-cycle encoder?

Two words are near if corresponding letters agree or are adjacent in the seven-cycle. Here a **causal rule** on $b$ raw letters writes its $j$th check using the first $j$ raw letters. The rules may depend on the entire preceding message. Each rule can repeat letters, ignore its newest input or make errors.

**Repair theorem.** Start with two distinct near prefixes whose checks so far are also near. Each prefix has all $7^b$ continuations and its own causal rule. Mark some continuations in either group as edited. If the surviving, unedited messages have zero error, then **at least $4^b$ continuations are marked in total**. This includes conflicts within a single group. An edit may replace the entire check word. The same lower bound applies when the marked messages are discarded.

The [Lean proof](disjoint-boxes/CausalRepair.lean) verifies the scalar estimate and the arbitrary-depth tree induction. The application to the [systematic reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544) and the counterexample to sufficiency of several local conditions below are written proofs. They leave the [capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) open.

## A scalar matching without hypotheses on the maps

For the two prefixes there are fourteen children, two at each input letter $i$. Each child has an output letter. Call two distinct children conflicting if their input letters and their output letters are both near. There are **four disjoint conflicting pairs**.

For each adjacent pair of input letters some two of its four children conflict. Otherwise the four output letters would be independent in the seven-cycle, which has independence number three. If a conflict lies inside one group at $i$, use it and split the six remaining groups into three adjacent pairs. This gives four disjoint conflicts.

Suppose then that all within-group pairs are far in output. Every boundary between consecutive groups has a conflict. If two different children of some group can take a conflict to the left and a conflict to the right respectively, take those two edges and split the remaining four groups into adjacent pairs. Again we have four.

In the remaining case each group has one child involved in every conflict with either neighboring group. Call the other child's output $u_i$ and the involved child's output $v_i$. The letters $u_{i-1}$ and $u_{i+1}$ are both far from both $u_i$ and $v_i$. Because $u_i,v_i$ are far, all their common far neighbors lie on the same side of $u_i$. Indeed translate $u_i$ to zero and reflect so $v_i=2$ or $3$. The common far neighbors are then contained in $\{-2,-3\}$. Thus the signs of the successive increments $u_i-u_{i-1}$ and $u_{i+1}-u_i$ alternate, using representatives from $\{-3,-2,2,3\}$. This is impossible around an odd cycle.

At one step four is sharp. In input order $0,\ldots,6$, take
\[
 p=(0,2,0,2,6,1,5),\qquad q=(0,4,0,4,0,3,5).
\]
Deleting the children of the second group at $0,2,4,6$ removes all conflicts. The replay enumerates every smaller deletion set.

## Induction and a bound on dependence

For $b=0$ one of the two leaves must be marked. For $b>0$, each conflicting pair of children requires at least $4^{b-1}$ marks between its two subtrees by induction. Add over the four disjoint pairs. The formal proof uses the equivalent cost estimate needed for the induction. For any nonnegative integer costs on the children with each conflicting pair costing at least $D$ in total, the sum of all costs is at least $4D$. The theorem **scalar_cost** proves that inequality directly. The tree predicate **valid** checks conflicts within a prefix and **compatible** checks conflicts between two prefixes. The theorem **repair** combines them.

Apply this at $53t$ raw positions and $33t$ checks. Select $b$ raw positions and $b$ checks and order them last. For each retained input $i$, suppose a template writes fixed retained checks $A(i)$ followed by a causal rule on the last $b$ inputs. Let $e_i$ count all suffix inputs on which any checks differ from the template. If the actual encoder has zero error, the retained words $(i,A(i))$ for which $e_i<4^b/2$ form an independent code. A near pair among them would violate the repair theorem. Put $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$. The finite Lovász bound gives
\[
 \#\{i:e_i<4^b/2\}\le \theta^{86t-2b},\qquad
 \frac{\sum_i e_i}{7^{53t}}\ge
 \frac12(4/7)^b\left(1-\frac{\theta^{86t-2b}}{7^{53t-b}}\right).
\]
Thus if every row has fewer than $4^b/2$ errors, necessarily **$137b<t$**. Indeed $(\theta^2/7)^b\le(\theta^{86}/7^{53})^t$ while $\theta^{86\cdot137-2}<7^{53\cdot137-1}$.

In particular, repeatedly delete a raw input that affects at most one of the remaining checks, deleting that check too, or any one if none is affected. Stop when no such step is possible or the checks run out. If $b$ steps were made, put the deleted inputs and paired checks last in reverse deletion order. The remaining checks ignore the deleted inputs, and each deleted check can only depend on the retained inputs and on its own and preceding deleted inputs in this order. This is an exact causal template. Hence $137b<t$ even for arbitrary nonlinear checks. At scales $1$ through $137$ every input must affect at least two checks.

## A limitation of short walks and small displacements

At every positive scale there is a linear encoder with all these properties simultaneously.

* It separates every distinct near raw pair differing at **at most $177t/20$ positions**.
* On every product of adjacent pairs of raw letters, the binary sums of check separation masks on triangles through any chosen corner span **all $33t$ directions**. It also passes the [short-walk rank requirement](SEPARATOR-WALKS.md) after deletion of up to $1/16384$ of the raw messages.
* It fails on two messages differing at **all $53t$ positions**.

To construct it write the input as $(x,y)$ of lengths $33t,20t$ and set $f(x,y)=2x+Ty$ over $\mathbb F_7$. Choose the rows of $T$ independently and uniformly among rows whose sum is $-2$. The all-ones input has the same check word as zero. The first $33t$ raw inputs each affect only one check, so the previous result also excludes zero error for this family.

For a nonzero tail displacement $v\in\{0,1,-1\}^{20t}$ the smallest number of changed raw positions in a failure with that tail is
\[
 m(v)=|\operatorname{supp} v|+\#\{j:(Tv)_j\notin\{0,1,-1\}\}.
\]
Indeed the first raw displacement can be zero on each near entry and must be nonzero on every far entry. Adding $2$ or $-2$ can always make a far entry near. When $v=0$, every nonzero near displacement in the first part is separated. Nonzero constant $v$ has weight $20t$, already above the cutoff.

For nonconstant $v$, each entry of $Tv$ is uniform, independently across rows. Holding the row sum fixed, transfer an arbitrary amount between two positions where $v$ differs. This varies the dot product bijectively. For $z=1/8$ the union bound, or the first moment of $\sum_v z^{m(v)}$, gives
\[
 \Pr(\exists\text{ nonconstant } v:m(v)\le177t/20)
 \le z^{-177t/20}(1+2z)^{20t}((3+4z)/7)^{33t}<1.
\]
Only nonconstant near displacements are included in the event. The upper bound extends the sum of $z^{|\operatorname{supp}v|}$ to all near displacements. The strict comparison is $5^{400}<2^{929}$ after raising the base to power twenty. This proves existence without claiming an explicit large matrix.

Finally, for any check $j$ choose a nonzero tail coefficient in its row, possible by the row sum. Vary that tail coordinate and $x_j$ on the two adjacent pairs of an arbitrary raw box with the other letters fixed at the chosen corner. Other checks see only the tail bit, so their separating indicators sum to zero on every triangle of this square. Up to translation the four values of check $j$ are $0,u,v,u+v$ with $u=\pm2$ and $v\ne0$. At least one triangle through the corner has odd separation parity. Indeed, writing $s(a)$ for the indicator that $a$ is far from zero, the two diagonal types have parities $1+s(v)+s(u+v)$ and $1+s(v)+s(u-v)$ modulo two. For $v=\pm1,\pm2,\pm3$ they cannot both vanish. Every corner belongs to triangles of both types. Thus each unit vector occurs. For the deletion statement, each line obtained by varying $x_j$ has a seven-step closed walk with every edge labelled by the $j$th unit vector. For each $j$ some whole line survives deletion of fewer than $1/7$ of the messages. Even if a common root is required, take the endpoints reachable from it in three surviving steps as in the short-walk argument. This set has density at least $4095/4096$ for some root. On a surviving full line in that set the sum of the seven rooted walk sums is the unit vector, since the root paths cancel in pairs.

## Reproduction

The [Lean audit](causal-repair-verification.json) contains the source hashes and six theorem checks. The [executable replay](disjoint-boxes/causal_repair.py) checks the single-step optimum and a two-step instance with both internal and cross conflicts. On 98 leaves it produces 28 disjoint conflicting pairs and a cover of size 28. These certify the minimum number of deletions for that instance. It also checks the rational comparisons, the four-corner calculation for all 96 sign, coefficient and root choices, and the minimum raw weights for a small example by enumeration. Run `python3 -I disjoint-boxes/causal_repair.py` from this directory and compare with the [recorded replay](disjoint-boxes/causal-repair-replay.json).
