# Returns forced by a six-symbol broadcast on the seven-cycle

Given $M$ messages with $n$ letters in $\mathbb Z/7$, start at a message with a counter in $\mathbb Z/3$ at each position. A move goes to a different message. Apply these rules at **all** positions simultaneously.

| Letter change | When allowed | Counter after the move |
|---|---|---|
| $0$ | always | unchanged |
| $+1$ or $-1$ | always | add the same signed step modulo three |
| $\pm2$ or $\pm3$ | only at a nonzero counter | zero |

A return means arriving back at the initial message from a different message. The counters may have changed. Call a start transient if there is a finite bound on the number of returns possible from it.

**Theorem.** Among the $M3^n$ starts, **at most $9^n$ are transient**. In particular, $M>3^n$ forces a walk returning infinitely often. This applies even to arbitrary indexed labels. On a zero-error code every move consumes a nonzero counter somewhere.

The estimate is sharp. In $\{0,2,4\}^n$ every change resets a counter and no change can recharge one. At the other extreme, the seven messages $(j,2j)$ for $j\in\mathbb Z/7$ already have only the seven unavoidable all-zero transient starts. This illustrates the limits of using the proportion alone. The [related grid theorem](PHASE-GRIDS.md) lets us change the test separately at every received word. Neither result establishes a strict Shannon capacity gap.

## A two-layer broadcast

At letter $i$ take two symbols $H_i,L_i$ from a finite abelian group of order $q$. The first receiver wants $H_i$ and knows both layers at $i-1,i+1$. The second wants $L_i$, knows the neighboring low symbols and knows all high symbols. A broadcast with exactly $q^6$ possible values is optimal. The lower bound holds even for nonlinear broadcasts. Fix all symbols except the two at each of $0,2,4$. The three high receivers first recover those high entries, and the low receivers can then recover all remaining entries. Hence the restricted broadcast must be injective.

For the upper bound form seven symbols with sum zero and send the first six.

$$
 U_i=\sum_{j=1}^6(-1)^{j+1}H_{i+j}+L_i-L_{i+1}.
$$

The low receiver uses $U_i$. The first uses
$$
 U_i+U_{i-1}= H_i-H_{i-1}+L_{i-1}-L_{i+1}.
$$

This example came from trying to remove the cost of the denominator in the [dyadic rank argument](TENSOR-ERRORS.md) motivated by [Arithmetic tensor geometry, Theorem 2.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).

Take the fourteen rows $(U_i+U_{i-1},U_i)$, interleaving the two layers. Over any field they have rank six. They factor through the broadcast and the seven low-by-low rows are a cycle difference matrix of rank six. The diagonal blocks are $I_2$. Multiply high output rows by $2^b$ and high input columns by $2^{-b}$ over the rationals. The equal blocks and rank stay fixed. Each of the 28 far blocks has just one nonzero entry, $\pm 2^{-b}$. The squared error on prescribed entries is $28\cdot4^{-b}$.

Thus a bound of $7(1-\|E\|_F^2/14)$ on the rank, with no denominator cost, would already fail for $b\ge2$. This example alone does not settle weaker constants or the asymptotic issue. For instance a tensor square has an entry of magnitude one on the far displacement $(1,2)$, from $2^b$ on the near change and $2^{-b}$ on the far change. On the ten-word example in the replay, the two-letter matrix including both layers at each site has rank 36 out of 40, over both the rationals and the binary field.

## Turning the broadcast into a walk

Over $\mathbb F_2$ encode counters $0,1,2$ by the three nonzero vectors $(0,1),(1,0),(1,1)$ in that order. Write $E_x$ for the two columns of the six broadcast rows at letter $x$ and $D_y$ for the two decoders at $y$. With $d=y-x$ the matrix $D_y E_x$ is
$$
 I,\quad A,\quad A^2,\quad F,\qquad
 A=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 F=\begin{pmatrix}0&0\\1&0\end{pmatrix}
$$
for $d=0,1,-1,\text{far}$ respectively. Thus the three-state rule is exact. A forbidden transition gives the zero vector.

Use tensor products over the $n$ positions, writing $E_x,D_x$ also for the resulting operators at a message. Denote the encoded product vector by $v_{x,a}$ for counter tuple $a$. In the space of dimension $6^n$ put $Q_y=E_yD_y$. This fixes every $v_{y,b}$ and sends $v_{x,a}$ either to zero or to the packet after moving to $y$. Holds at the current message are harmless. They do not count as returns.

## Eliminating other messages

Let $W_{x,k}$ be the binary span of starts at $x$ from which $k$ returns are impossible. Thus $W_{x,0}=0$. We prove the stronger bound
$$
 \sum_x \dim W_{x,k}\le 6^n.
$$

For a set of messages $S$, construct a linear map $L$ killing $W_{y,k}$ for every $y\in S$, of the form identity plus a linear combination of nonempty products of $Q_y$ with indices in $S$. Start with identity. When $x\notin S$, for every $j\ge0$,
$$
 (I-Q_x L)W_{x,j+1}\subseteq W_{x,j}.
$$
Indeed, the identity part cancels on each generator. In every surviving product, the final projection to $x$ arrives from a message in $S$ and charges a return. If there were $j$ more returns available, the original generator could have made $j+1$.

Consequently $I-Q_xL$ raised to the $k$th power kills $W_{x,k}$. In particular $L$ is injective on that space, since a vector in its kernel would remain fixed through all $k$ iterations. Replace $L$ by
$$
 L(I-Q_xL)^k=(I-LQ_x)^kL .
$$
The first expression kills the new space. The second preserves all previous zeros. The new map has the required product form for $S\cup\{x\}$. The Lean proof only needs the corresponding condition on the spans of reachable packets.

For a relation $\sum_x v_x=0$ with $v_x\in W_{x,k}$, eliminate all messages except one. Injectivity forces that last vector to vanish. This works for each choice of the last message and proves the dimension inequality.

## Counting all starts

At each position omit any one of the three counters. The remaining two form a basis. For fixed $x$ the resulting $2^n$ product packets are independent since $D_x E_x=I$. The number of starts in this basis unable to make $k$ returns is at most $\dim W_{x,k}$. Sum over the $3^n$ omission patterns. Every counter tuple is counted $2^n$ times. Summing over messages gives $3^n6^n/2^n=9^n$.

There are finitely many starts, so one common finite cutoff captures all transient starts. A start capable of arbitrarily many returns can return $3^n+1$ times. Two of these arrivals coincide in all counters, and the intervening nonempty loop can be repeated.

In a product of two codebooks a start is transient exactly when both component starts are. A returning factor can move with the other held fixed. Conversely each arrival back at the product message includes an arrival in at least one moving factor. Project the walk and discard holds. Hence the seven-word example above, repeated $k$ times, has transient fraction $9^{-k}$ despite rate $\sqrt 7$.

## What was checked

[TensorLayers](disjoint-boxes/TensorLayers.lean) proves the broadcast identities and the nonlinear lower bound. [TensorPhase](disjoint-boxes/TensorPhase.lean), [TensorPhaseProduct](disjoint-boxes/TensorPhaseProduct.lean), [PhaseOrbit](disjoint-boxes/PhaseOrbit.lean), [PhaseElimination](disjoint-boxes/PhaseElimination.lean) and [PhaseDensity](disjoint-boxes/PhaseDensity.lean) prove the binary factorization, dimension bound and common-cut count through arbitrarily many returns. The last finite loop argument, product observation and rational scaling are given above.

The [exact replay](disjoint-boxes/phase_walks.py) checks the rational and binary matrices, enumerates the state graphs and propagates the sets of messages on reachable cycles. It cross-checks small cases by computing first-return relations directly. On the [367-message code](https://arxiv.org/abs/1808.07438) it finds 11,271,288 moves and exactly 367 transient starts among 89,181. See the [record](disjoint-boxes/phase-walks.json) and [rebuild instructions](PHASE-GRIDS.md).
