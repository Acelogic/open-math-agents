# Distances between completion words in the seven-cycle

In a seven-cycle code of size at least $3.317^n$, more than 99.98% of the words have more than $1.0195^n$ other words with a distinguishing coordinate count **strictly above $9n/4000$ and at most $n/200$**. They also differ by one cycle step on more than $n/200$ coordinates. The statement holds at every $n=7j!$, $j\ge10$. It survives a list of $1.0004^n$ predictions of the directions of the one-step changes at each endpoint, as defined below. The new estimate bounds the total weight of pairs in the smaller distance range for every ordinary independent code. [Seven-cycle target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1)

At the cutoff this produces, for almost every word in a large set of actual completion words, one small collection containing at least $1.00508058^n e^{-o(n)}$ of its qualifying neighbors. The collection may depend on the word. There is also an obstruction to bounding all such counts one word at a time. A code inside one prescribed collection can have a single word with $1.38991821^n e^{-o(n)}$ neighbors in the required distance range. [Completion-word collections](COMPLETION-LIBRARY-MENUS.md)

## Bounding pairs with few distinguishing coordinates

Write $a=a(x,y)$ for the number of differences $\pm1$ and $b=b(x,y)$ for the number of other nonzero differences in $\mathbb Z/7$. Put $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$ and $\beta=1/(2\cos(\pi/7))$. The seven-cycle Gram matrix $K$ has entries $1,\beta,0$ on equal, adjacent and distinguishing pairs. It is positive semidefinite by its seven Fourier eigenvalues. Represent it by unit vectors $u_z$ and normalize their sum to a unit handle $h$. Its constant row sum gives $\langle u_z,h\rangle=\theta^{-1/2}$. Thus the product vectors $u_x$ of an independent code $C$ are orthonormal.

For $0\le p\le1$ write $A_p=(1-p)I+p\theta hh^\top$. Its operator norm is $1+(\theta-1)p$. Its local Gram entry $\langle u_z,A_pu_w\rangle$ is $1$ on equality, $\beta_p=\beta+(1-\beta)p$ on adjacent letters, and $p$ on distinguishing pairs. Applying $A_p^{\otimes n}$ to the sum of code vectors yields the finite inequality
$$
 \sum_{x,y\in C}\beta_p^{a(x,y)}p^{b(x,y)}
       \le |C|[1+(\theta-1)p]^n .
$$
[Lovász's orthonormal representation method](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00238/07403/Lovasz_eth_orth1.pdf)

Here is the weighted count. Fix a family of sets of exactly $t=n/400$ coordinates. For each $x$ sum the product vectors formed by replacing $u_{x_i}$ with $\sqrt{\theta}h-u_{x_i}$ on one such set. Write $H(x,y)$ for the Gram matrix of those sums. For masks $S,T$, the three local factors are $K$, $1-K$ and $\theta-2+K$ according as neither, exactly one or both masks contain the coordinate. They are nonnegative. The diagonal equals $D=\sum_S(\theta-1)^{|S|}$, since distinct masks have zero inner product on equal words. Consequently $0\le H\le D$, and $H=0$ if $b>2t$. Projection onto $h^{\otimes n}$ gives
$$
             \sum_{x,y\in C}H(x,y)\ge |C|^2D^2/\theta^n.
$$

Summing over all pairs of masks with weight $\lambda^{|S|+|T|}$ gives
$$
 \lambda^{2t}H(x,y)\le g_0^n\beta_u^a u^b,\qquad
 g_0=1+(\theta-1)\lambda^2,\quad u=[2\lambda+(\theta-2)\lambda^2]/g_0 .
$$
This follows by multiplying the local factor $(1-\lambda)^2K+2\lambda+(\theta-2)\lambda^2$. Choose $\lambda=1/585$, $p=3/2000$ and $d=9/4000$. Then $0<p<u<1$. On $b\le dn$ compare with the operator inequality above, using $a\le n$. The mean restricted energy is bounded by the $n$th power of
$$
 \lambda^{-1/200}g_0(\beta_u/\beta_p)(u/p)^d[1+(\theta-1)p]<1.03949003 .
$$
For example, partition into blocks of 40,000 sites and take every mask with exactly 100 sites in each block. For $|C|\ge3.317^n$, the lower bound on the full mean then exceeds $1.03955302^n$. Thus the pairs with $9n/4000<b\le n/200$ carry the difference in the same code. These estimates hold at the stated block-divisible lengths. The all-masks argument below applies at every stated factorial length.

## A hereditary count with predictions at both endpoints

A direction vector is successful at $x$ if it guesses the sign of $y_i-x_i$ in at least $8/11$ of the adjacent-change positions. Use the reversed directions at $y$. Take all masks of size $t$. Their diagonal is at least $V^n/(n+1)$, where $V^{400}=400^{400}(3.31766-1)/399^{399}$, by the binomial mode at probability $1/400$.

For completeness, the small-adjacency and sign estimates use the mask comparison at $\lambda=1/800$. Write $g_0,g_a,g_f$ for its three one-site weights, with $g_a=(1-\lambda)^2\beta+g_f$. At anchor $x_i$, put weights $1/2,1/2$ on the two incident edges and $v,v$ on the two edges partitioning its other four letters. Products of these edges are cliques. Hence $\sum_y2^{-a}v^b\le(1+2v)^n$. Use $v=g_f/g_0$ and $a\le n/200$ in the mask comparison. The resulting row is at most $A^n$ with $A=1.0397184$. For signs, tilt the incident-edge weights to $8/11,3/11$ favoring the predicted direction. On a success their product is at least $0.5561^a\ge(g_a/g_0)^a$. With at most $1.0004^n$ predictions, the successful row again costs at most $A^n$. Symmetry gives the same total estimate for successes at the opposite endpoint.

If a subset $T\subseteq C$ has at most $s^n$ remaining neighbors per vertex in $T$, with $s=1.0195$, sum the energy over $T^2$. Small $b$ costs at most $|T|(1.03949003)^n$ by the new estimate on the subcode. Small $a$ and successes at either endpoint cost at most $3|T|A^n$. The retained pairs cost at most $|T|Ds^n$. The diagonal lower bound gives
$$
 |T|\le (n+1)^2\!\left[3(3.316994)^n+(3.316265)^n\right]
                +(n+1)(3.3168)^n .
$$
Take $T$ to be the low-degree words in $C$. Dividing by $3.317^n$ gives a fraction below $1/5000$ at every $n=7j!$, $j\ge10$. The replay bounds the first and last terms together by $0.000181$ and the extra small-$b$ term by $0.000001$. The same hereditary bound applies to the unmatched vertices when taking successive maximal matchings after deleting the earlier matching edges.

## Consequence for the completion collections

At $\Theta(C_7)\ge B=3.31762980\ldots$, the right-half patterns support $R^n e^{-o(n)}$ admissible quadruples in one common code. Choose, at each pattern, one of the previous construction's collections that retains a polynomial share of its actual quadruples. The total retained count still has base $R$. Each third word contributes at most $(R/B)^n$, and there are at most $B^n$ words. Taking a slowly vanishing exponent tolerance gives a set $Y$ of $B^n e^{-o(n)}$ third words that each occur in $(R/B)^n e^{-o(n)}$ retained quadruples. For each such word choose one collection in which it occurs. Tensor powers allow the length to be divisible by 400.

Apply the hereditary bound to $Y$. Its exceptional upper base is strictly smaller than $B$. Outside an exponentially small fraction of $Y$, there are more than $1.0195^n$ neighbors in $Y$ with the two-ended sign and distance conditions. Their assigned collections take at most $1.01434653^n e^{o(n)}$ values. One of those collections contains at least $1.00508058^n e^{-o(n)}$ qualifying neighbors that are themselves high-multiplicity completion words. This condition concerns the same common code at both endpoints. [Fixed-third-word count](SHARED-FOURTH-WORDS.md)

## A large row inside one prescribed collection

Fix any binary observation string $u$ of the required type in the previous construction. There exist genuine common codes inside its raw collection with one center and $2^{19n/40-o(n)}$ satellites. Every satellite differs from the center by one step at $19n/40$ positions and by three steps at $3n/1250$ positions. The latter fraction lies strictly between $9/4000$ and $1/400$.

In every half-phase set aside $19/20$ of the coordinates as an active uniform block and $3/1250$ as a second uniform block, both within $U=0$ on the right. This is feasible with the prescribed cell counts. In the strong right phase, seven times the least joint mass of a raw letter and $U=0$ is $99223/104000$, strictly exceeding the sum of the reserved fractions. On the second block use each letter equally in the center and add three cyclic steps for all satellites. Use identical letters in the remaining positions to fill the target histograms. Choose admissible multiples throughout.

On the active block use each center letter equally. A satellite has conditional probabilities $1/2$ at that letter and $1/4$ at each neighbor. Every ordinary cycle labeling has independent-set rate at least $\tfrac12\log2$ per active site at this conditional type. Indeed a seven-cycle induces a triangle-free graph on the three letters. Choose any two nonadjacent letters. Fix the positions of the third and permute the chosen two with their prescribed multiplicities. Their entropy contribution is at least that of two masses $1/4,1/4$, by monotonicity in each mass. In the original labeling the two incident cliques give the matching upper rate $2^{1/2}$. Averaged over the seven center letters, the minimum chart bases over all 35 weak and 420 strong choices are respectively above $1.83356434$ and $1.68097909$. Each exceeds $\sqrt 2$.

The finite-family capacity theorem within a type gives one common satellite code at the stated rate. To apply it with several cells, group their equal-length columns into superletters and use the product of their cell laws. Independently permuting within cells attains the product joint type at polynomial cost for each fixed state. Approximate types can be made exact by fixing and removing a vanishing fraction of exceptional positions, then appending a common word of vanishing relative length. The body contains all adjacent letter pairs between the center and each satellite, and the second block contains all step-three pairs. A single cyclic labeling has only seven edges. Every auxiliary chart also separates the center from every satellite. The center therefore belongs to the same code. [Capacity of a family within a type, Gargano–Körner–Vaccaro](https://www.renyi.hu/~simonyi/teaching/GCElectnotes.pdf#page=57)

For each satellite one may use equal masks containing the step-three positions in the all-masks energy. This gives $H(x,y)\ge\beta^{19n/40}$. Thus the center row has growth base above $1.05078175$. It stays this large on the exponential scale after deleting all satellites predicted by any $1.0004^n$ vectors at the center. Indeed the incident-clique sign argument on the active body bounds the number covered by $1.0004^n(0.5561)^{-19n/40}$, an exponentially smaller count. Each satellite can itself predict this one center. The construction leaves open the required joint abundance of high-multiplicity words and neighbors that evade predictions at **both** endpoints.

## Verification

There is now a construction with full four-word degree and exponentially many surviving neighbors at both endpoints in one prescribed collection. The high-rate case also has a stronger requirement across many labels. [Two-ended completion neighborhoods](TWO-ENDED-COMPLETION-WORDS.md)

Run `python3 -I disjoint-boxes/completion_distance_shell.py` from the research package. It checks the rational trigonometric enclosure, both mask comparisons, the factorial-length estimates, the collision count after assigning a collection, and all 455 charts in the center construction. Lean verifies the finite spectral multiplier estimate, the direction of the adjacent-weight ratio comparison, and subtraction of the excluded energy. The tensor representation and the asymptotic deductions are given above. [Exact replay](disjoint-boxes/completion_distance_shell.py) · [Numerical certificates](disjoint-boxes/completion-distance-shell-replay.json) · [Lean source](disjoint-boxes/CompletionDistanceShell.lean) · [Compiler receipt](completion-distance-shell-verification.json)
