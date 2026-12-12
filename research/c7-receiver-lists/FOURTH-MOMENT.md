# A seven-cycle code with normalized fourth moment greater than one

Let $D=\{0,2,4\}$ modulo seven. Distinct letters of $D$ are separated on the seven-cycle. In particular every subset of $D^n$ is an independent code. Define
\[
 C_{n,m}=\{x\in D^n:\#\{i:x_i=2\}\ge m\}.
\]
With $\beta=1/(2\cos(\pi/7))$, $\kappa=1+2\beta$ and $K(0)=1$, $K(\pm1)=\beta$, zero elsewhere, let
\[
 g_C(y)=\sum_{x\in C}\prod_i K(y_i-x_i),\qquad
 J_p(C)=\frac{\sum_y g_C(y)^p}{\kappa^n|C|}.
\]

**Counterexample.** The [exact replay](disjoint-boxes/fourth-moment-replay.json) gives
\[
 1.0065700357\le J_4(C_{178,86})\le1.0065700366.
\]
This is the first violating length in the family $C_{n,m}$. Both $m=86$ and $m=87$ work at that length. No assertion of minimal length over other codes is made. The unrestricted [positive bound](RECEIVER-POWER.md) extends through $p=716/237$. The [seven-cycle capacity question](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) is still open.

## How to count without listing the code

The size is $\sum_{j\ge m}\binom nj2^{n-j}$. At a receiver letter 0, 2 or 4 only that same input is possible, with weight one. At 1 or 3 there is a choice of the middle input 2 or an endpoint, both of weight $\beta$. At 5 or 6 only one endpoint is possible, also of weight $\beta$.

Let $k$ be the number of receiver letters outside $D$, $s$ the number among those that allow a choice, and $z$ the number of forced middle letters among the $n-k$ remaining positions. The multiplicity and load of this pattern are
\[
 \binom nk 2^k \binom ks\binom{n-k}z 2^{n-k-z},
 \qquad
 \beta^k \sum_{j=0}^s \binom sj \mathbf 1_{\{j+z\ge m\}}.
\]
Multiply the multiplicity by the fourth power of the load and sum. Repetitions of codewords are allowed. The [checker](disjoint-boxes/fourth_moment.py) computes all thresholds together using successive differences of the fourth powers of the binomial tails. It verifies the formula against direct convolution for lengths one to three. The bounds $0.554958132087<\beta<0.554958132088$ follow by bracketing the unique root of $x^3-2x^2-x+1$ between $1/2$ and 1, where the polynomial is decreasing. This identity follows from the cubic for $\cos(\pi/7)$ in the [matrix calculation](RECEIVER-MOMENT.md#checking-the-matrix).

For every length from one to 177 the checker rounds $(2\beta^4)^k$ up and $\kappa^n$ down on a grid of mesh $2^{-1024}$. It verifies the strict upper bound for all 15,930 thresholds. For lengths 176 through 180 it also evaluates the numerator exactly at the two rational endpoints and divides by the opposite bounds on the denominator. Run `python3 -I disjoint-boxes/fourth_moment.py` from the research folder to reproduce the JSON.

## The exact cutoff for this family

Put $t=\beta/(1-\beta)$. There is a unique $p_*>1$ with
\[
 \boxed{\ \beta^{p_*-1}+t^{p_*-1}=2,\qquad 3.631<p_*<3.632.\ }
\]
The function of $p$ on the left is strictly convex, equals two at one, falls below two and eventually grows unbounded. The [interval calculation](disjoint-boxes/receiver_power.py) checks the two strict signs using integer powers.

For every $1<p\le p_*$, $J_p(C)\le1$ for **every** nonempty $C\subset D^n$. For every $p>p_*$ some threshold set $C_{n,m}$ violates that bound.

**Proof.** Let $B$ be the seven by three matrix with entries $K(y-x)$ for $x\in D$. For the positive vector $f=(1,t,1)$,
\[
 Bf=(1,t,t,t,1,\beta,\beta)
\]
in receiver order because $\beta(1+t)=t$. For $1<p\le p_*$ we have the componentwise inequality
\[
 B^\top (Bf)^{p-1}\le\kappa f^{p-1}.
\]
The middle entry is equal, and each endpoint reduces to $1+\beta(t^{p-1}+\beta^{p-1})\le\kappa$. The same inequality holds after tensoring $n$ times, using the product vector $F=f^{\otimes n}$ and $L=B^{\otimes n}$. For any nonnegative weights $v$ on $D^n$, apply Jensen in each row with probabilities $L_{yx} F_x/(LF)_y$. This gives
\[
 \sum_y(Lv)_y^p\le\sum_x \frac{v_x^p}{F_x^{p-1}}\bigl[L^\top(LF)^{p-1}\bigr]_x
 \le\kappa^n\sum_x v_x^p.
\]
Use an indicator to finish the first claim.

For $p>p_*$ both endpoint inequalities reverse strictly. Multiplying by $f$ and summing gives $R=\sum_y(Bf)_y^p/(\kappa\sum_x f_x^p)>1$. If every threshold worked, expand $F$ as the sum of the indicator of $D^n$ and $(t^m-t^{m-1})\mathbf1_{C_{n,m}}$ for $1\le m\le n$. Each summand is bounded by $F$ pointwise. The triangle inequality and the assumed bounds would give $R^{n/p}\le n+1$ at every length, which is impossible.

## An independent Lean argument at order four

[FourthMoment.lean](disjoint-boxes/FourthMoment.lean) instead uses weights 5, 6, 5 and exact-count layers. Their one-letter input fourth power sum is 2546 and their output fourth power sum is $2546+30532\beta^4$. The latter is greater than $1.012\cdot2546\kappa$. If every exact-count layer at length $n$ had normalized fourth moment at most one, two applications of Cauchy would imply $(1.012)^n\le(n+1)^3$. Lean verifies a contradiction at $n=2048$ and constructs an existence proof for an ordinary independent set violating the bound at that length. The [audit](fourth-moment-verification.json) covers 16 declarations. The length-178 witness and the real-exponent cutoff are separate from the Lean proof.

Compile [ErasureOrthogonal](disjoint-boxes/ErasureOrthogonal.lean), [ReceiverMoment](disjoint-boxes/ReceiverMoment.lean) and the new file in that order using the upstream project dependencies.

