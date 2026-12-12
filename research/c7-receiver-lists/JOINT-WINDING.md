# Joint winding and eight independent questions about a separating pair

In the [systematic reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544), an encoder sends every raw message $x\in(\mathbb Z/7)^{53t}$ with $33t$ check letters $F(x)$, for a positive integer $t$. Words are near when all cyclic distances are at most one. Zero error requires the check words of distinct near messages to be non-near. Write
\[
 c=\cos(\pi/7),\qquad \theta=7c/(1+c),\qquad \Delta=\theta^{86}/7^{53}>1 .
\]

The [winding test](WINDING-CHECKS.md) looks at one letter at a time. The [separator test](SEPARATOR-WALKS.md) records one bit per check. Here we can test a parity constraint joining arbitrarily many checks and distinguish different pairs of letters on the same check.

* **Joint winding, verified in Lean.** Select $q$ checks with $76q\ge t$. Choose any root and, for each message, any three near steps to it from the root. Stays are allowed. Some walk out on one path, across one near edge and back on another path has odd total winding on the selected checks. On its middle edge all unselected checks are near.
* **Triangles with signed cancellation, written proof.** If a fixed sum of $q$ check windings with coefficients $\pm1$ vanishes as an integer on every near triangle, then $27q<t$. The distinction between triangles and closed walks matters because a raw coordinate can wind around the cycle.
* **Eight bits, written proof with exact certificates.** Label each check edge by the eight bits defined below. With the same paths, take the XORs around all seven-step walks with a near middle edge. Their span in $\mathbb F_2^{264t}$ has codimension $d$ with $15d<4t$. At every scale through seven it is the entire space. Eight is maximal for the single-letter matrix test used here.
* **Limitation.** There are encoders with full span that confuse zero and the all-ones input. The [strict capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open.

## 1. A matrix bound for one parity relation

Let $C$ be any independent code on $n$ positions. On a set $S$ of $q$ selected coordinates take symmetric sign tables $\sigma_i(a,b)\in\{1,-1\}$ equal to one on the diagonal. On the code consider the graph joining pairs that are near **outside** $S$. Suppose for some function $h:C\to\{1,-1\}$,
\[
 h(x)h(y)\prod_{i\in S}\sigma_i(x_i,y_i)=1
\]
on every such pair. This is equivalent to the sign product being positive on each closed walk of that graph. For the reverse implication assign signs by integrating along paths from one vertex in each connected component.

Use $J$ for the all-ones matrix and $\circ$ for entrywise product. For each selected position find real symmetric matrices satisfying
\[
 H_i-J\succeq0,\qquad
 K_i\pm B_i\succeq0,\qquad B_i=\sigma_i\circ H_i,\qquad
 (K_i)_{aa}=\lambda_i,\qquad (K_i)_{ab}=0\quad\text{if }a,b\text{ are non-near}. \tag{1}
\]
Positive semidefiniteness is required for both signs. Then
\[
 |C|\le\theta^{n-q}\prod_{i\in S}\lambda_i. \tag{2}
\]

Indeed outside $S$ use the [Lovász](https://doi.org/10.1109/TIT.1979.1055985) matrix $G$ with diagonal $\theta$, entries $\theta/(2c)$ at cyclic distance one and zeros elsewhere. Its Fourier eigenvalues are $\theta(1+\cos(2\pi j/7)/c)$, nonnegative with constant eigenvalue seven, so $G\succeq J$. Pull all matrices back to $C$ by the coordinate maps and let $A$ be the entrywise product of the outside factors. Use $K,B,H$ for the corresponding entrywise products within $S$. Empty products give $J$.

By the Schur product theorem, $A\circ H\succeq J$. Also $K\pm B\succeq0$ by expanding the product of the local sums and differences, or by induction using
\[
 2(U\circ V\pm W\circ Z)=(U+W)\circ(V\pm Z)+(U-W)\circ(V\mp Z).
\]
Thus $A\circ K\succeq A\circ B$. Independence makes the left matrix a scalar multiple of the identity. On the right, conjugation by the signs $h$ gives $A\circ H$ since $A$ is zero outside the tested pairs. Evaluating at $h$ gives $|C|\theta^{n-q}\prod_i\lambda_i\ge |C|^2$.

The same proof works on any subset of the code. For example, for any proposed signs $h$, any vertex cover of the edges violating the sign equation has size at least $|C|-\theta^{n-q}\prod_i\lambda_i$. This also gives a matching of at least half that size by taking any maximal matching.

## 2. Odd winding

For a letter difference $d$ let $[d]\in[-3,3]$ be its signed representative. Take $\sigma(a,b)=(-1)^{[b-a]}$. On a closed walk the sum of the signed increments is seven times the winding number. Seven is odd, so the sign product is exactly the parity of winding.

Here is one certificate for (1). The rows give the values at distances $0,1,2,3$. Divide $H$ and $K$ by $178171$.

| Table | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $\sigma$ | 1 | −1 | 1 | −1 |
| $178171H$ | 253791 | 184111 | 184206 | 128386 |
| $178171K$ | 460325 | −228767 | 0 | 0 |

For a seven-entry vector $v$ write $R_v(d)=\sum_j v_j v_{j+d}$. This is the Gram matrix of its cyclic translates. Use the six vectors
\[
\begin{aligned}
 u&=(0,2,-1,3,-3,1,-2), &v&=(0,3,3,2,-2,-3,-3),\\
 p&=(0,0,-3,2,-2,3,0), &r&=(0,2,-3,1,-1,3,-2),\\
 s&=(0,3,3,-2,2,-3,-3), &z&=(3,-1,-3,2,2,-3,-1).
\end{aligned}
\]
The identities are
\[
\begin{aligned}
178171(H-J)&=1090R_u+1025R_v,\\
1097\cdot178171(K+B)&=10801858R_p+14943230R_r+1911966R_s,\\
178171(K-B)&=5582R_z.
\end{aligned}
\]
Hence (2) holds with $\lambda=460325/178171$. In particular for ordinary codes, if the winding vectors of all triangles through any fixed codeword are even on a selection of $q$ coordinates, then $|C|\le\theta^{n-q}\lambda^q$. Use the sign from the fixed word as $h$.

For the encoder, select only check positions. If all the specified seven-step walks have even total winding, take $h$ to be the sign along the chosen path to each message. The sign equation holds on every pair near outside the selection. The chosen paths need only be near on raw coordinates. Such paths always exist by moving all raw letters simultaneously along shortest arcs. Now (2) gives
\[
 (\theta/\lambda)^q\le\Delta^t,\qquad
 \theta/\lambda>\Delta^{76}
\]
where the second comparison is $460325\theta^{6535}<178171\cdot7^{4028}$. This proves $76q<t$. Furthermore the space of all winding vectors from the fixed paths and **all** near middle edges has codimension less than $t/76$. Indeed if its orthogonal complement has dimension $d$, some vector in that complement has at least $d$ nonzeros by setting all pivot bits to one.

### What triangles alone give

Suppose the signed integer combination of winding numbers vanishes on every triangle of pairwise near raw messages. For a near raw step $d$, let $D(x,d)=\sum_{j\in S}\epsilon_j[F_j(x+d)-F_j(x)]$ with fixed signs $\epsilon_j=\pm1$. This satisfies the triangle addition identity and $|D|\le3q$. The averaging argument in [the single-check proof](WINDING-CHECKS.md) applies directly to $D$. In detail, commuting an axis step past $d$ uses a square with one near diagonal. Summing these square identities on a path to any translation $a$ expresses $D(x+a,d)-D(x,d)$ as a potential difference. Averaging over $a$ gives
\[
 D(x,d)=P(x+d)-P(x)+\sum_i b_i[d_i].
\]
Here $b_i$ is the mean of $D(x,e_i)$ over $x$, since averaging the triangle identity makes the mean additive on near steps. Summing along an axis cycle gives $7b_i$ divisible by seven by telescoping modulo seven. Thus all $b_i$ are integers. The raw graph is connected, so one can normalize $P$ to be integer valued. Taking signs of the mean gives $\sum_i|b_i|\le3q$.

Restrict the $b\le3q$ axes with nonzero $b_i$ to $\{0,1\}$. On these axes ordinary differences now equal signed increments, so the linear term is itself a potential difference. Delete the restricted raw coordinates, which are always near. The resulting code is still independent and injective, and taking parity of the corrected potential supplies $h$. Equation (2) gives
\[
 2^b7^{53t-b}\le\theta^{86t-b-q}\lambda^q,\qquad
 \left(\frac{\theta}{\lambda}\left(\frac{2\theta}{7}\right)^3\right)^q\le\Delta^t.
\]
The last base exceeds $\Delta^{27}$ by $460325\theta^{2318}<8\cdot178171\cdot7^{1428}$. The triangle hypothesis here is integer cancellation. Mere evenness allows a nonzero sum on a triangle and does not justify this averaging argument.


## 3. Eight bits on each check

Use the basis $e_0,\ldots,e_6,e_*$ of $\mathbb F_2^8$, with ordinary subscripts taken modulo seven. The label $\ell$ is symmetric. Each non-near unordered pair occurs exactly once in the last two rules.
\[
 \ell(a,b)=0\ \text{if near},\quad
 \ell(i,i+2)=e_i,\quad
 \ell(i,i+3)=e_*+e_{i-1}+e_{i+2}.
\]
Summing the first seven bits recovers the indicator of distance two. The last bit indicates distance three. Their XOR recovers the ordinary separator bit.

For a nonzero mask $u\in\mathbb F_2^8$ set $\sigma_u(a,b)=(-1)^{u\cdot\ell(a,b)}$. The [integer tables](disjoint-boxes/joint-matrices.json) supply (1) for all 255 masks up to rotations and reflections. The [replay](disjoint-boxes/joint_winding.py) reconstructs all signs on the original letters and verifies 765 positive definite matrices by fraction-free elimination. The 35 representatives use denominator one million. The largest $\lambda_u$ is $809033/250000$. The unrounded search used a semidefinite program minimizing the common diagonal of $K$ subject to (1). Only the rational certificates are used in the proof.

Define the gain $g(u)=\log(\theta/\lambda_u)/\log\Delta$, with $g(0)=0$ for an unselected coordinate. Two finite facts suffice.

1. Every nonzero mask has $g(u)>15/2$.
2. Every affine subspace of dimension $r>0$ in $\mathbb F_2^8$ contains a mask with $g(u)>15r/4$.

To check the second fact, discard masks satisfying
\[
 \lambda_u^4 (3.3176673)^{86\cdot15r-4}<7^{53\cdot15r}.
\]
These pass the required bound since $3.317667<\theta<3.3176673$ as proved in [SeparatorColours](disjoint-boxes/SeparatorColours.lean). Including zero, the remaining sets have sizes $1,1,29,71,78,107,121,135$ for $r=1,\ldots,8$. None contains an affine $r$-space. The exact search considers any nonzero difference $v$ between points of the remaining set. Retain the points $x$ with $x+v$ also present and the leading bit of $v$ clear in $x$. An affine space with direction $v$ would leave an affine space of dimension one less in this half. Conversely such a space in this half and its translate form an affine space of the original dimension. The recursion ends at pairs. The first fact already follows from the size one at $r=2$.

### From one relation to the whole span

Use the chosen paths in the raw graph as in Section 2. For each near middle edge, XOR all labels around the resulting walk separately on each check. Let $D$ be the orthogonal complement of the span of those vectors, with $d=\dim D$. Each $u\in D$ consists of $33t$ masks $u_j$. As before the sign along the path gives $h$. By (2),
\[
 \sum_j g(u_j)\le t.
\]
If $t\le7$, the first finite fact forces $D=0$. More generally any selection of $q$ nonzero masks with $15q\ge2t$ has an odd walk even when the middle edge must be near outside those checks.

To bound $d$, start with all of $D$ and fix one mask at a time. The possible values of the next mask form an affine space of some dimension $r_j$. Fix a value of gain greater than $15r_j/4$ if $r_j>0$, or the only value otherwise. This decreases the remaining dimension by exactly $r_j$. Hence $\sum_j r_j=d$ and for $d>0$ the resulting element has total gain greater than $15d/4$. This proves $15d<4t$.

For an ordinary independent code of length $n$ use all triangles through a fixed word instead. The same proof gives $15d<4\log(\theta^n/|C|)/\log\Delta$ when $d>0$. In particular if $|C|\ge 7^{53n/86}$ and $n>0$, the triangle span has dimension greater than $8n-4n/(15\cdot86)$. For sequences approaching the Lovász rate its codimension is $o(n)$.

### Why this method stops at eight

There are fourteen unordered non-near pairs per letter. Among sign assignments on them, the assignments $\sigma(a,b)=z_a z_b$ for vertex signs $z_a$ form a six-dimensional binary subspace because the non-near graph is connected. Any linear system testing more than eight bits has a nonzero mask whose signs restrict to such an assignment on all non-near pairs, by the dimension bound in a fourteen-dimensional space.

For this mask define
\[
 X_{ab}=\frac{c+\cos(6\pi(a-b)/7)}{1+c}.
\]
This is positive semidefinite by the cosine difference identity. It has diagonal one, zeros on distinct near pairs and row sum $\theta$. Hence $\sigma\circ X=\operatorname{diag}(z)X\operatorname{diag}(z)\succeq0$ regardless of the near-edge signs. Pair $K-\sigma\circ H$ in (1) with $\sigma\circ X$ using the entrywise inner product. The result gives
\[
 7\lambda\ \ge\ \langle H,X\rangle\ \ge\ \langle J,X\rangle=7\theta.
\]
Thus this single-letter test cannot give strict gain on every nonzero mask of a ninth bit. Actual triangle spans can be larger. On the [367-word code](phase-patterns/seed367.json), the replay checks all 67,161 unordered pairs and finds ranks 5 for winding, 40 for the eight-bit labels and 70 for the full fourteen edge indicators per coordinate.

## 4. A collision survives the rank tests

Take $F(x,y)=2x+Ty$ with $33t$ pivot letters $x$, $20t$ tail letters $y$, and every row of $T$ summing to $-2$ modulo seven. Write $D$ for the all-ones raw vector. Translation by $D$ leaves every output unchanged, so this fails zero error. The [earlier construction](WINDING-CHECKS.md) also permits choosing $T$ to pass the short displacement and marginal winding tests.

Fix any pivot $j$ and write $e_j$ for its raw unit step. From any starting point the raw steps
\[
 D-2e_j,\quad e_j,\quad -D+e_j
\]
form a near triangle. All other outputs stay fixed and check $j$ advances by $3,2,2$. Thus exactly check $j$ winds. The seven-step walk repeating $e_j$ advances this check by two at every step. Every edge of these two walks is genuinely separated by $j$ alone.

Vary the initial check value over all seven letters. The seven triangles and the repeated-step walk yield eight linearly independent eight-bit sums, verified exhaustively for all 255 masks. Thus any nonzero combination fails the sign equation on at least one edge, even when all other checks must be near. This also gives full rank for **any** prescribed root paths. If all the corresponding walk sums were even for a nonzero mask, their path signs would solve that very equation. The collision itself was never used as a separating edge. A proof from parity witnesses alone therefore faces a concrete obstruction.

## Reproduction

[JointWinding.lean](disjoint-boxes/JointWinding.lean) imports [WindingChecks.lean](disjoint-boxes/WindingChecks.lean). The [Lean receipt](joint-winding-verification.json) covers the sign certificate, its matrix product bound, the rate calculation and the seven-step statement for joint winding. The signed triangle extension, the eight-bit rank theorem and the eight-bit limitation are written arguments. From the research directory, run the following command with Python 3.10 or later to reproduce the [exact result](disjoint-boxes/joint-winding-replay.json). No numerical solver is needed.

```sh
python3 -I disjoint-boxes/joint_winding.py | diff - disjoint-boxes/joint-winding-replay.json
```
