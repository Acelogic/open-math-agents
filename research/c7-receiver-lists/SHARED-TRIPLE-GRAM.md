# A shared projection bound for triples on the seven-cycle

For an independent code $C\subseteq(\mathbb Z/7)^n$, put $M=|C|$. The [weighted count](TERNARY-RECEIVER-TRIPLES.md) is
\[
 Z(C)=\sum_{x,y,z\in C}\prod_j w(x_j,y_j,z_j),
\]
with repetitions allowed. The symmetric weights on equal letters, two adjacent letters, three consecutive letters, and two letters at distance two are respectively $18,11,4,2$. All other triples have weight zero.

**Theorem.** For every positive length,
\[
 \boxed{Z(C)\le (27.00029236)^n M < (89.578)^n}
\]
for $M>0$, with the empty case immediate. This improves the edge-cover estimate $94.410^n$. It also passes the obstruction above $91.18$ for methods that optimize a private third-word set for each pair. The proof uses a single shared family of orthogonal projections.

A second certificate proves a limitation. For the class of projection bounds defined below, even a fresh joint certificate on an arbitrary block of $k$ coordinates has per-site upper estimate **greater than 89.5776** when combined with the Lovász cardinality bound. This limits this method. It gives no lower bound of that size on $Z$ itself. The [strict capacity question](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open. A universal bound of $89.43^n$ would suffice by the translation argument.

## The projection bound

Use a real vector $v_x$ for each letter with $\|v_x\|^2\le D$ and $\langle v_x,v_z\rangle=0$ for nonconfusable letters. Write $V$ for the matrix of columns $v_x$ and $G=V^\top V$. Choose orthogonal projections $Q_y$ with mutually orthogonal ranges for nonconfusable $y,y'$. Define $P_y=V^\top Q_yV$. For each $y$ use a real symmetric, entrywise nonnegative matrix $H_y$ satisfying
\[
 P_y\pm H_y\succeq0,\qquad
 H_y(x,z) H_z(y,x) H_x(z,y)\ge w(x,y,z)^3.
 \tag{1}
\]
The three factors can differ. This freedom sharpens the estimate.

For a word $y$ take the tensor products of the corresponding projections and matrices, writing $Q[y]$, $P[y]$, $H[y]$. If $P\pm H$ and $P'\pm H'$ are positive semidefinite, then so are $P\otimes P'\pm H\otimes H'$. Expand as half the sum of products with matching or opposite signs. By induction $P[y]\pm H[y]\succeq0$. The subspaces of $Q[y]$ for distinct members of $C$ are orthogonal, so
\[
 \sum_{y\in C} H[y]\preceq\sum_{y\in C}P[y]\preceq G^{\otimes n}.
\]
Test against the indicator vector of $C$. The right-hand side contributes at most $MD^n$ because the off-diagonal terms on $C$ vanish. Consequently the ordered triple sum with factors $H_{y_j}(x_j,z_j)$ is at most $MD^n$. Its two cyclic permutations have the same sum. Taking their geometric mean term by term, then applying Hölder, proves $Z(C)\le MD^n$.

## A rational realization

All blocks here are seven by seven. Divide the [upper certificate](disjoint-boxes/shared-triple-gram-certificate.json) by its denominator $10^8$. Its input Gram matrix $G$ is circulant with diagonal $D=27.00029236$, adjacent entries $14.95218561$, and zeros elsewhere. Write $X_i(x,z)=X(x-i,z-i)$ for the simultaneous rotation of a block. Make a symmetric Gram matrix with eight families of columns $V,U_0,\ldots,U_6$:
\[
 V^\top V=G,\quad V^\top U_i=U_i^\top U_i=P_i,\quad
 U_i^\top U_{i+1}=A_i .
\]
Use transposes for the reverse edges and zero for other pairs of distinct anchor families. Positive definiteness gives actual vectors. Since $U_i^\top(V-U_i)=0$, projection onto the range of $U_i$ maps $V$ to $U_i$. The zero blocks give precisely the required orthogonality. The matrices $P\pm H$ are positive definite, and the rotations of $H$ pass all 343 product inequalities in (1).

Put $c=\cos(\pi/7)$, $\theta=7c/(1+c)$. The [Lovász bound](https://doi.org/10.1109/TIT.1979.1055985) gives $M\le\theta^n$. The exact computation uses $0.90096886790241<c<0.90096886790242$, from the increasing branch of $8c^3-4c^2-4c+1=0$ on $[3/4,1]$, to check $D\theta<89.578$.

## A lower limit on the method at every block size

Allow arbitrary new vectors, projections and matrices satisfying (1) on the alphabet of $k$-letter words. Use nonconfusability in the strong power and replace $w$ by its product over the $k$ sites. Let $D_k$ be any upper bound on the squared input norms in this construction. We prove
\[
 D_k\ \ge\ \left(\frac{27000233068908}{1000001456633}\right)^k,
 \qquad \theta D_k^{1/k}>89.5776 .
\]
There is no symmetry or dimension restriction on the competing construction.

The [second certificate](disjoint-boxes/shared-triple-gram-dual.json) has input vectors $u_x$ with Gram matrix $R$, common squared norm $r=1000001456633$, and **zero inner products on adjacent letters**. It supplies projections $L_i$ with $L_i L_j=0$ for adjacent letters, and entrywise nonnegative symmetric matrices $C_i$ satisfying
\[
 U^\top L_i U\succeq \pm C_i,\qquad U=(u_0,\ldots,u_6).
\]
Here and below a two-sign statement holds for each sign. To obtain these projections, form the Gram matrix of $U,B^{(0)},\ldots,B^{(6)}$. Its mixed blocks are $U^\top B^{(i)}=B_i$, and
\[
 ((B^{(i)})^\top B^{(j)})(x,z)=F_{j-i}(x-i,z-i)
\]
where $F_d$ is the block at index $d$ of the stored list. Blocks $F_1,F_6$ vanish. Take $L_i$ to project onto the range of $B^{(i)}$. Because $U+B^{(i)}$ has the same orthogonal complement component as $U$,
\[
 U^\top L_i U \succeq R-(U+B^{(i)})^\top(U+B^{(i)})
 = -B_i-B_i^\top-(B^{(i)})^\top B^{(i)}=:T_i.
\]
The replay checks $T_0\pm C_0\succeq0$ with $C_0$ the stored matrix C. The other letters follow by rotation.

Tensor these second-certificate objects over $k$ coordinates, using square brackets as above. If two distinct words are confusable then at least one coordinate is adjacent. Thus their second projections are orthogonal, and the corresponding entry of $R^{\otimes k}$ vanishes. For nonconfusable words it is the competing first projections that are orthogonal. Hence the projections $Q_y\otimes L[y]$ are mutually orthogonal over **all** $7^k$ middle words.

For the arbitrary competing certificate write $G,P_y,H_y,V$ at block length $k$. Applying the projection sum to $\sum_x v_x\otimes u[x]$ gives
\[
 \sum_y \langle H_y,C[y]\rangle_F
 \le \sum_y \langle P_y,(U^{\otimes k})^\top L[y]U^{\otimes k}\rangle_F
 \le \langle G,R^{\otimes k}\rangle_F\le 7^k D_k r^k.
 \tag{2}
\]
The first inequality follows from taking half the sum of the Frobenius products of $P_y\pm H_y$ with the opposite-sign partners of the second certificate. Each product of positive semidefinite matrices has nonnegative trace. The last inequality uses the complementary zeros in the two input Gram matrices.

Apply arithmetic-geometric mean to each orbit of cyclic permutations of $(x,y,z)$ on the left of (2). By (1) the resulting sum is at least
\[
 \left(\sum_{a,b,d\in\mathbb Z/7} w(a,b,d)
       [C_b(a,d)C_d(b,a)C_a(d,b)]^{1/3}\right)^k .
\]
This expression factors because the second certificate is a tensor power. The competing certificate need not factor. By rotation the inner sum equals seven times the part with $b=0$. Rounding each cube root down to an integer gives at least $7\cdot27000233068908$. Comparing with (2) proves the stated limit.

## Reproduction

Run the [integer verifier](disjoint-boxes/shared_triple_gram.py) with Python 3 in isolated mode. The [replay output](disjoint-boxes/shared-triple-gram-replay.json) records all six matrix sizes, leading-minor digests, determinants and rational comparisons. Two 56-by-56 and four 7-by-7 positive definiteness checks use Sylvester’s criterion and fraction-free elimination. The search used numerical semidefinite optimization and geometric means. The final certificates contain integers and the verifier requires only the standard library. The tensor and projection arguments are in prose. They have not been checked in Lean.
