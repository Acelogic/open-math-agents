# Integer counts and consistent samples at almost the Lovász rate

An exact real optimum need not survive rounding. Here most of the constraints survive even when every entry counts ordered pairs on the correct integer lattice. We give an existence proof, with [rational checks](disjoint-boxes/flat_bounds.py) of its numerical estimates. The underlying [real interpolation theorem](FLAT-PAIRS.md) has a Lean proof. This integer argument is outside Lean.

## Statement

Write $G=(\mathbb Z/7)^n$, $N=7^n$, $U=\tau^n$, $p=\tau/7$, where $\tau$ is the Lovász number of the seven-cycle. Use $n\ge200000$ and **any integer**
$$
                 U/14\le M\le(1-0.81^n)U.
$$
Choose either row of the table.

| Hamming radius $d n$ | Sample size $q$ | Decay factor $\eta$ |
|:--|:--|:--|
| $33n/200$ | $\lfloor1.001^n\rfloor$ | $0.997$ |
| $7n/50$ | $\lfloor1.03^n\rfloor$ | $0.915$ |

There is a single table $A:G\to\mathbb Z_{\ge0}$ with the following properties.

1. $A(0)=M$, $A(-z)=A(z)$, $\sum_z A(z)=M^2$, and $A$ vanishes at every nonzero near word and every nonzero word of Hamming weight at most $dn$. The matrix $F_{xy}=A(x-y)/M$ is positive semidefinite.
2. On any set of at most $q$ different message labels there is a joint law of actual codewords with a uniform common translation, consistent under all restrictions. Each two-label difference has exactly the distribution $A(z)/(M(M-1))$ at $z\ne0$ and zero mass at zero.
3. On each union of regions from the [weighted result](FLAT-PAIRS.md#local-weighted-inequalities), there are $M$ actual codes containing the origin whose indicator sum at every point of the region equals $A$. All proper edge cylinders with $D$ unrestricted positions satisfy the cap $\sum_{z\text{ in cylinder}}A(z)\le M\lfloor\tau^D\rfloor$.
4. If $M\le U/2$, all shifted hypermetric inequalities for the translated membership moments hold.

The codes used for one region need not extend to the codes for another region. The joint laws of a few labels have no prescribed conditional law for **all** $M$ labels. In particular these assertions do not establish the matrix split involving three-point counts in [Theorem 3](FLAT-PAIRS.md). They do not give a length-$n$ code of size $M$.

## Start from a real table with holes

Apply the interpolation proof at $t=0$ to the far points in the Hamming ball. The initial table is then exactly $f_0$ because the empty-set term vanishes. Write $S$ for the deleted far points and $f$ for the result. With $z=30,37$ respectively in the two rows,

$$
    |S|p^n\le [z^d(1+6/z)p]^n\le\eta^n.
$$

This fits the interpolation budget. The proof gives $|f-f_0|\le 6\eta^n p^n$ outside $S$. A permitted difference is far and has weight greater than $dn$. At such a difference with $j$ far letters,

$$
                |f(x)/p^n-1|\le 0.7^j+6\eta^n.
$$

In particular $f$ is positive on every permitted difference. Put $B(0)=M$ and $B(x)=M(M-1)f(x)/(U-1)$ elsewhere. Its sum is $M^2$. Its convolution eigenvalues are at least
$$
           M\big(1-(M-1)/(U-1)\big)\ge M\cdot0.81^n,
$$
by decomposing the table into a positive multiple of $f$ and a point mass.

## Rounding exactly

Keep zero fixed. Choose one representative of each pair $\{z,-z\}$ away from zero. Round each representative down. The sum of the discarded remainders on the representatives is an integer $R<N/2$, since $M(M-1)$ is even. If $R>0$, allocate $R$ independent extra units with probabilities proportional to the remainders. Copy each resulting count to its negative. The sum, symmetry, nonnegativity and zero set of prohibited cells are preserved.

For a single Fourier coefficient each draw contributes a number in $[-2,2]$ including its reflected copy. The expectation is the original coefficient. The probability of a drop by at least $0.01 M\cdot0.81^n$ anywhere is at most

$$
 N\exp\left(-\frac{M^2\,0.81^{2n}}{80000R}\right)
 \le N e^{-10n}.
$$

This is the one-sided bounded-draw inequality of [Hoeffding](https://doi.org/10.1080/01621459.1963.10500830). The exponent estimate uses $\tau^2\,0.81^2/7>1.03$ and $1.03^n>10^{10}(n+1)$. For each cell, the $n$th falling factorial of its number of extra units has expectation at most one because the mean is below one. The probability of at least $n$ extra units in any cell is at most $N/n!$, using $n!\ge16^{n-15}$. The two failure probabilities sum to less than one. Fix a successful rounding $A$, also allowing the case $R=0$.

Then $F$ is positive semidefinite. When $M\le U/2$ its smallest eigenvalue is at least $0.49$. Set $g(0)=0$ and $g(z)=N A(z)/(M(M-1))$ for $z\ne0$. This function has uniform mean one. Its deviation from $f(z)/p^n$ off zero is bounded by

$$
            \frac{2}{U-1} + 392(n+1)(7/\tau^2)^n .
$$

Indeed the two sources of error are the factor $U/(U-1)$ and the cell rounding. Each term is at most $0.915^n$ at the stated lengths, since $(7/\tau^2)1.03<0.915$. Thus $1/5\le g\le2$ on every permitted cell. On words with at least $n/4$ far symbols we have $|g-1|\le 10\eta^n$, using $0.7<0.915^4$.

## Extending the pair law to many labels

Use $q$ independent uniform words as a reference measure, with $s=\binom q2$ pairs. Call a difference exceptional when it has fewer than $n/4$ far letters. Its reference probability is at most
$$
 \varepsilon=0.81^n,\qquad
 \Pr(J<n/4)\le 4^{n/4}\mathbb E[4^{-J}]
              = [4^{1/4}(4/7)]^n
$$
where $J$ counts far letters. Every forbidden difference, including zero, is exceptional. Retain tuples with all differences permitted and at most one exceptional pair.

For an even function $h$ supported on the permitted differences define the affine expression
$$
                   W_h=\sum_{i<j}h(X_i-X_j)-(s-1).
$$
We seek a density equal to $W_h$ on retained tuples and zero elsewhere. Fix a permitted value $z$ of $X_1-X_2$. Each other difference is individually uniform before truncation, even conditional on this value. Thus the conditional expectation of $W_h$ before truncation equals $Th(z)-(s-1)$ where
$$
     Th=h+(s-1)\overline h\,\mathbf1_{\rm permitted}
$$
on the space of supported even functions and the bar denotes uniform mean. The inverse has sup norm at most two. Explicitly subtract $(s-1)\overline h\,\mathbf1_{\rm permitted}/(1+(s-1)\Pr(\text{permitted}))$ from $h$ to apply $T^{-1}$.

Write $R(h)(z)$ for the conditional expectation of $W_h$ times the discarded-tuple indicator, extended by zero outside the permitted set. It is even by swapping the first two labels. Since one of the other differences must be exceptional for any discard, the conditional discard probability is at most $s\varepsilon$. Hence $R$ is $s^2\varepsilon$-Lipschitz and $\|R(g)\|_\infty\le 3s^2\varepsilon$. Because $\overline g=1$, the desired equations are equivalent to
$$
                       h=g+T^{-1}R(h).
$$
This is a contraction with factor at most $2s^2\varepsilon<1/2$. Its unique solution satisfies $\|h-g\|_\infty\le12s^2\varepsilon$. On every retained tuple
$$
 W_h\ \ge\ 1/5-10s\eta^n-12s^3\varepsilon>0.
$$
Both composite bases $q^{2/n}\eta$ and $q^{6/n}0.81$ are at most $0.999$, and $0.999^{200000}<10^{-80}$. This proves nonnegativity. The pair expectation equation gives total mass one and the exact required marginal. Exchangeability and common-translation invariance are built in. Taking restrictions gives the entire consistent family. All finite equations here are rational, so the unique density can also be taken rational.
## Integer realizations on regions

Fix a nonempty union as in the weighted result. Its cover gives a random independent set with every point covered with probability at least $1/R_0$, where $R_0 p^n<1/25$. Take $M$ independent sets from this distribution. Delete near words and add the origin to each. Every far point in the region has expected multiplicity at least $25Mp^n$, whereas its required count $A(z)$ is at most $2Mp^n$ by the bound on $g$. The chance of falling below half the mean is at most $\exp(-25Mp^n/8)$ by the binomial lower tail. Since $Mp^n\ge(3/2)^n/14$, a union bound suffices. Delete excess copies separately at each point. This attains the required counts, with the origin included exactly $M$ times.

For an edge cylinder $B$ on $s\ge1$ fixed edges let $D=n-s$. If $D\le0.741n$, apply the preceding assertion. Each restricted code projects injectively to an independent set on its $D$ free coordinates, so its size is at most $\lfloor\tau^D\rfloor$.

For $D>0.741n$ use the elementary formula for $f_0$. The product of $K$ sums to at most $(2p)^s$ in absolute value on $B$, since $\sum K=1$ and $|K|\le p$. Also $|B|p^n=(2p)^s\tau^D$. Interpolating to zero on $S$ cannot increase a value there. Off $S$ the increase is at most $6\eta^n p^n$. The scaling factor $(M-1)/(U-1)$ is at most one. Including the rounding errors and the origin gives
$$
 \frac1M\sum_{z\in B} A(z)
 \le 1+(2p)^s\left[1+\tau^D
 \left(1+6\eta^n+\frac{n+1}{Mp^n}\right)\right]
 \le\lfloor\tau^D\rfloor .
$$
For the last inequality $2p<0.95$, the two errors in parentheses total less than $0.001$ and $\tau^D>1000$.

## All integer weights, for $M\le U/2$

These inequalities have the same form as for the first two moments of a randomly translated code. Let $\rho=M/N$. For integer weights $w$ on $G$ take the formal moments
$$
 \mathbb E X=\rho\sum_x w_x,\qquad
 \mathbb E X^2=\rho\,w^\top F w.
$$
We claim $\mathbb E X^2-(2r+1)\mathbb E X+r(r+1)\ge0$ for every integer $r$. Equivalently the variance must be at least $\{\mathbb E X\}(1-\{\mathbb E X\})$. Subtract an integer constant from $w$ to make $|\bar w|\le1/2$. Since $F\mathbf1=M\mathbf1$, this shifts the mean by an integer and preserves the variance.

Write $s=\rho\sum|w_x|$ and $a=|\mathbb E X|$. The estimate for $g$ with $j\ge1$ gives $g\le1.8$, so $0\le F_{xy}\le1.8\rho$ off the diagonal. Write $P,Q$ for the sums of the positive and the absolute negative weights respectively. From $w_x^2\ge|w_x|$, keeping only opposite-sign cross terms as potential losses, we get
$$
    \mathbb E X^2\ge s-3.6\rho^2PQ=s-0.9s^2+0.9a^2 .
$$

For $s\le 5/9$, use $a\le s$ and monotonicity of $x-0.9x^2$ on $[0,5/9]$ to obtain $\mathbb E X^2\ge a$. This gives all the required inequalities since $a<1$. For $s>5/9$ use $F\succeq0.49 I$ on the centered weights. If $|\bar w|\le1/100$,
$$
 \operatorname{Var}X
  \ge0.49\rho\left(\sum w_x^2-N\bar w^2\right)
  \ge0.49(0.99)s>1/4.
$$
If $1/100<|\bar w|\le1/2$, the same expression is at least $0.49 M|\bar w|(1-|\bar w|)\ge0.49M/200>1/4$. This proves the claim.
## Applying this to the code with translations

Take the [linear-strength reduction](UNIFORM-TAGS.md) with integer $m\ge9$ and
$$
    n=2192470m,\qquad n'=2193000m,\qquad k=284m,\qquad b=530m.
$$
It gives linear maps $P,T$ of a key space of dimension $k$ into the first $n$ and last $b$ positions, with $\operatorname{im}T$ a separating code of size $7^k$ and $L=\{(Ps,Ts)\}$ projecting onto any $40m$ positions. Let $M$ be the largest power of seven at most $U/2$. Then $M>U/14$ and
$$
 M'=7^k M>7^{1351500m}
$$
since $\tau^{2192470}>1.37\cdot7^{1351216}$ and $1.37^9>14$. This is above the proposed bound for **real codes** in that reduction. Define integer counts on the larger group by
$$
   A'(v,Ts)=7^k A(v-Ps),\qquad A'(v,t)=0\quad(t\notin\operatorname{im}T).
$$

They sum to $(M')^2$ and have value $M'$ at zero, are multiples of $7^k$, and vanish on all nonzero near differences. They are constant on translates of $L$, giving exactly uniform difference counts on all sets of up to $40m$ coordinates. In each coset of $H=G\times\operatorname{im}T$ the matrix of normalized counts is the old one with its rows and columns repeated $7^k$ times after relabeling. There are zero cross terms between distinct cosets. This proves positivity. For the shifted hypermetric tests, average over a uniform choice of coset, translating it to $H$. Within it replace each integer weight by the sum of weights on the corresponding $L$-orbit, then apply the base inequality. Indeed the first and second moments computed this way have density factor $(M/N)/[G':H]=M'/7^{n'}$, where $G'$ is the larger group.

For the label laws, randomly order all base-label/key pairs without replacement and restrict to the requested labels. Only the base labels used in the restriction require word samples. For each selected pair $(i,s)$ use $(X_i+Ps,Ts)$ and add a common uniform translation. These laws agree on restrictions to at most $q$ labels, and even permit sampling $q$ entire base-label orbits with known keys. Different keys are separated by the tag. For a specified key difference $s$, there are $7^k$ ordered key pairs. A zero payload difference after subtracting $Ps$ occurs exactly for the same base label. Counting these and the different-label pairs gives precisely $A'(v,Ts)$ for each nonzero difference in expectation over all ordered labels, as required. This claim concerns separation in the lifted code. The Hamming radius from the base construction is only imposed on the base differences.

For the integer realizations on regions, take up to $1.0001^{n'}$ lifted regions. In each allow $D\le20n'/27$ free projected coordinates, with **each omitted coordinate confined to at most two letters**. On the slice with tag $Ts$, pull back the payload by $Ps$. Each resulting piece has dimension at most $20n'/27<0.741n$ with the required fiber size. Over all keys there are at most $7^k1.0001^{n'}<1.00036^n$ pieces. Use the base construction on their union, extend each of the $M$ local codes by *all* keys and repeat each resulting code $7^k$ times. These $M'$ codes all contain zero and are invariant under $L$. At every requested point the multiplicity equals $A'$.

Finally in a proper edge cylinder let $D_0,D_1$ be the free payload and tag dimensions. At most $\lfloor\tau^{D_1}\rfloor$ keys are eligible, by projection of the tag code. At each key the total base count is at most $M\lfloor\tau^{D_0}\rfloor$ by the base cylinder estimate, or by $M\le\tau^n$ for unrestricted payload. After multiplying by $7^k$ this gives the required bound $M'\lfloor\tau^{D_0+D_1}\rfloor$.

Consequently a proof for the translation construction will have to use some further property of a **single globally consistent code** beyond the conditions listed here. The [verification commands](FLAT-PAIRS.md#verification) reproduce the arithmetic constants and rebuild the underlying real lemmas.
