# Counting changes of coordinates that avoid all seven-cycle collisions

Write $D=\{0,1,-1\}\subset\mathbb F_7$. Two words are near if all differences belong to $D$. A collision is a near pair with distinct message labels. Put

$$
c=\cos(\pi/7),\qquad \theta=7c/(1+c),\qquad B=7^{53/86}<\theta.
$$

The [systematic reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544) seeks a collision for **every** encoder with $53t$ raw and $33t$ check letters. Here are two counts at that rate.

* **Fixed messages, changed checks.** Fix any function $F:\mathbb F_7^{53t}\to\mathbb F_7^{33t}$ and take a uniform linear map $A$ of the same dimensions. For $t\ge26$, the fraction for which $x\mapsto(x,F(x)+Ax)$ avoids collisions is at most $2^{-(40t)^2/1024}$. This holds even if we only test one fixed cube with two adjacent letters on each of $40t$ raw coordinates and all other raw letters fixed. For $t\ge272$, except with probability $2^{-(40t)^2/2048}$ or less, **every** such cube contains a collision simultaneously.
* **Any code, changed coordinates.** For any $M\ge B^N$ labeled words on $N$ letters, fix a block of $b\ge1024$ coordinates with $1000b\ge N$. Keep the other coordinates fixed. At most $(6/5)2^{-b^2/1024}$ of invertible linear changes on the block yield a code without collisions. Section 5 gives many disjoint collisions surviving adaptive linear measurements.

These estimates apply to each fixed starting code. They do not rule out exceptional choices, including the original code. The [strict capacity gap](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) remains open.

## 1. A count for successive choices of columns

Use $G=\mathbb F_7^n$, $\chi_s(a)=\exp(2\pi i\,s\cdot a/7)$ and $S_z(a)=\Re\sum_s z_s\chi_s(a)$. Orthogonality gives

$$
\mathbb E_{a\in G} S_z(a)^2 \le \sum_s |z_s|^2.
$$

Begin with real $0\le p_s\le1$ and $p_0=1$. Before each column $a\in G$ is chosen, fix complex $h_s$ with $|h_s|\le1$ and $h_0=1$. These may depend arbitrarily on the earlier columns. Require $S_{ph}(a)=0$ to pass, then update

$$
p'_s=p_s w_s,\qquad w_s=(1+\Re(h_s\chi_s(a)))/2.
$$

Suppose $m\ge1024$ and initially $V=\sum_s p_s^2\le(11/5)^m$. Then at most $|G|^m 2^{-m^2/1024}$ ordered lists of $m$ columns pass all the tests. All estimates below are conditional on the current prefix. The real case $h_s=1$ is verified in Lean. We give the complex extension here because it allows nonlinear encoders.

Set $R=2^{m/24}$, $d_s=\min(p_s,Rp_s^2)$, $q_s=p_s-d_s$ and $P=\sum_s d_s$. The updated quantities satisfy $V'\le V$, $1\le P'\le P\le RV$, $d'_s\le w_s d_s$ and $R q_s^2\le d_s$. For the last inequality, if $d_s=p_s$ the residual is zero, and otherwise $0\le q_s\le p_s$.

**When $V>R$**, call a choice exceptional if $V'>(2/5)V$. Squaring $w_s$ gives

$$
V'=\sum_s p_s^2(1/4+|h_s|^2/8)+X(a),\qquad
X(a)= S_{p^2 h}(a)/2 + S_{p^2 h^2}(2a)/8 .
$$

The first term is at most $3V/8$. Doubling permutes $G$. The triangle inequality in mean square and $\sum p_s^4\le V$ give $\mathbb E X^2\le 25V/64$. An exceptional choice has $X>V/40$, so its fraction is at most $625/V\le625/R$.

**When $V\le R$**, call a choice exceptional if $|S_{qh}(a)|>P/10$. Its fraction is at most $100/(RP)\le100/R$ by the residual inequality. Whenever a nonexceptional choice passes,

$$
2P' \le P+S_{dh}(a)=P-S_{qh}(a)\le 11P/10 .
$$

To count the steps, use the nonnegative quantity

$$
L=\begin{cases}
\log(V/R)/\log(5/2)+1+2\log R/\log(20/11), & V>R,\\
\log P/\log(20/11), & V\le R.
\end{cases}
$$

It never increases and drops by at least one on each nonexceptional pass. When crossing the threshold, $P'\le R V'\le R^2$ accounts for the change of formula. Initially $L\le(5/6+1/10)m+1$ since $(11/5)^{24}<2(5/2)^{20}$ and $2^5<(20/11)^6$. Thus every passing list has at least $m/16$ exceptional columns, already for $m\ge240$.

Put $s=2^{m/512}$. Give each exceptional column weight $s^{16}$ and all others weight one. Since $R/s^{16}=2^{m/96}\ge625$, the sum of outgoing weights is at most $2|G|$ for every prefix. Multiplying along each path and summing gives at most $(2|G|)^m$, whereas each passing path contributes at least $s^m$. The claimed bound follows from $(2/s)^m\le2^{-m^2/1024}$.

## 2. Applying the count to arbitrary changes of checks

Use the [Lovász](https://doi.org/10.1109/TIT.1979.1055985) weights

$$
\lambda_j=\frac{c+\cos(2\pi j/7)}{1+c},\qquad
\lambda_s=\prod_i\lambda_{s_i},\qquad
K(x)=\sum_s\lambda_s\chi_s(x).
$$

Here $0\le\lambda_s\le1$, $\lambda_0=1$. In one coordinate the kernel equals $\theta$ at zero, $\theta/(2c)$ at $\pm1$ and zero elsewhere. In several coordinates it is the product. The sum of the squared single-letter weights is $7(c^2+1/2)/(1+c)^2\le51/20$ by character orthogonality and $1/2\le c\le91/100$.

Let $f:\{0,1\}^m\to G$ be arbitrary. We count the choices of $a_1,\ldots,a_m$ for which the $2^m$ words

$$
f(x)+\sum_i x_i a_i
$$

are pairwise non-near. After choosing $j$ columns, split the cube into faces indexed by the remaining bits $y$. For each frequency $s$, let $U_s(y)$ be the average of $\chi_s$ on the partially changed words in that face. Define $p_s=\lambda_s\mathbb E_y|U_s(y)|^2$. Initially $p_s=\lambda_s$.

To merge the two faces with next bit zero and one, write $U_0(y),U_1(y)$ for the two averages at the same frequency, now indexing by the shorter suffix. The new average is $(U_0(y)+\chi_s(a)U_1(y))/2$. Consequently

$$
p'_s=\big(p_s+\Re(z_s\chi_s(a))\big)/2,\qquad
z_s=\lambda_s\mathbb E_y \overline{U_0(y)}U_1(y).
$$

We have $|z_s|\le p_s$ by $2|uv|\le|u|^2+|v|^2$, and $z_0=p_0=1$. Take $h_s=z_s/p_s$ when $p_s>0$, and zero otherwise. These values are known before choosing $a$. This is exactly the update in Section 1.

If the final words are pairwise non-near, within each face the unused columns only add a common translation. Expanding $|U_s|^2$ and summing with $\lambda_s$ therefore gives $\sum_s p_s=K(0)/2^j$, as only diagonal pairs contribute. Every merge halves the sum and hence passes. This proves the bound whenever $(51/20)^n\le(11/5)^m$.

Take $n=33t$, $m=40t$. The condition follows from $(51/20)^{33}<(11/5)^{40}$. A cube in the raw alphabet is a translate of a binary cube, even when it wraps around from six to zero. The linear change contributes a common translation and the $40t$ relevant columns. For $t\ge26$ this gives the first bound. There are at most $7^{53t}2^{53t}$ cubes over all choices of active coordinates. The union bound gives the simultaneous assertion since $4\cdot53t\le(40t)^2/2048$ for $t\ge272$.

For linear $f$ its columns can simply be absorbed into $A$. A collision then means a nonempty signed sum of columns lands in $D^n$. The Lean theorem `count_linear` handles this case. The face argument establishes the extension to arbitrary $f$ in writing.

## 3. Counting directions in an arbitrary code

A list $a_1,\ldots,a_m$ in $\mathbb F_7^b$ reaches the elements $\sum_i e_i a_i$ for $e\in D^m\setminus\{0\}$. This can include zero for a dependent list. Write the labeled words as $(u_x,v_x)$ of lengths $b,k$, with $M$ labels. Call a list safe if it does not reach zero and every two distinct labels with near $v$ have distinct $u$ with difference outside the reached set.

**Direction theorem.** For $m\ge1024$ and $7^b\theta^k\le(11/5)^m M$, the number of safe lists is at most

$$
7^{bm} 2^{-m^2/1024}.
$$

If distinct labels have the same $u$ and near $v$, there are no safe lists. Otherwise put

$$
g(d)=\frac{1}{M\theta^k}\sum_{x,y:\ u_x-u_y=d} K(v_x-v_y).
$$

Then $g\ge0$, $g(0)=1$ and $g$ vanishes on every element reached by a safe list. Its Fourier transform using positive exponents is real and nonnegative, since

$$
\widehat g(s)=\frac1{M\theta^k}\sum_t\lambda_t
\left|\sum_x\chi_s(u_x)\chi_t(v_x)\right|^2.
$$

The constant term gives $\widehat g(0)\ge M/\theta^k$. Take $p_s=\widehat g(s)/\widehat g(0)$, so $0\le p_s\le1$, $p_0=1$. By evenness and inversion, $S_p(d)=7^b g(d)/\widehat g(0)$. In particular

$$
V\le\sum_s p_s=7^b/\widehat g(0)\le7^b\theta^k/M.
$$

Use Section 1 with $h_s=1$. The update has the identity

$$
4 S_{p'}(z)=2S_p(z)+S_p(z+a)+S_p(z-a).
$$

The first column passes. If $z$ is reached by the remaining list, the original list reaches $z,z+a,z-a$, so all three terms vanish. Induction proves every safe list passes. This proves the direction theorem and is formalized as `count_code`.

## 4. Changing a block of symbols

Take $m=b$, $k=N-b$ and an invertible change $T$ of the block. The columns of $T^{-1}$ are safe exactly when the code $(Tu_x,v_x)$ has no collision. Inversion preserves the uniform distribution on invertible matrices. At least $5/6$ of all square matrices over $\mathbb F_7$ are invertible, by exposing columns and bounding the failure probability by $\sum_{i=1}^b 7^{-i}<1/6$.

In fact the direction theorem applies to every subcode of size $M'\ge M/2^{b/256}$ under the hypotheses in the introduction. Indeed

$$
\frac{7^b\theta^{N-b}}{M'} \le
\left[\frac7\theta\left(\frac\theta B\right)^{1000}2^{1/256}\right]^b
< (11/5)^b .
$$

To check this, $\theta$ is the root above three of $x^3+7x^2-49x+49=0$, by the seven-cycle cosine identity. The cubic increases there. Bracketing gives $3.317667<\theta<3.3176673$ and $B<3.317667$. Replace $2^{1/256}$ by $1.0028$ and $\theta$ by its upper endpoint in the simplified expression $7\theta^{999} B^{-1000}2^{1/256}$. Raising to the 86th power gives the integer check in the replay.

## 5. Disjoint collisions that survive limited extra information

For a fixed block, let $b\le d\le N$ and fix any $d$ coordinates including the block. Set

$$
r=\left\lfloor b^2/(4096d)\right\rfloor,\qquad J=2^{\lfloor b/512\rfloor}.
$$

Except for a fraction at most $2^{-b^2/8192}$ of invertible block changes, **every** procedure asking up to $r$ successive $\mathbb F_7$-linear questions about the $d$ letters leaves at least $J$ disjoint colliding pairs with identical answer transcripts. The procedure can be chosen after seeing the change. Each question may depend on the earlier answers. The questions concern each transmitted word separately using the same deterministic rule.

Indeed, pad shorter procedures with zero questions. Each leaf on the original words is defined by $r$ linear equations with specified right sides, because the block change is linear and all earlier answers on that path are fixed. This leaves at most $7^{r(d+1)}$ possible cells across **all** changes and procedures. One leaf in each tree has at least $M/7^r$ labels.

For each possible cell of at least that size, partition its labels in advance into $J$ nearly equal groups. Each group contains at least $M/(2\cdot7^r J)\ge M/2^{b/256}$ labels. Here $r\le b/4096$, $7<2^3$ and $b\ge1024$, so $2\cdot7^r J\le2^{b/256}$ and the rounding estimate applies. By Section 4 and a union bound the fraction with any collision-free group is at most

$$
7^{r(d+1)}J(6/5)2^{-b^2/1024}\le2^{-b^2/8192}.
$$

Outside this event the large leaf supplies a pair in every group, with no repeated labels. Extra symbols depending only on the transcript, or a translation of the transmitted word depending only on the transcript, preserve those collisions. In particular for $d=b$ this covers any additive linear repair of the changed block of rank at most $\lfloor b/4096\rfloor$, since it factors through that many linear questions.

## 6. Verification and remaining issue

[Lean source](disjoint-boxes/CollisionDirections.lean) · [Dependency](disjoint-boxes/ErasureOrthogonal.lean) · [Verification receipt](collision-directions-verification.json) · [Exact arithmetic and finite examples](disjoint-boxes/collision_directions.py) · [Replay output](disjoint-boxes/collision-directions-replay.json)

Lean 4.33.1 checked 54 declarations. The audit covers the real update with $h_s=1$, the linear signed-sum count and the direction theorem for arbitrary codes. The complex update, nonlinear face argument, invertible-matrix conversion, numerical specialization and adaptive measurements are written arguments. The replay checks the scalar inequalities exactly. From the research directory run

```sh
python3 -I disjoint-boxes/collision_directions.py | diff - disjoint-boxes/collision-directions-replay.json
```

The finite examples exhaust all 2,401 two-by-two matrices for each case. Of 2,016 invertible changes, eight preserve a specific ten-word two-letter code. Appending a fixed nonlinear check increases this to 216. On a binary square, adding linear checks succeeds for 1,000 choices with zero offset and 648 choices with the nonlinear offset $(i,j)\mapsto (ij,2ij)$. These examples check the collision tests at small sizes outside the asymptotic estimates.

The remaining issue is the exceptional set. The count limits its density, yet $7^{bm}2^{-m^2/1024}$ is very large for $m=b$. Even if every nonzero perturbation failed, the original encoder could still work. To move from this count to exclusion, one would need another argument, for example that a zero-error encoder forces too many successful changes or that some required prefix has no successful continuation.
