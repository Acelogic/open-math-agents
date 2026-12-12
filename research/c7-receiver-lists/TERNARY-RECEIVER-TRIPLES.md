# A weighted triple criterion for a strict seven-cycle gap

Let $C$ be an independent set in the strong power $C_7^{\boxtimes n}$. Different words have cyclic distance at least two in at least one coordinate. Write $M=|C|$, $c=\cos(\pi/7)$ and $\theta=7c/(1+c)$. The [target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) follows from bounding an integer count of ordered triples in **ordinary** seven-cycle codes. There are no encoder or balance assumptions.

For three letters use the following symmetric weight $w$. A common receiver is a letter within one step of all three.

| Class | Letters up to a rotation, reflection and reordering | Weight |
|---|---|---:|
| E | all equal | 18 |
| S | two distinct adjacent letters | 11 |
| A | three distinct consecutive letters | 4 |
| R | two distinct letters at distance two | 2 |
| Other | no common receiver | 0 |

Put $Z(C)=\sum_{x,y,z\in C}\prod_i w(x_i,y_i,z_i)$, including repetitions. Let $Z_n$ be its maximum. Then

* For every positive length, the [shared projection proof](SHARED-TRIPLE-GRAM.md) gives $Z(C)\le 27.00029236^n M$ and $Z_n<89.578^n$. The simpler edge-cover estimate below gives $94.410^n$.
* If $\Theta(C_7)=\theta$, then $\sup_n Z_n^{1/n}>89.43008$. In particular **$Z_n\le89.43^n$ at all lengths would prove the strict capacity gap**. This stronger reduction uses just two extra coordinates.
* In fact under equality, every sequence of codes of rate tending to $\log\theta$ contains many distinct triples with the predicted behavior outside one common set of $o(n)$ positions. Their average statistics come from a one-parameter family of laws described below.

The two five-site 367-word codes have exact totals $4\,507\,876\,572$ and $4\,501\,869\,396$, both below $86^5$. A product of any such blocks still has weighted growth below 86 because $Z$ is multiplicative on product codes. Counting only the existence of a common receiver gives 404,850 and 404,784 ordered triples of distinct words, already exceeding the unweighted threshold $10.9215^5$ below.

## The same count is a probability about one packing

Let $O(C)$ be the union of the boxes $x+\{0,1\}^n$ for $x\in C$. The boxes are disjoint by independence. Draw three output words together, independently across sites. At each site use the following experiment.

* With probability $1/5$, give all three outputs the same uniformly chosen letter.
* Otherwise choose a uniform cycle edge and one of the six ordered assignments using both its endpoints, uniformly.

Every letter triple has probability $L/105$ where $L=3$ on equal letters, $L=2$ on two distinct adjacent letters, and $L=0$ otherwise. Direct enumeration gives
\[
 w(x,y,z)=\sum_{i,j,k\in\{0,1\}}L(x+i,y+j,z+k).
\]
Expanding the product and using disjointness proves the exact identity
\[
 \Pr(\text{all three outputs belong to }O(C))=Z(C)/105^n .
\]
The sufficient upper bound becomes $(89.43/105)^n$. Each individual output word is uniform but the three are dependent. The statement concerns one and the same packing on all three draws.

## A two-coordinate reduction by translation

Let $\mathcal Z=\sup_{n\ge1}Z_n^{1/n}$. In fact
\[
 \boxed{\displaystyle \mathcal Z\ \ge\ \frac{120}{49}\Theta(C_7)^3.}
\]
Here the three roles may initially use completely different independent codes. Given three length-$n$ codes $C_1,C_2,C_3$, append the respective tags $(0,0),(0,2),(2,0)$ and take their union. This is an independent code because any two different tags differ by two somewhere. The triples with one word from each designated role have their original weights multiplied by four. Thus if the mixed total is $B$, applying the same construction to the $k$th powers of the three codes gives $Z_{kn+2}\ge4B^k$. Taking roots and letting $k$ grow proves $B\le\mathcal Z^n$. The reverse inclusion uses $C_1=C_2=C_3$, so the mixed and ordinary versions have the same supremum of exponential rates.

For the lower bound take three copies of $C$ and independently translate each by a uniform vector in $(\mathbb Z/7)^n$. Every fixed ordered triple now has independent uniform letters across roles and positions. The 343 letter triples consist of seven of class E, 42 each of S, A and R, and 210 of weight zero. Their mean weight is $(7\cdot18+42(11+4+2))/343=120/49$. The expected mixed sum is $M^3(120/49)^n$, proving the claim by taking a maximum and then a supremum. This argument uses no entropy limit.

If $\mathcal Z\le89.43$, then
\[
 \Theta(C_7)\le(49\cdot89.43/120)^{1/3}<3.3176662<\theta.
\]
An estimate $\mathcal Z\le89$ would imply $\Theta(C_7)<3.312341$. Both estimates on $\mathcal Z$ are open. The translation argument alone says nothing about the distribution of triples in a prescribed, unmodified code. For that purpose we give a separate posterior argument below.

[Lean source](disjoint-boxes/WeightedTripleGap.lean) · [Compiler receipt and axiom audit](weighted-triple-gap-verification.json)

Lean verifies the sufficient implication for $89.43$ directly against the upstream definitions. It leaves the middle copy fixed and sums over the $49^n$ relative shifts of the outer copies. The two tags and the assumed bound give $4M^3 120^n\le49^n(89.43)^{n+2}$. Applying this inequality to all powers of the starting code removes the fixed cost. The theorems `upstream` and `strict_gap` both take the unproved hypothesis `Target`. The audit covers all 18 theorems in the file. To reproduce, compile [ErasureOrthogonal](disjoint-boxes/ErasureOrthogonal.lean), [ReceiverLists](disjoint-boxes/ReceiverLists.lean), [SeparatorColours](disjoint-boxes/SeparatorColours.lean) and then the source with Lean 4.33.1 in the upstream project environment, putting the generated modules on `LEAN_PATH`.

A [different cubic count](RECEIVER-MOMENT.md) uses the actual receiver probabilities. For that count we prove that **any** uniform exponential saving from one in the normalized moment is equivalent to the capacity gap.

## An upper bound from covering the third word

For fixed letters $x,y$, cover the weight function $z\mapsto w(x,y,z)$ by copies of ordinary edges. After rotation and reflection assume $x=0$ and $y=d\in\{0,1,2,3\}$. The following lists give the initial vertex and multiplicity of each edge $\{j,j+1\}$. They reproduce the function exactly.

| $d$ | $(j,\text{multiplicity})$ | Total $N(d)$ |
|---|---|---:|
| 0 | $(5,2),(6,9),(0,9),(1,2)$ | 22 |
| 1 | $(6,4),(0,7),(1,4)$ | 15 |
| 2 | $(0,2),(1,2)$ | 4 |
| 3 | empty | 0 |

A product of edges holds at most one codeword. Hence $Z(C)\le\sum_{x,y\in C}\prod_i N(x_i-y_i)$ using the even extension of $N$. Define the circulant kernel $K(0)=1$, $K(\pm1)=1/(2c)$, zero elsewhere, and $\kappa=1+1/c=7/\theta$. Its Fourier eigenvalues are $1+\cos(2\pi j/7)/c$. They are nonnegative and vanish at $j=\pm3$. Put
\[
 \delta=30c-8(2c^2-1)-22,\qquad L=N+\delta\,1_{\{0\}},\qquad D=(60+\delta)/\kappa.
\]
Then $\delta>0$ and $0\preceq L\preceq DK$ as circulant matrices. Indeed $L$ has eigenvalues $22+\delta+30\cos(2\pi j/7)+8\cos(4\pi j/7)$. At zero there is equality with $DK$, and at $\pm3$ both eigenvalues vanish. For $j=1,2$ the two eigenvalues of $L$ lie respectively in $(38,40)$ and $(8,9)$, while those of $DK$ exceed 48 and 21. The rational replay checks the comparisons directly.

The tensor order is preserved, and $K^{\otimes n}$ restricted to $C$ is the identity. Thus $Z(C)\le D^n M$. The constant Fourier mode also gives $M\le\theta^n$. We obtain $D<28.456650$ and $D\theta<94.410$.

## Erasing a common small set of observations

Suppose now $\log M=n\log\theta-o(n)$ along a sequence. Use natural logarithms. Set $a=c/(1+c)=\theta/7$ and $b=(1-a)/2$. Draw $X$ uniformly in the code and $Y=X+U$ with independent noise probabilities $W(0)=a$, $W(\pm1)=b$. As a matrix $W=K/\kappa$ has eigenvalues in $[0,1]$, so $(W^{\otimes n})^2\preceq W^{\otimes n}$. The output collision probability is at most $a^n/M$. By Jensen,
\[
 L_0=n\log7-H(Y)\le n\log\theta-\log M=o(n).
\]

Start with all sites $T$ and remove a site $i$ whenever $\log7-H(Y_i\mid Y_{T\setminus\{i\}})>\epsilon_n$, where $\epsilon_n=\sqrt{(L_0+1)/n}$. Each removal lowers the remaining entropy deficit by more than $\epsilon_n$. The removed set $E$ therefore has $o(n)$ sites. For every remaining site the conditional output law is close to uniform in mean total variation, by Pinsker. The set is chosen from the code and its distribution, independently of the realized observations. [Entropy and divergence inequalities](https://web.stanford.edu/class/stats311/OldSyllabi/full_notes.pdf)

Given $Y_T$, sample three codewords $X^1,X^2,X^3$ independently from the true posterior. They share a receiver at every site of $T$. Each pair $(X^j,Y_T)$ individually has the original noise law.

## The one-site law has a single free parameter

At a retained site let $r$ be the conditional distribution of $X_i$ given the other retained outputs. The law of the missing output is $r*W$. For an exactly uniform output the only possible inputs are
\[
 r(x)=\tfrac17\left(1+d\cos(6\pi x/7+\phi)\right),\qquad 0\le d\le1/c .
\]
Indeed $W$ kills precisely frequencies $\pm3$. Among the seven phase angles one lies within $\pi/7$ of $\pi$, giving the amplitude bound from nonnegativity. In the approximately uniform case, the distance to this compact set tends to zero in mean, uniformly in $i$. Otherwise a sequence of probability vectors staying a fixed distance away would have a convergent subsequence with uniform convolved limit. The joint law after observing the missing output and drawing the three copies is continuous near the set since all seven output probabilities there equal $1/7$.

For $u_j=X_i^j-Y_i\in\{-1,0,1\}$ the exact conditional formula, averaged over the uniform missing output, is
\[
 \Pr(u_1,u_2,u_3)=\prod_j W(u_j)
 \left(1+h\sum_{j<k}\cos(6\pi(u_j-u_k)/7)\right),\qquad h=d^2/2.
\]
In the product expansion the linear and cubic harmonics vanish on averaging. Only opposite signs survive in a quadratic pair. Thus averaging over the other outputs and over the retained sites preserves the formula up to $o(1)$ for **one common** $h\in[0,1/(2c^2)]$, possibly varying with the code.

Write $F(x,y,z)=\sum_v W(v-x)W(v-y)W(v-z)$ and $g=2c^2-1$. Let $p_j(h)$ be the resulting class probabilities. Grouping the 27 ordered noise triples gives

| $j$ | $F_j$ | $p_j(h)$ |
|---|---|---|
| E | $a^3+2b^3$ | $F_E(1+3h)$ |
| S | $ab(a+b)$ | $6F_S(1+(1-2c)h)$ |
| A | $ab^2$ | $6F_A(1+(g-2c)h)$ |
| R | $b^3$ | $6F_R(1+(1+2g)h)$ |

In particular the expected fraction of sites spanning two steps, $p_A+p_R+o(1)$, lies between $0.3059$ and $0.3143$ for all sufficiently large codes along the sequence. These are expectations under the posterior experiment.

## From the law to genuinely distinct triples

Let $p(v)=\Pr(Y_T=v)$ and discard outputs with $p(v)<7^{-|T|}e^{-\sqrt n}$. Their total probability is at most $e^{-\sqrt n}$. Condition on the retained event. For any fixed triple $\tau$ of codewords, conditional independence gives the atom bound
\[
 \Pr(\tau\mid\text{retained})\le
 \frac{7^{2|T|} e^{2\sqrt n}}{(1-e^{-\sqrt n})M^3}
 \prod_{i\in T} F(\tau_i)
 =e^{o(n)}\prod_{i\in T} R_{\mathrm{class}(\tau_i)}^{-1},
 \qquad R_j=\frac{7a^3}{F_j}.
\]
Indeed the joint probability before conditioning is the sum over retained $v$ of the three likelihoods divided by $M^3p(v)^2$. The bound on $p(v)$ lets the remaining sum factor.

The three words are pairwise distinct with probability tending to one. For the first draw, the number of nonzero noise coordinates on $T$ is $(2b+o(1))n$ with high probability. Its posterior mass at a retained output is at most $e^{o(n)}(b/a)^{(2b+o(1))n}$ by Bayes. This bounds the conditional probability the second draw repeats it. Apply the same reasoning to every pair. Further conditioning on distinctness changes the displayed bound by $1+o(1)$ and the expected class frequencies by $o(1)$.

Denote this final distribution on triples by $Q$. For any four positive weights $v_j$, the log-sum inequality gives
\[
 \log\sum_{\tau\in\operatorname{supp}Q}\prod_{i\in T}v_{\mathrm{class}(\tau_i)}
 \ \ge H(Q)+\mathbb E_Q\sum_{i\in T}\log v_{\mathrm{class}(\tau_i)}
 \ \ge n\sum_j p_j(h)\log(R_jv_j)-o(n).
\]
The final expression is affine in $h$ before the error term. At both endpoints the unweighted rate exceeds $\log(10.9215)$ and the rate with $v=(18,11,4,2)$ exceeds $\log(89.18)$ by fixed positive margins.

To obtain ordinary full-length triples, encode each erased raw symbol injectively by three bits from $\{0,2\}$. Retain the other coordinates. A pair separated in a replaced position still differs by two in a bit, so the new code is independent. Every new bit triple has weight at least two. The length becomes $n+2|E|=n+o(n)$, giving a second lower bound above $89.18$ for $\mathcal Z$ under equality. This construction preserves the original words outside $E$.

There are two additional count consequences on the **original** code, using the same $T$. The mean of the per-site score $\log R_j$ under $Q$ exceeds $\log(10.9215)$ by a fixed margin. Since the scores are bounded, a positive fraction of the probability lies above that threshold by a smaller fixed margin. Each such triple has span two on more than $0.1836$ of $T$, since $0.8164\log R_S+0.1836\log R_R<\log(10.9215)$ and $R_E<R_S<R_A<R_R$. The atom bound gives at least $10.9215^n$ such distinct ordered triples for all sufficiently large lengths along the sequence. Similarly, a positive fraction have span two on at least $0.3059$ of $T$. Since $0.6941\log R_E+0.3059\log R_A>\log(8.183)$, these number at least $8.183^n$.

## Why the third word must come from a common code

There is a concrete obstruction to optimizing each pair separately. For each ordered pair $x,y$ in the original code $C$, allow the third word to range over its own independent code $D_{xy}$ **of size $M$ containing both $x$ and $y$**. Even this restricted relaxation cannot give the desired upper bound. Its supremum of exponential growth rates exceeds $91.18$.

First drop the size and containment requirements. The edge cover above is exact at every length. At a site with $x=0$ and $y=d$, take the following independent sets of third letters:

| $d$ | Third letters | Sum of weights |
|---|---|---:|
| 0 | $\{5,0,2\}$ | 22 |
| 1 | $\{6,1\}$ | 15 |
| 2 | $\{0,2\}$ | 4 |
| 3 | empty | 0 |

Rotate and reflect as needed, then take their product. This attains $\prod_i N(x_i-y_i)$ and uses at most $3^n$ words.

Now take $k$ copies of the first 367-word seed, with $M=367^k$ and $n=5k$. Append 0 to every original word. For a given pair, include the two tagged words in its own third-word code, counting a repeated word only once. Take the indicated product of maximizing third letters and append 2 to each word. There is room because $3^{5k}+2\le367^k$. Fill the rest from the original product code with tag 4. The three tags are mutually nonconfusable. The result is independent, has the required cardinality and contains both original words. Every maximizing third word gets a factor $w(0,0,2)=2$ on the extra site.

The exact sum $\sum_{x,y}\prod_i N(x_i-y_i)$ on the first seed is $6\,303\,683\,768$. The relaxed totals at lengths $5k+1$ are therefore at least $2(6\,303\,683\,768)^k$. Their limiting lower growth rate is $91.18405\ldots$, above $89.43$. On the very same tagged codes the genuine totals are $18(4\,507\,876\,572)^k$, with limiting growth below 86. The obstruction persists even if each pair's private optimization is performed over the entire block at once. It leaves the shared-code inequality open.

## Verification and the remaining gap

[Replay](disjoint-boxes/ternary_receiver_triples.py) · [Exact output](disjoint-boxes/ternary-receiver-triples-replay.json) · [First seed](phase-patterns/seed367.json) · [Second seed](phase-patterns/seed367-distant.json)

Run the replay with Python 3 in isolated mode. It enumerates the 343 local triples, verifies the box expansion and every translated letter triple, checks all edge covers, attaining independent sets and spectra, bounds the logarithms with rational series and remainder bounds, and computes the complete weighted totals of both codes. The entropy argument remains in prose. The conditional reduction at $89.43$ is checked in Lean. The four integers were selected using the two seed computations. The all-length upper bound is independent of that selection. A further uniform improvement from $89.578$ to $89.43$ would settle the target. The [second certificate](SHARED-TRIPLE-GRAM.md) bounds the reach of the shared projection method even for arbitrary blocks.
