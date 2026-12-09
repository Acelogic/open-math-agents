# Receiver lists and disjoint collisions for the seven-cycle

The complete two-site calculation classifies all 1,048,576 choices of added difference classes. At the submitted dimensions fewer than one paired block per twelve scale units can use at most eleven distinguishing directions. Run `python3 verify.py --pairs` to replay the certificates. [Paired-check results](PAIRED-CHECKS.md)

The [separator-color results](SEPARATOR-COLOURS.md) give the one-in-31 trit reduction, the forced four-color bounds at the submitted rate, and a triangle-free obstruction to local Lovász tests. Run `python3 verify.py --separators` to include their finite replay.

Write $A_n=\alpha(C_7^{\boxtimes n})$, $\Theta=\lim A_n^{1/n}$, $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$ and $b_0=7^{53/86}$. A systematic map sends $x$ to $(x,F(x))$. Two words are confusable if they differ by zero or one around the cycle at every site. Each received word specifies a cube $Q_z=z+\{0,1\}^n$ of possible senders. Every clique of confusable words fits a single such cube, since this holds separately at each site of $C_7$. The receiver list size is the largest number of codewords in one cube. A repair coloring assigns different colors to each pair of distinct confusable codewords. Its smallest size is the chromatic number of their confusability graph. [Submitted seven-cycle reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544) · [Elias on list decoding](https://doi.org/10.1109/18.21233)

## A necessary condition at the submitted dimensions

Let $t=98s$, $d=53t=5194s$, $m=33t=3234s$, $s\ge1$. Erase **any specified $s$ check positions**. The remaining systematic words have length $n'=8427s$ and still number $7^d$. For every map there is a matching of pairs confusable after these erasures that differ in **more than** $h=\lfloor d/100000\rfloor$ raw positions. Its unmatched fraction is at most $(10001/10000)^{-n'/7}$. This conclusion holds for every maximal matching using these pairs.

Indeed $r=10001/10000$ satisfies $(r\theta)^{159}<7^{98}$, by the rational bound $\theta<331767/100000$. Raising to $53s$ gives $7^d>(r\theta)^{n'}$. The unmatched words contain no eligible pair. Hence each has at most $V-1$ confusable neighbors among the unmatched words, where $V=\sum_{i=0}^h\binom di2^i$. The systematic raw part determines the entire word and leaves at most two choices per changed raw site. Greedy coloring gives at most $V$ independent classes, each of size at most $\theta^{n'}$. This proves the unmatched-fraction bound as soon as $V\le r^{6n'/7}$.

For that estimate use $z=1/200000$. Then $V\le(1+2z)^dz^{-h}$. The exact inequalities $(1+2z)^9<r$, $200000<2^{18}$ and $2<r^{7000}$ give $V\le r^{(1/9+126/100)d}\le r^{6n'/7}$. The last numerical comparison is $7\cdot617\cdot5194<6\cdot450\cdot8427$. The first four terms of the binomial expansion of $r^{7000}$ already exceed two. [Lovász's finite independence bound](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00238/07403/Lovasz_eth_orth1.pdf)

Consequently, in a hypothetical zero-error map **each** such pair must be separated by at least one check inside the chosen erased set. For any partition into 3,234 groups of $s$ checks, the 3,234 matchings have disjoint **edges**. The same pair cannot be separated solely inside two disjoint groups. A union bound gives a fraction at least $1-3234r^{-n'/7}$ of inputs paired in every matching. Each such input has 3,234 distinct near-input partners with the prescribed separation supports. This remains a necessary condition on a putative zero-error map.

## Allowing every input to choose its own checks

For every $t\ge1$ and **every** encoder at $d=53t,m=33t$, all but a fraction $2(99/100)^t$ of inputs $x$ have the following property. Choose **any** set $T_x$ of at most $17m/25$ check positions, allowing the choice to depend on $x$ and the entire encoder. At least $2^{t/100}$ other raw inputs $y$ are near $x$, differ in more than $\lfloor d/100000\rfloor$ raw positions and have near outputs on **every** check in $T_x$. At $t=1000$, over 99.99% of inputs retain at least 1,024 candidates after even their individually best 68% of checks.

Put $B=2^{t/100}$. For every exceptional $x$ fix a witnessing set $T_x$. Keep each check independently with probability $z$, obtaining the set $J$. Whenever $T_x\subseteq J$, its retained projection has fewer than $B$ long confusable neighbors, and at most $V-1$ short ones, where $V=\sum_{i\le\lfloor d/100000\rfloor}\binom di2^i$. Among all such roots the maximum degree is less than $V+B$. Greedy coloring and the independence bound give at most $(V+B)\theta^{d+|J|}$ roots of this kind for any fixed $J$. Each chosen $T_x$ survives with probability $z^{|T_x|}$. Therefore the exceptional fraction is at most
$$
     (V+B)(\theta/7)^d(1-z+z\theta)^m z^{-17m/25}.
$$

Take $z=15/16,T=331767/100000,W=100015/100000$. Then $V\le W^d$ because $V\le(100001/100000)^d 200000^{\lfloor d/100000\rfloor}$, $200000<2^{18}<(100013/100000)^{99000}$, and $(100001/100000)(100013/100000)<W$. The first four binomial terms already give $(100013/100000)^{5500}>2$. Also $W^{5300}>2$, so $B\le W^d$. The exact integer comparison
$$
 \big[(WT/7)^{53}(1-z+zT)^{33}\big]^{25}
       < (99/100)^{25}z^{561}
$$
gives the claimed $2(99/100)^t$ bound.

More generally, for any budget $p m$ with $0<p<1-1/\theta$, the best choice in this moment bound is $z=p/[(1-p)(\theta-1)]$. For $q=1-1/\theta$ it yields the exceptional-fraction estimate $(V+B)\theta^{d+m}7^{-d}\exp[-m D(p\Vert q)]$, with $D$ binary relative entropy in natural units. A zero-error map would have to separate all surviving pairs on the unselected checks. The bound quantifies how many pairs each such completion must cover.

## A collision theorem when a few checks connect small blocks

Suppose a full map at $d=53t,m=33t$ has zero error. Fix $k$ raw positions to any specified values and set aside $g$ check positions. Suppose the remaining raw and check sites can be partitioned into blocks in which each retained check depends only on raw symbols in its own block on this slice. The $g$ set-aside checks may be arbitrary nonlinear functions of all the inputs. Let $N$ be the total number of remaining sites in blocks of size **at least 86**. Then
$$
                     589(5t-25k-7g)\ \le\ 35N .
$$
In particular, if all remaining blocks have at most 85 sites, $5t\le25k+7g$. Thus **a map admitting even one slice with all blocks this small and $25k+7g<5t$ has the H3 collision**. With $k=0$, at least $\lceil5t/7\rceil$ unrestricted cross-block checks are necessary. At $k=g=0$ the estimate recovers the earlier lower bound of $589/602$ on the fraction of sites in large components. [Component estimates and formal source](disjoint-boxes/ReceiverLists.lean)

For block $i$ write $a_i$ for its number of raw sites, $n_i$ for its total size, $u=\log_\theta7$ and $v=\log_\theta2$. One can fix its input and discard it, or keep all $7^{a_i}$ inputs and all $n_i$ local sites. When $a_i u>n_i$, the finite Lovász bound also guarantees a pair of distinct local systematic words that are near in every local site. One can vary between these two inputs and discard **all** local positions of that block. Define $w_i$ to be the largest of $0,\ a_i u-n_i$, and $v$ when the pair is available by this test.

These choices can be made independently across blocks. Restrict to the Cartesian product of the chosen message sets, retain the full blocks and the $g$ global checks, and discard all other sites. Deleted sites are pairwise near on the restricted code, so the remaining code is still independent and has the full number of chosen messages. Applying the finite Lovász bound and taking base-$\theta$ logarithms gives $\sum_i w_i\le g$.

Let $s_i=13a_i-8n_i$. If $n_i\le85$, then $5s_i\le47w_i$. For $s_i\le0$ this follows from $w_i\ge0$. For $1\le s_i\le5$, the finite rational comparison $73a_i\ge45n_i$, together with $\theta^{73}<7^{45}$, supplies the pair. Its charge suffices because $\theta^{25}<2^{47}$. For $s_i\ge6$, the same 85-site cutoff gives $37a_i\ge23n_i$. Since $\theta^{1754}<7^{1081}$, this implies $7n_i+65a_i\le47a_i u$, equivalently $5s_i\le47(a_i u-n_i)$. Both finite rational comparisons were checked for every pair $0\le a_i\le n_i\le85$.

At a larger block, $\theta^{589}<7^{363}$ and $a_i u-n_i\le w_i$ give $5s_i\le(35/589)n_i+47w_i$. Sum over blocks using $\sum_i s_i=13(53t-k)-8(86t-k-g)=t-5k+8g$. This proves the stated bound. The exact replay exercises all nine mixed block choices on a zero-error encoder with 343 inputs and two global check functions.

The global output image on the slice may admit a cover by $Q$ sets of pairwise near words. Assign each restricted message to a covering set. Its global outputs cannot distinguish two messages assigned to the same set, so their full local blocks alone must do so. Each set therefore carries at most $\theta^{\sum_{\rm full} n_i}$ messages. This gives $\sum w_i\le\min(g,\log_\theta Q)$ by the same mixed-block argument. In particular, if each global check has image covered by two cycle edges, then $Q\le2^g$. Since $\theta^{40}>3^{40}>2^{47}$, one has $47\log_\theta Q\le40g$. When $5k<t$, such global checks cannot repair a decomposition into blocks of at most 85 sites, however many checks cross between blocks.

A separate comparison tests how much can be concluded from the input-dependent survivors alone. The known five-site linear code has three raw letters $a,b,c$ and two checks $-a-b-3c,\ -2a-4b-c$ over $\mathbb F_7$. Among the 26 nonzero near raw shifts, ten are separated only by check one, eight only by check two and eight by both. Each check has at least two private shifts that change all three raw letters. In a product of $r$ such blocks, keeping at most $17/25$ of the checks leaves at least $8r/25$ blocks with an omitted check. Choosing one of those two shifts in each incomplete block yields at least $2^{8r/25}$ distinct surviving neighbors at every input, all different in at least $24r/25$ raw positions. The entire product is zero-error at rate $7^{3/5}$. Independently, every word of both 367-word codes needs all five sites to distinguish it from every other word of that seed. [Exact five-site kernel replay](disjoint-boxes/receiver_lists.py)

## Finite receiver lists above the Lovász bound

Fix $L\ge1$ and $v=2^{L+1}-1$. At one site, given a first letter, $v$ ordered $L$-tuples can share a received letter with it. The two possible edges through the first letter each contribute $2^L$ tuples, overlapping in the constant tuple. With $d$ raw sites, at most $v^d/L!$ unordered sets of $L+1$ distinct, jointly confusable raw inputs contain any fixed input. At $m'$ check sites there are $K v^{m'}$ ordered assignments of jointly confusable check outputs, with $K=7^{m'}$.

Let $N(S)$ be the number of good assignments on a subset of the raw words. Start with $K N(S-\{x\})$ extensions. Each new forbidden tuple $E\ni x$ accounts for at most $Kv^{m'} N(S-E)$ bad extensions. Induction gives $N(S)\ge uN(S-\{x\})$ if
$$
       K\,v^{d+m'}\ \le\ L!\,(K-u)u^L .
$$
Indeed the induction hypothesis on the $L$ other vertices gives $u^L N(S-E)\le N(S-\{x\})$. Since $N(\varnothing)=1$, this proves existence. The same counting principle applies to forbidden monochromatic tuples of raw colors below. [Wanless and Wood's hypergraph coloring method](https://arxiv.org/abs/2008.00775)

Take $L=13$, $v=16383$, $u=3K/4$. Reserve one output site for the previously verified sixteen-word face. On its complement apply the count with $m'=m-1$ and append marker zero. On the face use marker 2 at its origin and marker 4 on the other fifteen words, with their previously specified separated outputs. The three markers are pairwise far. The receiver lists are at most 13 and **all checks lack a cubic separator on the same face**. This holds for each positive multiple of $(d,m)=(53,33)$ and of $(98,61)$. Indeed $v^{86}<7^{429}$, $v^{159}<7^{793}$, and $4^{14}7^{13}<3^{13}13!v$. The corresponding numerical test with $L=12$ grows in the wrong direction at $(53,33)$. The minimum achievable list size remains open. [Verified face construction](https://github.com/lefttosolve2/open-math-agents/pull/241544#issuecomment-7566930582)

At $d=98a,m=61a,n=159a$, any repair coloring has $J\ge7^d/A_n>r^n$ colors. Every color class is an ordinary independent code. The bounded-list examples give an explicit transfer to the **submitted** dimensions. For $t=98s$, take $a=53s$ and append $s$ copies of any existing check. This gives all $3234s$ checks and changes neither the conflicts nor the maximum receiver list. All checks still have their common cubic obstruction. These maps require more than $r^{8427s}$ repair colors even at the submitted rate.

Overlapping cubes also force long errors in these examples. A root $x$ shares a fraction $2^{-j}$ of its receivers with a confusable word $y$ of Hamming distance $j$. Therefore $\sum_{y\sim x,\,y\ne x}2^{-j}\le L-1$. Put $\beta=1/(2\cos(\pi/7))$. The matrix with diagonal 1 and value $\beta$ on the cycle edges is positive semidefinite by its seven Fourier eigenvalues. Its row sum is $7/\theta$. Its tensor power has entries $\beta^j$ on confusable pairs and zero elsewhere. The constant eigenvector then bounds its energy on any set $U$ below by $|U|^2/\theta^n$.

Take a maximal matching among confusable pairs at distance $>h$. The unmatched set has only short conflicts, so every row of its energy is at most $1+(L-1)(2\beta)^h$. Consequently $|U|\le\theta^n[1+(L-1)(2\beta)^h]$. At $L=13,h=\lfloor n/2000\rfloor$ and $n=8427s$, the unmatched fraction is less than $13(100000/100004)^n$. Here $2\beta<10/9$ follows from $\cos(\pi/7)=\theta/(7-\theta)>9/10$, and $10\cdot100004^{2000}<9\cdot100010^{2000}$. Appending the checks preserves the matching and its distance exceeds $8428s/2001$ in the padded words. [Dalai and Polyanskiy on odd typewriter channels and distance bounds](https://arxiv.org/abs/1702.07703)

## The minimum repair cost with lists capped at 45

At $d=53t,m=33t$, take the minimum $R_t$ of the repair chromatic numbers over full maps with receiver lists of at most 45, the prescribed face on all checks and one independent output palette off that face. Then
$$
                    \lim_{t\to\infty} R_t^{1/(86t)}
                         = \max(1,b_0/\Theta).
$$
Write $q=\chi(C_7^{\boxtimes d})$, $P=A_{m-1}$ and $D=\lceil 2q/P\rceil$. For **every** $t\ge1$,
$$
                 \max(1,7^d/A_{d+m}) \le R_t \le D .
$$
The lower bound counts independent repair classes. For the upper bound take a proper raw $q$-coloring. Each class has at most $A_d\le\theta^d$ members. Assign each raw color to one of $P$ independent check words, with at most $D$ colors assigned to any word. Forbid a common assignment to any $L+1$ raw colors that occur together in a raw receiver cube, here $L=45$. These colors are distinct because the original coloring is proper. At a fixed raw color there are at most $A_d v^d/L!$ distinct such tuples, by summing over a representative input in that class. A tuple of color identifiers can occur in several cubes and is counted only once in the forbidden family.

In a partial assignment at most $q/D\le P/2$ bins are full. Thus at least $P/2$ choices preserve the load constraint at extension, and deleting a tuple preserves the constraint. A forbidden tuple has just $P$ monochromatic assignments. The preceding induction with $u=P/3$ now needs $6\cdot3^{45} A_d(2^{46}-1)^d\le45!P^{45}$. Use $P\ge367^{\lfloor(m-1)/5\rfloor}3^{(m-1)\bmod5}$ from either verified five-site code. For $t=1,\ldots,5$ the floors of the right-to-left ratios using the rational bound $(331767/100000)^d$ on $A_d$ are $51840138,134361608583,3049254,7903195101,179358$. Increasing $t$ by five only improves the ratio, since $[331767(2^{46}-1)]^{265}<100000^{265}367^{33\cdot45}$.

Use the assigned primary codeword off the face and the marker construction on the face. A receiver sees only one primary word and at most 45 of its raw inputs. Within each primary bin, give its at most $D$ raw classes distinct repair labels. Labels can be reused across bins and on the isolated face. This proves the finite bound. Finally, uniform translates of a maximum raw independent set give $q\le\lceil(1+d\log7)7^d/A_d\rceil$ by the union bound for missed words. Take $86t$-th roots in the finite bounds and use $A_n^{1/n}\to\Theta$.

If $\Theta>b_0$, eventually $q\le P$, so an injective assignment of the raw colors gives $R_t=1$. A proof that $R_t\ge2$ at arbitrarily large scales would therefore give the strict gap. The large-repair examples and the minimum over the family have different quantifiers.

## Checks on the two five-site codes

Take $k=L+1$ independent draws from a mixture of the uniform law and the uniform law on an independent $M$-word seed of length $n$. Conditional on $h\ge1$ draws from the seed, those $h$ draws must be the same word for a shared receiver. The conditional probability is
$$
 c_h=M^{1-h}\big[(2^{k-h+1}-1)/7^{k-h}\big]^n,\qquad
 c_0=[(2^k-1)/7^{k-1}]^n=c_1.
$$
For $h\ge1$ the ratios $c_{h+1}/c_h$ decrease with $h$, so the minimum of these coefficients is $\min(c_0,c_k)$. A mixture averages the coefficients and cannot improve the better endpoint. The replay also obtains the probability independently by inclusion–exclusion on the occupied subboxes of each actual seed.

Run `python3 verify.py` from this research directory to compare the exact output with the saved JSON. The replay checks both 367-word files, all 32 subbox shapes per seed, all 2,401 receiver words of a 49-input encoder, all 4,096 retention labels of another encoder, and all nine restrictions of the 343-word code. The Lean source verifies finite receiver counts, the extension induction, the input-dependent projection inequality, the mixed projection with globally shared checks, the component and repair estimates, and their numerical comparisons. The construction using the prescribed face and the asymptotic repair limit are proved in the text. The aim still requires a collision in unrestricted maps. [Exact replay](disjoint-boxes/receiver-lists-replay.json) · [Replay source](disjoint-boxes/receiver_lists.py) · [Lean source](disjoint-boxes/ReceiverLists.lean) · [Reproducible verification receipt](verification.json)

## Reproducing the Lean check

From the root of this Left to Solve checkout, run the following command with the path to a prepared [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The pinned Lean is 4.33.1 and the Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
python3 research/c7-receiver-lists/verify.py --mathlib-project /path/to/formal-conjectures
```

The verification compiles the upstream statement and its two parent reductions in a fresh temporary directory. It checks the merged erasure proof on its own. It then compiles the included extended erasure development and the research source as separate Lean modules. The extended version supplies lemmas that the shorter merged proof omits. Each compilation uses one worker and a 12 GiB Lean ceiling. It reports the dependency hashes and the axioms of the listed declarations. The public contribution is a partial result for the open seven-cycle step. [Submission and discussion](https://github.com/lefttosolve2/open-math-agents/pull/241544#issuecomment-7567716721)
