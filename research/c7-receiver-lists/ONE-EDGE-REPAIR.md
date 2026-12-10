# Restoring one edge of the seven-cycle

Remove the edge between 6 and 0 from the seven-cycle. The resulting path admits balanced codes of exact growth base $A=4^{4/7}3^{3/7}=3.53602086\ldots$. Restore that edge and give each word a color. A receiver that knows the color must be able to distinguish the word on the original cycle. Write $r_*$ for the least asymptotic number of color bits per raw position needed by a sequence of path codes attaining base $A$. Then
$$
r_* = \log_2(A/\Theta(C_7)).
$$
Consequently the strict seven-cycle gap is equivalent to $r_*>0.091957608084\ldots$, where the exact number on the right is $\log_2(A/\vartheta(C_7))$. The verified five-site code gives $r_*\le 0.118199535455\ldots$. The strict lower inequality remains open. [Upstream target](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1) · [Lovász bound](https://doi.org/10.1109/TIT.1979.1055985) · [Five-site code](https://arxiv.org/abs/1808.07438)

The same optimum is attainable while imposing two extra conditions on the *same* path code. Its largest ordinary clique grows at only $1.01029167\ldots$ per site. Its ordinary Lovász Gram operator has norm of growth base exactly $1.06581541\ldots$. Both quantities reach their respective universal lower bounds. Thus an argument that forces a larger clique or a larger ordinary Gram norm in every near-optimal path code cannot prove the strict gap. What would suffice is a uniform exponential loss when one tries to color these graphs at the Gram-norm rate.

## Three quantities on one graph

All words at length $n=7d$ use each letter $d$ times. Write $P$ for the path with consecutive edges from $01$ through $56$. A path code $F$ separates every two words in some coordinate of $P$. Define the graph $Q(F)$ on those words by joining distinct words that are confusable on the restored cycle, meaning that every pair of corresponding letters is equal or consecutive modulo seven. A color for repair is exactly a proper vertex coloring of $Q(F)$. Its clique number $\omega(F)$ equals the maximum number of words compatible with a single string of ordinary cycle edges. Indeed, the letters in each coordinate of a clique are contained in one ordinary edge.

The path edge observation with probabilities $(1/4,1/12,1/6,1/6,1/12,1/4)$ gives every even raw letter incident mass $1/4$ and every odd letter incident mass $1/3$. Thus every balanced word occupies probability $A^{-n}$ and the boxes of a path code are disjoint. Conversely, fix the positions of the even and odd letters. Independently arrange the four even letters and the three odd letters with their prescribed counts in their respective positions. This path code has size $A^n e^{-O(\log n)}$. The same bounds hold after deleting any one of the seven edges by rotation.

For the spectral quantity take unit vectors $u_i$ with Gram matrix $I+\beta\,\mathrm{Adj}(C_7)$, where $\beta=1/(2\cos(\pi/7))$. Its seven Fourier eigenvalues are $1+2\beta\cos(2\pi j/7)$. They are nonnegative, and the largest is $1+2\beta=7/\theta$ for $\theta=\vartheta(C_7)$. Set $u_x=\bigotimes_i u_{x_i}$ and $S_F=\sum_{x\in F}u_xu_x^{\mathsf T}$. For every $F$,
$$
   \omega(F)\ \ge |F|(2/7)^n,\qquad
   \|S_F\|\ \ge |F|/\theta^n,\qquad
   \chi(Q(F))\ \ge |F|/\alpha(C_7^{\boxtimes n}).
$$
The first estimate counts all $2^n$ ordinary outputs of every word. The second tests $S_F$ on the tensor power of the normalized sum of the seven one-site vectors. Its squared inner product with each $u_i$ is $1/\theta$. The third estimate counts words in the color classes. Moreover $\|S_F\|\le\chi(Q(F))$ because the vectors in a color class are orthonormal.

Let $c=\Theta(C_7)$. There is a sequence of path codes for which all four limits below hold:
$$
 |F|^{1/n}\longrightarrow A,\quad
 \omega(F)^{1/n}\longrightarrow 2A/7,\quad
 \|S_F\|^{1/n}\longrightarrow A/\theta,\quad
 \chi(Q(F))^{1/n}\longrightarrow A/c.
$$
The codes may be required to separate every one of the seven paths obtained by cutting the cycle. In that case each ordinary-confusable distinct pair uses every one of the seven ordinary edges among its changes. The proof follows.

## Building a code with small clique and operator bounds

Take a balanced raw block of length $m$, with type class $V_m$. Give the block an additional tag from $t=\lceil(A/c)^m\rceil$ colors. The augmented alphabet has size $N=|V_m|t$. In each of seven path receivers the tag is ignored. In an eighth receiver it is read without error together with the ordinary cycle output. Each receiver has a transitive permutation group on this alphabet. Permuting the raw coordinates and the tags suffices.

For a path receiver there is an independent set with size of base $A$ per raw position. For the tagged ordinary receiver there is one of size $t\,\alpha_{\rm bal}(C_7^{\boxtimes m})$. The balanced ordinary capacity is $c$: take independent products, pass to a largest type, then concatenate seven independently chosen cyclic shifts of that type. The polynomial type loss vanishes in the growth rate. Products allow common divisible lengths tending to infinity. Let $M$ be the minimum of the eight available independent-set sizes, chosen so that $M^{1/m}\to A$.

For each receiver, $K=\lceil (N/M)(1+\ln N)\rceil$ random translates of its independent set cover all symbols with positive probability. Assign each symbol the index of its first covering set to get a proper coloring for that receiver. Use indices in $\mathbb Z/K\mathbb Z$. This is the finite transitive-alphabet argument for compound zero-error channels. [Gargano, Körner and Vaccaro](https://doi.org/10.1016/0097-3165(94)90108-2)

Choose one additional map into the same $K$ bins, assigning symbols independently and uniformly. We impose two bounds on this map. For any specified ordinary output block and one bin, the expected number of compatible symbols is at most $t2^m/K$. For the positive operator in any bin the expectation satisfies
$$
 \left\|\mathbb E\sum_{(x,a)\text{ in bin}}u_xu_x^{\mathsf T}\right\|
 \le {t\over K}(7/\theta)^m .
$$
Indeed, dropping the balanced-type restriction only increases the positive sum, and the unrestricted operator is the tensor power of $\sum_i u_i u_i^{\mathsf T}$. Each summand selected for a bin has norm at most one. Scalar and matrix Chernoff give one map satisfying both bounds simultaneously with respective thresholds
$$
 L=2\max\{m^2,t2^m/K\},\qquad
 D=2\max\{m^2,t(7/\theta)^m/K\}.
$$
For a mean norm bounded by $b$ the probability to exceed $2b$ is at most the dimension times $\exp[-(2\ln2-1)b]$. Apply this with $b$ at least $m^2$. The matrix dimension, number of bins, and number of ordinary output blocks all have logarithm $O(m)$. Their union bound tends to zero. Since $|V_m|^{1/m}\to7$, the upper growth bases of $L$ and $D$ are $2A/7$ and $A/\theta$ respectively. [Tropp, matrix Chernoff inequality, Theorem 5.1.1](https://tropp.caltech.edu/books/Tro14-Introduction-Matrix-FnTML-rev.pdf)

For completeness, put the symbols on a grid of side $b$ in $s=9$ dimensions, one for each map. At site $i$ put the value of map $j$ in the bin indexed by $i+\mathbf1-e_j$, and record the sum in every bin modulo $K$. There are $b^s$ sites and at most $(b+1)^s$ sums. A largest common record class has size at least $N^{b^s}/K^{(b+1)^s}$. For map $j$, order the sites by increasing $j$th coordinate, breaking ties arbitrarily. In a fixed record the earlier symbols determine the color at the next site, since every other contribution to that sum comes from an earlier level.

In each proper-color receiver, two confusable arrays of the record coincide by induction along this order. The path tests therefore make the projection onto raw arrays injective. The vector of original tags is a valid ordinary repair color, of which at most $t^{b^s}$ are used. For the additional map and a fixed string of ordinary output edges, there are at most $L$ continuations at each site after a given prefix, so the ordinary list size is at most $L^{b^s}$.

The same prefix order controls the *whole* operator. Write $P_x=u_xu_x^{\mathsf T}$ for an original block. Given a prefix, its possible next tagged symbols lie in one additional-map bin, hence the sum of their $P_x$ is bounded above by $D I$ in positive-semidefinite order. For a suffix of length $h$, induction bounds the sum of its tensor projectors over all allowed continuations by $D^h I$. At the next preceding site replace each child suffix by this bound, tensor with the positive $P_x$ for that child, then sum over the next symbols. This yields $D^{h+1}I$. It permits dependence of the bin on the entire earlier prefix. A permutation of tensor factors preserves the norm.

Take $b$ sufficiently large for each $m$ so that the extra boundary sums cost $o(1)$ in rate per raw position. Then let $m$ grow. The lower bounds in the previous section give the matching limits. The same binning proof also controls position-dependent product tests from any fixed finite library. For each test $j$, let its positive one-site operators satisfy $0\preceq P_x^{(j)}\preceq I$ and put $s_j=\|\sum_x P_x^{(j)}\|$. For every block test string $(j_1,\ldots,j_m)$ the bin mean norm is at most $(t/K)\prod_i s_{j_i}$. There are only exponentially many such strings in $m$, so the same union bound applies to all of them. The grid induction works when different grid sites use different block tests. In particular, a common ceiling $s_j\le s_0$ gives full-code upper growth base at most $\max(1,A s_0/7)$ for every such product test.

## What a window can detect

Fix a template that records an exact internal path edge $12,23,34,45$ at some sites and the union $W=\{0,1,5,6\}$ of the two extreme path edges at the remaining $k$ sites. A root compatible with a template determines a sign at each of these $k$ sites, according to whether its raw letter is in $01$ or $56$. Two words with the same sign string fit a common path-edge string, so at most one occurs in any path code. Mark the signs at which the raw letter is 1 or 5. A pair is ordinary-confusable exactly when its sign strings agree at every position marked by either word. Thus in an ordinary color class these markings give a non-clashing teaching map. Every balanced word has exactly $d=k-2n/7$ marked signs, since letters 0 and 6 can occur only in $W$. The use of non-clashing maps for four-letter windows also occurs in the earlier erased-output work. [Kirkpatrick, Simon and Zilles](https://proceedings.mlr.press/v98/kirkpatrick19a.html)

For $0<d/k=p\le1/2$, any such non-clashing class has size at most $2^{k h_2(p)}$, with binary entropy in bits. At a window site give each end edge $01$ and $56$ mass $p$ and the middle edge $60$ mass $1-2p$. A marked letter hits mass $p$ and an unmarked one hits $1-p$. The ordinary boxes of a non-clashing class are disjoint. Their common mass is $p^d(1-p)^{k-d}$. This exponent is sharp: take all binary strings with $d$ ones and mark their ones. More generally, a translate of this Hamming sphere is one class, marking disagreement with its center. Random centers cover the full cube with $2^{k(1-h_2(p))+O(\log k)}$ spheres. For balanced signs and even $k,d$, use balanced centers instead, with coverage probability $\binom{k/2}{d/2}^2/\binom{k}{k/2}$ per balanced string. These are constructions of the local teaching labels when the window is specified.

Under the path reference distribution the extreme pair has mass $1/2$, with its two signs equiprobable. A full-rate path code occupies $e^{-o(n)}$ of the edge-output measure. Chernoff concentration and averaging thus give typical templates with $k=n/2+o(n)$ and occupied sign density $e^{-o(n)}$. The resulting size comparison forces only $[1-h_2(3/7)]/2=0.00738593\ldots$ repair bits per raw site.

A sharper conclusion holds for the entire strategy of bounding the ordinary code by counting each template's maximal conditional type class. Give a uniform raw site $X$ any rational channel to one of the five templates containing it. A fixed balanced word belongs to $2^{nH(T|X)+O(\log n)}$ template strings of this joint type. If the largest ordinary-independent conditional type class in a single such template has upper growth exponent $R_{\rm cond}$ in bits, double counting gives $\log_2 c\le I(X;T)+R_{\rm cond}$. Each template induces a bipartite graph. Independently choosing a uniform bipartition side per site gives an independent subset of the conditional raw class of expected density $2^{-n}$. Hence every upper bound of this form is at least $\log_2 7-1$.

Equality in this *method* is realized by drawing a uniform incident ordinary edge conditional on $X$, then merging $01,60,56$ into $W$. Each internal template is a clique. In $W$ the two inner raw probabilities are $1/3$ each and the other two are $1/6$ each. The local non-clashing bound gives $h_2(1/3)$ bits there, exactly $H(X|T=W)-1$. Since no distinctions can occur on the internal sites of this fixed template, the conditional bound adds over its positions. The best resulting ordinary upper bound is therefore $7/2$, yielding only $\log_2(A/(7/2))=0.01477186\ldots$ repair bits per site. The construction above realizes this sharp clique load in one genuine full-rate path code.

## Tests that involve more than one window

At a fixed parity string, restoring the deleted edge only merges 0 with 6. All the words with the same merged pattern form an ordinary clique. There are
$$
 { (4d)!\over (2d)!(d!)^2}\,{(3d)!\over(d!)^3}
$$
merged patterns per balanced parity string when $n=7d$. Thus for a full-rate path code with maximum clique-load base $z$, a uniformly sampled word has probability at most $(z/2^{2/7})^n e^{o(n)}$ of having any prescribed parity pattern. At the Lovász color threshold this forces a parity-pattern count of base at least $1.14373805\ldots$. For the clique-optimal sequence it forces $1.20659576\ldots$, separately for each deleted edge. A fixed-parity path code attains full path rate but needs $\binom{2d}{d}$ repair colors, or $2/7$ bits per site asymptotically.

There is a finite example where every single template is easy to color and their joint requirements are stronger. The seven cyclic rotations of $(0,1,2,3,4,5,6)$ are balanced. Their ordinary conflict graph is $C_7$, and each confusable pair uses every ordinary edge, so all seven cut-path tests pass. Any compatible template must include at least one internal edge, since a rotation uses letters outside $W$. That coordinate limits the window to two rotations. An adjacent pair fits a common template. Globally three colors are necessary. For $j$ independent blocks the largest local repair cost is exactly $2^j$, as an adjacent pair in each block gives that large a clique in one template. The global chromatic number is at least $7^j/\theta^j$. This small construction already exhibits an exponential difference. The grid result establishes the stronger gap between maximum clique size and spectral load in codes at the full path rate.

There is also a formulation using a single color class. On the simultaneous sequence from the grid, the largest ordinary-independent subset of $F$ has growth base exactly $c$. Indeed, some repair color class has size at least $|F|/\chi(Q(F))$, whose base tends to $c$, and every such subset has size at most $\alpha(C_7^{\boxtimes n})$. Thus a uniform bound of the form $(\theta-\varepsilon)^n$ for the largest ordinary-independent subset of every path-full sequence with these sharp clique and spectral loads would prove the strict gap. This pinpoints what can still be gained by using the interactions between windows. [Left to Solve statement](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1)

Allowing a test to choose its handle, its partition and its local vectors after seeing the code still gives the exact Lovász exponent for every prescribed sublinear consecutive block width along a full-rate sequence. A seven-rotation example separates split tests from one joint test. [Adaptive block tests](ADAPTIVE-BLOCK-HANDLES.md)

## Verification

The arithmetic replay uses rational intervals for the rates, checks the path edge distribution and conditional window marginals, and verifies all 78,125 windows of the seven-word rotation example. A complete four-site checksum example tests every record against every ordinary output string and checks a rational Gram bound. Lean verifies list branching in a fixed record, the color and clique incidence bounds, positive tensor monotonicity, the deleted-edge witness and the exact binary non-clash law. The asymptotic coloring, concentration and packing arguments are written above. [Exact replay](disjoint-boxes/one_edge_repair.py) · [Certified output](disjoint-boxes/one-edge-repair-replay.json) · [Lean source](disjoint-boxes/OneEdgeRepair.lean) · [Guarded compiler receipt](one-edge-repair-verification.json)
