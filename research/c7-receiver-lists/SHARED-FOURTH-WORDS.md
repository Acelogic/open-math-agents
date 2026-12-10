# Counting triples that share a fourth word in a seven-cycle code

Let $c=\Theta(C_7)$ and let $B=7(2^{22}/3^{90})^{1/112}=3.3176298032\ldots$. The inequality $c<B$ would give the requested strict gap below the Lovász bound. At the calibrated four-word histogram, counting pairs of triples that share a fourth word loses too much information. A genuine code can have more than $617.907^n$ such ordered pairs on the exponential scale, each sharing at least $2.22^n$ distinct codewords. The necessary growth base under $c\ge B$ for the unweighted pairs is only $604.078050\ldots$.

Counting every shared word gives a different test. Its necessary growth base is $1603.598571\ldots$, and its upper bound is $1606.759574$. At a second, symmetric histogram, the upper bound and the necessary base coincide **exactly**, at $998.223778\ldots$. Any uniform exponential saving in that count proves $c<B$. The missing estimate concerns how many different codewords in a single code simultaneously have near-maximal degree. [Upstream problem](https://lefttosolve.com/p/itp-shannon-capacity-c7) · [Four-word reduction, phase charts and exact histogram](WHOLE-WORD-RECTANGLES.md)

## Two triples and a common fourth word

We use the same common codes as the four-word reduction. A word is balanced on the seven letters separately in each of sixteen equal phases. The common code separates all labeled ordinary seven-cycles and the auxiliary fine-output charts. One chart phase is weak and fifteen are strong. Their native raw groups are $(0246,1,3,5)$ and $(0,2,4,135,6)$, respectively, where grouped digits denote sets. In the strong chart, groups 0 and 1 specify opposite bits in the marked cell, group 2 admits either bit, and groups 3 and 4 give separate coarse cells. Within a chart the compatible fine-output boxes of distinct codewords are disjoint. The maximum common-code growth base is $s=\min(c,B)$, and each admissible common code has $|C|\le B^n$. Here and below a growth base is the limsup of maximum counts to the power $1/n$ over admissible lengths. Rational histograms are imposed separately in every phase at multiples of their denominators. [Derivation of the common-code rate](WHOLE-WORD-RECTANGLES.md)

Let $P(h,g)$ be the calibrated grouped four-word law, $h$ the first three groups, and $g$ the fourth. The raw law expands each group independently and uniformly. Entropies and relative entropies use natural logarithms and are averaged over phases. Set
$$
 R_3=(B/7)^3\exp\bar H(P_{\rm raw}^{(3)}),\qquad
 R=(B/7)^4\exp\bar H(P_{\rm raw}),\qquad A=R/R_3.
$$
Here $R_3=27.4763593\ldots$, $R=72.93933378\ldots$, and $A=2.6546214\ldots$. For an ordered triple $H$ in $C$, write $\Gamma(H)$ for the set of fourth words giving this exact raw histogram. The native sequential decoder gives each eligible triple mass $R_3^{-n}$, and each completion conditional mass $A^{-n}$. Thus at most $R_3^n$ triples are eligible, $|\Gamma(H)|\le A^n$, and $U=\sum_H|\Gamma(H)|\le R^n$. If $c\ge B$, the four-copy construction gives $U=R^n e^{-o(n)}$ on a sequence of codes.

A *fork* is $(H,K,v)$ with $v\in\Gamma(H)\cap\Gamma(K)$ and all seven words distinct. Let $F$ count forks and $S$ count the ordered pairs $(H,K)$ occurring in at least one fork. Writing $d(v)=|\{H:v\in\Gamma(H)\}|$, Cauchy's inequality gives $\sum_v d(v)^2\ge U^2/|C|$. At most $9U|C|^2$ of these triples of objects repeat a word across $H$ and $K$. Indeed, choose $(H,v)$, choose the two coincident roles in nine ways and fill the other two roles from $C$. Each original four-word histogram requires distinct words. Since $RB^2<R^2/B$, discarding repeats costs a strictly smaller exponential base. Under $c\ge B$ this gives, on the same sequence,
$$
 F\ge (R^2/B)^n e^{-o(n)},\qquad S\ge (RR_3/B)^n e^{-o(n)} .
$$
The second inequality uses $|\Gamma(H)\cap\Gamma(K)|\le A^n$. In the reverse decoder order $(3,0,2,1)$, a fixed first word has box mass $B^{-n}$. With the empirical conditional coarse and specified-bit probabilities, the total log loss per site on a rectangle is $\ell$. Its conditional success mass for the following three words is $(e^\ell/B)^{-n}$. In a weak phase the loss is the grouped entropy. In a strong phase it is the sum of the conditional coarse entropies and the conditional bit entropies weighted by their specified-bit frequencies. Thus $d(v)\le D^n$ for $D=e^\ell/B$, and $F\le U D^n\le(RD)^n$. Exact intervals for $R^2/B$, $RR_3/B$ and $RD$ appear in the replay.

## An actual code above the unweighted threshold

For each phase put $\mu_g=|g|/7$, $p_h=\sum_g P(h,g)$ and form the rational laws
$$
 T(h,k,g)=P(h,g)P(k,g)/\mu_g,\qquad Q(h,k)=\sum_g T(h,k,g).
$$
Draw raw letters uniformly and independently inside each group, with **one** raw letter for the shared word. The two branches of $T$ are then independent given that raw letter. Write $I$ for the phase-averaged mutual information of the two triples under $Q$. It equals their grouped mutual information. If $Y$ is the shared raw letter, the raw entropies satisfy
$$
 \bar H(Q_{\rm raw})=2\bar H(P_{\rm raw}^{(3)})-I,\qquad
 \bar H_T(Y\mid H,K)=2\bar H_P(Y\mid H)-\log 7+I.
$$
In these entropy formulas the letters of the two triples are the random variables.

Take common balanced codes of growth $s_0=367^{1/5}<B$, using the 367-word ordinary code in five coordinates and the common-code rate theorem. On an admissible sequence, subcodes can be chosen to have size $s_0^n e^{o(n)}$. Tensor powers synchronize divisibility. Independently permute the coordinates of seven copies within each phase. A particular balanced word occurs in its assigned copy with probability $(s_0/7)^n e^{o(n)}$. Summing the corresponding probabilities over exact raw type classes gives the following expectations. If $N_6$ counts six words of type $Q$ and $N_7$ counts seven words of type $T$, then
$$
 \mathbb E N_6=L_6^n e^{o(n)},\qquad
 \mathbb E N_7=(L_6 L_{\rm loc})^n e^{o(n)},\quad
 L_6=R_3^2(s_0/B)^6 e^{-I},\quad
 L_{\rm loc}=(A^2/B)(s_0/B)e^I.
$$
Their bases are $L_6=635.188022\ldots$ and $L_{\rm loc}=2.222953\ldots$. [Five-coordinate construction](https://arxiv.org/abs/1808.07438) · [Seed checked exhaustively in the replay](phase-patterns/seed367.json)

For any six words of the indicated type, the number of possible seventh words **in one code** of the exact type $T$ is at most $U_{\rm loc}^n$, where
$$
 U_{\rm loc}=(A^2/B)e^{I+\Delta}=2.285119\ldots .
$$
To see this, in each context $(h,k)$ sample the coarse cell from its empirical conditional law under $T$, then sample a bit in the marked cell in proportion to the masses of its two specified groups. Every qualifying seventh word receives the same box score. In a weak phase the loss equals its conditional raw entropy plus the weak chart's uniform log rate minus $\log 7$. In a strong phase the difference from the analogous expression is
$$
 \frac37 h_2(1/3)
  -\sum_{h,k} m_{hk}\,h_2\!\left(T(h,k,2)/m_{hk}\right),\qquad
 m_{hk}=\sum_{j=0}^2 T(h,k,j),
$$
where $h_2$ is binary entropy in nats and a zero mass contributes zero. This identity follows by splitting the entropy of the three marked groups first according to whether a bit is specified. The chart always succeeds on a wildcard. Averaging this difference over all phases gives $\Delta$. Disjoint boxes give the bound.

Fix $b=2.221<L_{\rm loc}$ and call a six-tuple rich if at least $b^n$ seventh words complete it to $T$. For every draw of the seven copies,
$$
 N_7\le b^n N_6+U_{\rm loc}^n N_{\rm rich}.
$$
In expectation the first term has smaller exponential base than $\mathbb E N_7$. Hence the maximum number of rich six-tuples has growth base at least $L_6 L_{\rm loc}/U_{\rm loc}>617.907864$. The number of forks itself has growth base at least $L_6L_{\rm loc}>1411.993457$. Only first moments of these counts enter the construction.

To put all seven roles in a single code, give each copy its role word from one fixed rational header of type $T_{\rm raw}$, inserting the header segments within their respective phases. For each of the six role pairs in a four-word branch, the support in every phase contains every ordinary cycle edge, and the weak support contains a clique on the four even letters. The former crosses every nontrivial coarse partition, and the latter distinguishes every labeled ordinary seven-cycle. For the nine pairs lying in different branches the replay checks $Q(h,k)>0$ for all supported prefixes $h,k$. All raw pairs then occur. This covers all 21 pairs of roles. The header preserves the exact histograms and guarantees that words in different copies are distinct and separated in every state. Its fixed length leaves each rich pair with at least $2.22^n$ distinct shared words at the final length, for all sufficiently large lengths in the sequence.

## A symmetric histogram with an exact fork ceiling

There is a choice of histogram for which any of the four roles can be decoded first with the same loss. In each phase take a uniformly random ordinary cycle edge $E$, draw a uniform endpoint, pass it through the native fine chart, and draw from the reverse chart with uniform raw-letter prior. Let $r_e$ be the grouped law of the resulting letter conditional on $E=e$. Take four independent draws given the same $E$. Their joint law is
$$
       P_*(x_0,x_1,x_2,x_3)=\frac17\sum_e\prod_{j=0}^3 r_e(x_j).
$$
It is invariant under every role permutation. Every two-role raw marginal equals the original pair law $\Pi$. For each individual edge in the strong phase the native chart gives $2r_e(2)=r_e(0)+r_e(1)$. Conditioning on any preceding roles just updates the weights of the seven edges. Their mixture retains the identity. Thus each decoding order has the same exact calibration after **every** prefix. The replay checks the identities and the pair margins with rationals.

Set $R_*=(B/7)^4\exp\bar H(P_{*,{\rm raw}})=57.547692\ldots$ and $D_*=R_*/B=17.346026\ldots$. Every balanced root word has mass $B^{-n}$. Given any fixed root $v$, each ordered triple extending it to $P_*$ has conditional score $D_*^{-n}$. Consequently its degree $d_*(v)$ is at most $D_*^n$. This fixed-root rate is **attainable** in genuine common codes. Each of the three missing roles has the adjacent-pair law $\Pi$ relative to $v$. Use the one-anchor code for each role, independently permute inside each phase and root-letter class, and count their exact joint conditional type. Every candidate triple is covered with density $(B/7)^{3n}e^{-o(n)}$. The conditional type-class size supplies the remaining factor $\exp(n[\bar H(P_{*,{\rm raw}})-\log7]-o(n))$. Four fixed role headers of this type separate the copies and the root. [One-anchor construction and ordinary-cycle verification](WHOLE-WORD-RECTANGLES.md)

For any fixed $r\ge1$, let $f_r$ be the growth base of ordered collections of $r$ such triples sharing a root, with all $1+3r$ words distinct. Put $K_r=B D_*^r$. Then
$$
             (s/B)^{1+3r}\ \le\ f_r/K_r\ \le\ s/B .
$$
For the upper bound there are at most $\sum_{v\in C} d_*(v)^r\le |C|D_*^{rn}$ collections. For the lower bound, specify the rational joint raw type in which the $r$ branches are independent given the one shared root. Its entropy is $r\bar H(P_{*,{\rm raw}})-(r-1)\log 7$. Independently permute $1+3r$ copies of a common code of growth $s$ and take expectations as above. Within a branch the pair law is $\Pi$. Across branches the pair law is $\sum_z\Pi(x,z)\Pi(z,y)/(1/7)$, whose support contains that of $\Pi$ because every $\Pi(y,y)>0$. Fixed headers of the glued type therefore separate all roles. These bounds prove the displayed comparison.

In particular $f_2\le K_2=R_*^2/B=998.223778\ldots$, and $f_2<K_2$ is **equivalent** to $c<B$. The fourth-word upper bound meets the high-rate threshold exactly at this histogram. A useful remaining question concerns the number of nearly saturated **roots**. If $c\ge B$, a sequence must have $B^n e^{-o(n)}$ different words $v$ with $d_*(v)=D_*^n e^{-o(n)}$. Indeed, after splitting at $D_*^n e^{-\delta n}$, the contribution from the smaller degrees to the second moment is at most $B^nD_*^{2n}e^{-2\delta n}$. An exponential reduction in the number of large-degree roots at any fixed positive $\delta$ would settle the strict gap.

## Geometry of shared lists at the original histogram

Write $t_h(d)$ for the conditional probability of coarse cell $d$ for the fourth role of $P$ given prefix $h$. For two actual triples $H,K$ the affinity of their coarse predictions gives
$$
 |\Gamma(H)\cap\Gamma(K)|\ \le\ A^n\prod_i
                 \sum_d\sqrt{t_{H_i}(d)t_{K_i}(d)}.
$$
In the native conditional decoder for $H$, change only the coarse probabilities to those for $K$, retaining the same bit laws within cells. A common completion has exactly the same product of coarse probabilities under the two laws, by its prescribed four-word type with each triple. On its entire box, the ratio of the two product densities is one wherever they assign positive mass, since the ratio depends only on its coarse word. Each common box has mass $A^{-n}$ under both. Sum their geometric-mean masses over the disjoint boxes. On the entire fine-output space the geometric-mean mass is the product on the right after division by $A^n$.

The conditional vectors $t_h$ have 12 distinct values among 28 weak prefixes and 107 distinct values among 107 strong prefixes. Distinct vectors in the same phase have squared Euclidean distance above $10^{-22}$. Their affinity is at most $1-1/(8\cdot10^{22})$, since $1-\sum_d\sqrt{p_dq_d}\ge \sum_d(p_d-q_d)^2/8$. Thus two triples with $A^n e^{-o(n)}$ common completions have different conditional vectors at only $o(n)$ sites. There are $e^{o(n)}$ sequences of such vectors within that distance. For each one there are at most $\exp[n\bar H(h\mid t_h)]$ grouped triple sequences of the prescribed prefix type, by the multinomial bound on each vector class. Within a common code a grouped word identifies at most one raw word, by native-box disjointness. The corresponding growth factor is below $1.051338$. If $c\ge B$, some sequence must therefore realize at least $(R_3/\exp\bar H(h\mid t_h))^n e^{-o(n)}$ different nearly full lists $\Gamma(H)$, with base $26.134673\ldots$.

There is also a site-level constraint valid for **any** shared word. In the weak phase choose a singleton group $j$, or in a strong phase take the singleton group $j=4$. Let the mask of $H$ consist of sites where $P(H_i,j)>0$ and role 0 or 2 of $H_i$ has group $j$. Denote its prescribed phase fraction by $a$ and the joint mass of a masked prefix and $g=j$ by $u$. The common word has group $j$ on $m/7$ sites and exactly $um$ of those lie in each mask. Inclusion-exclusion forces their intersection to have size at least $(2u-1/7)m$. This exceeds the independent-mask benchmark $a^2m$ by more than $0.016886m$ in the weak phase and $0.010856m$ in each strong phase.

## Complete bipartite subgraphs among adjacent pairs

Split a four-word tuple into the adjacent role pair $(0,1)$ and the pair $(2,3)$. Suppose every pairing from a left family and a right family gives the original prescribed histogram $P$. The product of family sizes is at most $12.598901^n$. A code attaining $U=R^n e^{-o(n)}$ would therefore need complete bipartite subgraphs with covering number of growth at least $5.789341\ldots$. Here the covered edges are the four-word tuples, and the restriction to complete subgraphs is essential.

Choose one fine output for each group, using the strong group map $(0,1,0,2,3)$. The resulting fine word still determines its codeword by disjointness. Write $J_{xy}$ for the known empirical law of the two ordered pairs of fine symbols, and set $k(x,y)=J_{xy}/\max(J_X(x),J_Y(y))$ on its support, zero elsewhere. Its row and column sums are at most one. In each phase injectively encode the pair symbols by real numbers. All cross inner products are determined by $J$, so the spans of the left and right differences are orthogonal. Choose a coordinate set on which the left difference span projects bijectively onto the whole coordinate space of that set. The right difference span projects injectively onto the complementary coordinates, since a vector in it supported on the first set is orthogonal to every restriction of a left difference. The corresponding complementary projections thus determine each side in every phase. This is the disjoint-coordinate argument for bicliques in graphs of joint types. [Yu, Anantharam and Chen, Lemma 2 and Theorem 2](https://arxiv.org/abs/2102.00668)

Given any right vertex, assign every left vertex the product of $k$ on its determining coordinates. These masses sum to at most one by the column bounds. Use the complementary coordinates and row bounds given a left vertex. On every pair the product of the two masses equals $\exp(n\bar{\mathbb E}_J \log k)$ by the fixed type. Averaging log masses over the uniform product of the two families and applying Jensen's inequality gives the claimed size bound. An upper bound on the needed number of such complete blocks is open.

## Verification

Run `python3 -I disjoint-boxes/shared_fourth_words.py` from the research package. The standard-library replay checks the seed against every pair of its words, the header supports, the original and symmetric margins, the conditional calibrations, the weighted and unweighted rate comparisons, every coarse-vector separation, and both normalizations of the complete-subgraph certificate. It uses directed rational log intervals. Lean verifies ten finite facts covering the fork identity, multiplicity truncation, shared masks, affinity, mixtures, rooted moments and the strict-cut implication. The conditional type-class constructions and the remaining all-code estimate are treated in the text. [Exact replay](disjoint-boxes/shared_fourth_words.py) · [Replay output](disjoint-boxes/shared-fourth-words-replay.json) · [Lean source](disjoint-boxes/SharedFourthWords.lean) · [Compiler and axiom receipt](shared-fourth-words-verification.json)
