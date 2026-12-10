# A zero-error seven-cycle encoder with 53 raw symbols and 35 checks

For every positive integer $t$ there is a single map $F:\mathbb F_7^{53t}\to\mathbb F_7^{35t}$ on the entire input space such that two distinct inputs which are near in every raw coordinate have outputs far apart in at least one check. Here two letters are near if their difference is $0,1$ or $-1$ modulo seven. Lean checks the theorem with the cycle adjacency used in the upstream statement, including the finite input and output witnesses. [Formal theorem](disjoint-boxes/Systematic35.lean) · [Lean receipt](systematic35-verification.json)

The 35-check construction first replaces ten five-letter input blocks by ten two-letter summaries. At scale one, **35 is the minimum for any decoder using these summaries and the three remaining raw letters**. More generally, if a putative $33t$-check encoder replaces $q$ disjoint five-letter raw blocks by such summaries, even with access to every other input, then **$48q<t$**. Every unrestricted 53-input, 33-check encoder would also have to produce **at least 45 distinct check words** on some slice through each choice of five raw sites, using the published finite bound $\alpha_5\le392$. Whether an unrestricted encoder exists at any positive scale remains open. [Formal necessity bounds](disjoint-boxes/SummaryBudget.lean) · [Lean receipt](summary-budget-verification.json) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/241544)

For arbitrary fixed functions from five inputs to two symbols, the companion proof gives $8q<43t$ without assuming balanced fibers. At scale one, at least 1,712,304 choices of five sites require more than 49 distinct functions of the remaining inputs. [Proof for arbitrary fixed summaries](QUOTIENT-LABELS.md)

## The encoder

Over $\mathbb F_7$ use the five columns

$$
 (1,0),\quad (0,1),\quad (1,2),\quad (1,4),\quad (3,1).
$$

The syndrome of a five-letter word is the linear combination of these columns with its letters as coefficients. Among the $3^5=243$ differences in $\{0,1,-1\}^5$, only zero has syndrome zero. Thus nearby five-letter blocks with the same syndrome are identical.

Let $B$ be the supplied independent code of 367 five-letter words. Take the words whose first two symbols both lie in $\{0,1\}$ and keep their last three symbols. This gives a set $S=\{s_0,\ldots,s_{30}\}$ of 31 independent three-letter words. Any two words selected for this projection are already near in both removed coordinates. The replay verifies all 67,161 pairs of $B$. Such 367-word codes are known from Polak and Schrijver. [Code used here](phase-patterns/seed367.json) · [Polak and Schrijver](https://pure.uvt.nl/ws/portalfiles/portal/82278307/1-s2.0-S0020019018302291-main.pdf)

Split a raw word into ten five-letter blocks and a three-letter tail $z$. Read the ten syndromes as a base-49 number $i$, so $0\le i<K=49^{10}$. Write $i=31a+j$, $0\le j<31$. Give the message the color $(a,z-s_j)$. Equal colors on two nearby inputs put their tails in the same translate of $S$. Independence forces the same tail and the same index $j$. The ten syndromes then agree, and the five-letter calculation recovers equality on every raw coordinate.

There are $343\lceil K/31\rceil=882862817421965331$ colors and $367^7=896731549611390223$ available check words in $B^7$. Assign a distinct check word to every color. Taking $t$ copies gives one encoder on the whole $53t$-symbol domain. The executable uses base-367 digits to make this assignment. Lean proves existence using injections between finite types of the same stated sizes. [Executable encoder and replay](disjoint-boxes/systematic35.py) · [Exact counts](disjoint-boxes/systematic35-replay.json)

## Why a different decoder cannot save the 35th check

All 49 possible syndrome differences occur among the 243 near differences. Hence for *every* ordered pair of syndrome values there are nearby five-letter representatives with those values. The replay checks all 2,401 pairs. Consider any decoder allowed to see all ten syndromes and the full tail. For any two records with nearby tails, choose nearby raw representatives separately in all ten blocks. If the records differ, the inputs differ. A zero-error decoder must therefore separate their check words.

For each record, retain its three tail symbols together with the decoder's checks. The resulting words form an independent code of size $343\,49^{10}$ in $3+r$ sites if the decoder uses $r$ checks. Write $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$. Lovász's strong-power bound gives $343\,49^{10}\le\theta^{3+r}$, whereas the exact comparison is $343\,49^{10}>\theta^{37}$. Taking products shows that the same summaries cannot support $34t$ checks at any positive scale. [Lovász's bound](https://doi.org/10.1109/TIT.1979.1055985)

## A restriction on unrestricted postprocessing at 33 checks

Suppose $q$ disjoint five-letter blocks are summarized and $d=53t-5q$ raw symbols remain available to the decoder. Suppose that for each remainder word $z$ there are at least $s^q$ distinct retained records. Whenever two remainder words are near, every pair of retained records over them must have raw representatives near in every coordinate. This includes records over the same remainder. Each representative has its stated record and remainder. The decoder may use any function of both.

Attaching the remainder $z$ to the check word for each record gives an independent code, by the same representative argument. Therefore

$$7^d\,s^q\le\theta^{d+33t},\qquad
\left[s(\theta/7)^5\right]^q\le\left(\theta^{86}/7^{53}\right)^t.$$

At $s=49$, $\theta^{86}/7^{53}<10033/10000$ and $(10033/10000)^{48}<49(\theta/7)^5$. This proves $48q<t$. At scales one through 48 even one block with this property is impossible.

The representative condition also covers adaptive processing. Fix disjoint physical input blocks. A procedure may visit them in a different order on different branches and choose a local labeling from the remainder and earlier labels. It reads each block once, and its later computation sees only its label. A completed record fixes one fiber in each physical block. Every reachable local fiber must be independent, since two distinct nearby words in the same fiber could otherwise be substituted with the other inputs fixed. If two fibers from different records overlap, their common word is a nearby representative for both. If they are disjoint and their total size exceeds $\alpha(C_7^{\boxtimes5})$, some pair across them must be near. Representatives can therefore be chosen separately in each physical block.

* A balanced map onto 49 labels has 343 words in each fiber. The elementary bound $\alpha(C_7^{\boxtimes5})\le\lfloor\theta^5\rfloor=401$ suffices. Thus the $48q<t$ restriction applies to arbitrary balanced five-input, two-symbol summaries, including nonlinear, context-dependent ones.
* If every reachable labeling has at least 48 fibers of size at least 201, then $s=48$ works. With $q=10t$ and $d=3t$ even $34t$ checks fail, since $343\,48^{10}>\theta^{37}$.
* For a labeling with at most 44 possible values, the published bound $\alpha(C_7^{\boxtimes5})\le392$ forces at least 42 fibers of size at least 197. Otherwise the total size is at most $41\cdot392+3\cdot196<7^5$. At $q=10t$, $343\,42^{10}>\theta^{36}$ excludes $33t$ checks for this class of encoders. This last consequence uses the published five-site upper bound. [O'Neill and Kirkby, with Astra and Fable](https://charlesponeill.com/maths-releases/seven-cycle-five/)

## A five-site test for every encoder

Choose any $b$ raw sites. Write $u$ for the word on those sites and $z$ for the word on the other $d$ raw sites. For each check word $y$, let $U(z,y)=\{u:F(z,u)=y\}$. Every such fiber is independent. Fix an upper bound $K$ for the independence number on $b$ sites. Call a record $(z,y)$ heavy if $2|U(z,y)|>K$.

The heavy records form an independent code on the $d+r$ remaining raw and check sites. If two records were distinct and near, the two associated fibers would have to contain nearby representatives. Indeed, the fibers either overlap or have a union of size greater than $K$. In the latter case, a nearby pair must cross between fibers because each fiber is independent. Taking those representatives would give distinct nearby inputs with nearby outputs, contradicting zero error. Thus, with $p(z)$ heavy outputs at $z$,

$$\sum_z p(z)\le\theta^{d+r}.$$

At the original scale $d=48$, $b=5$, $r=33$, the average of $p(z)$ is at most $\theta^{81}/7^{48}<41.953$. Let $m(z)$ count all distinct check words produced at $z$. Taking $K=392$ gives $7^5\le196(m(z)+p(z))$, so $m(z)+p(z)\ge86$ at every context. Consequently the average of $m(z)$ exceeds $44.047$, and at least one context needs 45 distinct check words. This holds for every choice of the five raw sites, even when every output depends on all inputs. Lean derives 45 from the explicit finite hypothesis $K=392$. With only the Lovász bound $K=401$, Lean proves that some context needs 43 outputs unconditionally. For that estimate take a context with $p(z)\le41$ and observe that $42\cdot200+41\cdot201<7^5$. [Formal statements](disjoint-boxes/SummaryBudget.lean) · [Published five-site bound](https://charlesponeill.com/maths-releases/seven-cycle-five/)

## A complementary test on the output

Starting with all inputs of a proposed $33t$-check zero-error encoder, choose five fresh check coordinates and retain a fraction at least $1/K$ of the current inputs on which these check coordinates are pairwise near. The five coordinates can then be discarded. Repeat adaptively $q$ times on disjoint groups. The final code has at least $7^{53t}/K^q$ words on $86t-5q$ sites. Lovász's bound implies $27q<t$ for $K=367$, $7q<t$ for $K=392$, and $5q<7t$ for $K=401$. For example, a projection with at most 367 possible five-letter words always admits such a step with $K=367$, by retaining its most frequent word. The exact inequalities use the root of $x^3+7x^2-49x+49$ in $(3.3176672,3.3176673)$. [Arithmetic replay](disjoint-boxes/systematic35-replay.json)

Finally, the proper raw coloring constructed above is already smaller than $(7/2)^{33}$. Its color classes are cliques in the complement of the raw graph. Even the ordinary scalar Haemers comparison for a raw-to-check graph homomorphism passes over every field at every positive scale. The source minrank is at most the coloring cost raised to $t$, while the target minrank is at least its fractional Haemers value $(7/2)^{33t}$. [Earlier fractional comparison](DISJUNCTIVE-SQUARE-RANK.md#direct-comparison-of-the-raw-and-check-graphs) · [Bukh and Cox](https://arxiv.org/abs/1802.00476)
