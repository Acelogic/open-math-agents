# Disjoint schedules and the candidate words that serve them

If $c=\Theta(C_7)$ reaches the auxiliary cutoff $B=3.3176298032\ldots$, a single balanced common code must have a family of mutually incompatible schedules of growth base **$1.2054025\ldots$**. In that same code, **at least $3.1219301\ldots$ on the exponential scale** different candidate words must each serve **$1.1237839\ldots$** schedules. In every such incidence the candidate pairs with $2.2633402\ldots$ distinct highly extended roots, each pair admitting $5.9931621\ldots$ ordered completions. These are counts of actual words at a prescribed histogram. Incompatibility means that even an ambient balanced word cannot be a root of both schedules.

We also construct a common code that simultaneously saturates a family of mutually incompatible schedules with growth base above **$1.0051639$**. A second construction raises the unconditional growth base of roots having the maximum triple-extension rate from $2.4187138\ldots$ to **$2.4402699\ldots$**. The unrestricted strict capacity gap remains open. A strict loss in the required abundance of simultaneously serving candidates would settle it. [Earlier root construction and definition of a schedule](SATURATED-ROOTS.md) · [Symmetric histogram and the strict-gap criterion](SHARED-FOURTH-WORDS.md) · [Upstream problem](https://lefttosolve.com/p/itp-shannon-capacity-c7)

## How many roots can two schedules share?

There are sixteen equal phases, each of length $m$, with $n=16m$. A schedule fixes the root's weak group string, of type $(4,1,1,1)/7$. In each of fifteen strong phases it pins exactly $am$ root positions to the letter 6, with $a=3/28$. A balanced word has $fm$ sixes there, where $f=1/7$. Unless otherwise indicated, a growth base $L$ in a necessary or achieved count means $L^n\exp[-o(n)]$ along admissible lengths. The cut $B$ is strictly below the Lovász value.

For any family of schedules a common root is possible precisely when their weak group strings agree and in each strong phase their union of pins has size at most $fm$. Write $z_i m$ for those union sizes. The maximum number of common roots, even when each must attain the maximum triple-extension rate, has exact exponential base
$$
 \exp\!\left[\frac1{16}\sum_{i=1}^{15}\ell(z_i)\right],\qquad
 \ell(z)=(1-z)H\!\left(\frac{3f}{1-z},\frac{3f}{1-z},\frac{f-z}{1-z}\right)+2f\log2 .
$$
Entropies are in nats. For an upper bound, use the native coarse and fine decoder on the unpinned positions. The pinned positions contribute zero loss. The weak group string is already fixed. In particular, with $\rho=\exp[(15/16)\ell(a)]=2.4187138\ldots$, each added pin costs at least a factor of 25 in the finite count upper bound. Indeed $\ell'(z)=\log((f-z)/(1-z))\le-\log25$ for $z\ge a$.

For attainability, start with the single-schedule construction of $\rho^n e^{-o(n)}$ roots of full degree. Within each strong phase require $d_i=(z_i-a)m$ more pins drawn uniformly among the unpinned positions. Every root survives with probability
$$
             \prod_i\binom{(f-a)m}{d_i}\Big/\binom{(1-a)m}{d_i}.
$$
The expected number has the displayed base by the binomial entropy formula. Some refinement attains it, and a permutation within the original schedule cells carries it to any prescribed union of the same sizes. This preserves all codeword degrees. Even fixing all six positions leaves a common-root growth base of $2.1015132\ldots$. [Starting construction](SATURATED-ROOTS.md)

## Finding a large family with disjoint root sets

Let $t=2a-f=1/14$ and let $h$ denote binary entropy. Given one schedule, another can share a root only if their weak strings agree and their strong pin sets meet in at least $tm$ sites in each phase. The fraction of schedules satisfying this has exponential base $1/L$, where
$$
 \log L=\tfrac1{16}H(4/7,1/7,1/7,1/7)
 +\tfrac{15}{16}\big[h(a)-a h(t/a)-(1-a)h((a-t)/(1-a))\big].
$$
For strong intersection size $jm$ the numerator of the hypergeometric probability is $\binom{am}{jm}\binom{(1-a)m}{(a-j)m}$. In the upper tail $j\ge t>a^2$ the first term gives the exponential rate. Thus any set containing a fraction $\exp[-o(n)]$ of all schedules contains $L^n e^{-o(n)}$ pairwise incompatible schedules by greedy deletion, with $1.2054025<L<1.2054026$. [Background on fixed-intersection graphs in Johnson space](https://davidellis2.wordpress.com/wp-content/uploads/2021/07/bcc-ellis-survey-shorter.pdf)

## The true word incidences forced at high capacity

Let $P_4$ be the symmetric four-word raw histogram and $\Pi$ its two-word marginal. Call the first two roles $X$ and $Y$. They range over the same common code. Write $R_j=(B/7)^j\exp\bar H(P_j)$ for the calibrated $j$-word count base. The bar averages the sixteen phase contributions. A single root has at most $D^n$ triples for $D=R_4/B=17.346026\ldots$. A root has at most $G^n$ exact $\Pi$-neighbors for $G=R_2/B=2.8943028\ldots$. Each such pair has at most $Q^n$ ordered completions with $Q=R_4/R_2=5.9931621\ldots$. Every bound follows by starting the native decoder with the indicated roles. If $c\ge B$, the four-word count reaches $R_4^n e^{-o(n)}$. Hence there are $R_2^n e^{-o(n)}$ actual pairs whose two endpoints both have degree $D^n e^{-o(n)}$ and whose completion count is $Q^n e^{-o(n)}$. To see this, remove contributions from low-degree endpoints, then from low-degree pairs, taking the exponential tolerance to zero more slowly than the slack in the total. The total number of candidate endpoints is at most $B^n$ and there are at most $R_2^n$ qualifying pairs. [Whole-word decoding and the lower count](SHARED-FOURTH-WORDS.md)

In a schedule let $U$ be the site label, including its phase. Prescribe the joint law
$$
          \Pr(U=u,X=x,Y=y)=\Pr(U=u)\Pr(X=x\mid U=u)\Pi(y\mid x).
$$
Here $U$ is the native weak group in the weak phase. In a strong phase it indicates whether the site is pinned. The assignment pins three quarters of the occurrences of $X=6$. Let $q_u$ be the resulting law of $Y$ given $u$. Put
$$
 \gamma=(B/7)\exp\bar H(Y\mid U)=3.0929907\ldots,\qquad
 \beta=(B/7)\exp\bar H(X\mid U,Y)=2.2633402\ldots .
$$
There are at most $\gamma^n$ candidates with the prescribed cell histograms in one code. For any such $y$ there are at most $\beta^n$ compatible roots of the prescribed joint type. In a strong phase the two conditional laws used for these native decoders still satisfy $2p(4)=p(0)+p(2)$ and $p(1)=p(3)=p(5)$. For the reverse law of $X$, marking multiplies the likelihood by a factor that depends only on whether $X=6$. The weak laws are uniform within the four-letter group whenever it has positive mass. The calibrated box mass formula therefore gives both upper bounds. The entropy chain rule yields $\gamma\beta=\rho G$.

Choose a uniform schedule for a fixed good pair $(x,y)$. The probability it accepts $x$ is $(\rho/B)^n e^{o(n)}$. Conditional on acceptance, imposing the displayed type costs only a subexponential factor. Among the $x=6$ sites in each strong phase choose the prescribed fraction of each $y$-letter class for the pins. The product of binomial coefficients divided by the unrestricted choice has logarithm $o(n)$, since every class uses the same fraction. Denominators can be synchronized by tensor powers. The resulting mean count of good pairs per schedule is $(\rho G)^n e^{-o(n)}$ and the per-schedule cap is $(\rho G)^n$.

Consequently a fraction $\exp[-o(n)]$ of schedules have this many good pairs on the exponential scale. In each such schedule, $\gamma^n e^{-o(n)}$ different words $y$ each pair with $\beta^n e^{-o(n)}$ qualifying roots, by splitting the count at a slowly vanishing exponential tolerance. We say these words *serve* the schedule. The greedy argument selects $L^n e^{-o(n)}$ mutually incompatible schedules from this family. With at most $B^n$ words available, the mean number of selected schedules per candidate has lower growth base $T=L\gamma/B=1.1237839\ldots$.

## A packing bound for each candidate

There is a useful improvement on the elementary per-candidate bound $G/\beta=\gamma/\rho=1.2787749\ldots$, which follows from disjointness of the root sets. For a fixed $y$ ignore all the roots and count mutually incompatible schedules with the required $Y$-cell frequencies. The number of eligible weak group strings is at most $\exp[mH(U_{\rm weak}\mid Y)]$; here $U_{\rm weak}$ denotes the group label in the weak phase. In each strong phase and each $y=j$ class of size $fm$, the pin frequency is
$$
       e_j=\Pr(\mathrm{pin}\mid Y=j)
             =(1/8,1/16,0,1/16,1/16,1/16,3/8)_j.
$$
The strong pin-mask space has exponent $\sum_j f h(e_j)$. Only a fraction $v=6/7$ of its sites can vary.

Fix $p=1/23$. In each active $j$-class prescribe a subset of fractional size $(e_j-p)/(1-2p)$. Restrict pin masks to have density $1-p$ on that subset and $p$ outside it. The total pin count is still correct. This restricted space has exponent $v h(p)$ per strong phase. Counts and subset sizes may be rounded within $O(1)$ at other admissible lengths.

In a list of masks from this restricted space, let $z_i$ be the fraction that pin site $i$. The mean Hamming distance over all ordered pairs, including the diagonal, is $\sum_i2z_i(1-z_i)\le2mv p(1-p)$ by concavity within each part. Two schedules incompatible in this strong phase have distance greater than $2m(f-a)$. Because $(f-a)-vp(1-p)=1/14812>0$, a list with all distinct pairs that far apart in this phase has size at most 529, up to a fixed enlargement in the presence of rounding. This is the Plotkin argument on a restricted constant-weight space. [Elias–Bassalygo and Plotkin bounds](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/chapters/chap8.pdf)

Fix a weak string and one such restricted space in each strong phase. Color every pair of incompatible schedules by one phase witnessing their incompatibility. A monochromatic clique has bounded size by the single-phase estimate. The finite Ramsey theorem with fifteen colors bounds the entire family in this product by a constant independent of $m$. Permutations inside each $y$-letter class act transitively on eligible masks, so averaging translates of the restricted space gives the per-word upper growth base
$$
  C_Y=\exp\!\left[\tfrac1{16}H(U_{\rm weak}\mid Y)+
       \tfrac{15}{16}\Big(\sum_j f h(e_j)-v h(1/23)\Big)\right]
         <1.1942289 .
$$
Without a fixed $y$, use all sites, pin frequency $a$ and $p=1/27$. The corresponding margin is $1/20412$ and the single-phase list bound is 729. This gives an upper growth base of $1.2748360$ for any mutually incompatible family, even using all schedules. Exceeding the root count by disjointness alone would require $B/\rho=1.3716503\ldots$.

Finally, the total number of incidences between the selected schedules and their serving words is at least $(L\gamma)^n e^{-o(n)}$. Candidates below $T^n e^{-o(n)}$ can be made to contribute a negligible part of this total by choosing the tolerance slowly enough. Each other word accounts for at most $C_Y^n e^{o(n)}$ incidences. Therefore at least
$$
                  (L\gamma/C_Y)^n e^{-o(n)},\qquad
                  L\gamma/C_Y=3.1219301\ldots,
$$
different true words must each serve $T^n e^{-o(n)}$ mutually incompatible schedules. They themselves have near-full degree and their pair completions and root degrees are as specified above. A uniform exponential saving in either necessary multiplicity, with a fixed positive tolerance in the component degree thresholds, would imply $c<B$.

## What can already happen in one actual code?

The fixed-schedule candidate-code construction needs an ordinary-state density of at least $(B/7)^n e^{-o(n)}$ in its conditional type class. A small improvement allows us to release some of the schedule information while retaining this density. In addition to the one-site palettes and uniform translates of the 367-word five-site code, choose one of its five coordinates and one cyclic shift or reflection of that coordinate. Let $m_i$ be its symbol multiplicities after this relabeling. Independently translate the other four coordinates uniformly. For a block with distinguished letter $i$, exactly $m_i$ of the $7^4$ translations accept it. All translations give an independent copy. On words of cell type $r$, first require that each of the five residue classes has that same type, at subexponential cost by multinomial counting. This yields the additional log-coverage certificate $\tfrac15\sum_i r_i\log(m_i/7^4)$ per site. The replay chooses the better certified method separately in each cell and ordinary labeling. [Five-site seed](https://arxiv.org/abs/1808.07438) · [Verified seed words](phase-patterns/seed367.json)

* **Release weak groups.** Leave $1/14$ of the weak sites unspecified and balanced. Fix the weak groups on the remaining sites in their usual proportions and keep the original strong pins. The certified ordinary candidate coverage multiplied by seven exceeds $3.3177014>B$. The common root rate is $2.4312039\ldots$. The free weak group strings give original-schedule refinements with growth base $\exp[H(4/7,1/7,1/7,1/7)/224]=1.0051639\ldots$. Each root belongs to exactly one refinement. Splitting the near-full roots over these refinements, each with original cap $\rho^n$, gives $1.0051639\ldots$ on the exponential scale of mutually incompatible schedules that simultaneously attain the full local root and degree exponents.
* **Release strong pins.** Keep all weak groups and pin just $5/48$ of each strong phase. The certified candidate coverage multiplied by seven exceeds $3.3177397>B$. The full-degree roots now have growth base $2.4402699\ldots$. The number of refinements back to $3/28$ pins has base $1.0188855\ldots$. Every compatible root belongs to $\binom{13m/336}{m/336}^{15}$ of these refinements. Dividing incidences by the number of refinements gives a mean of $\rho^n e^{-o(n)}$, and the cap $\rho^n$ then forces a fraction $e^{-o(n)}$ of all refinements to attain both local exponents. Their root sets can overlap.

For both variants, the replay checks all 360 labeled ordinary cycles and 35 weak plus 420 strong chart choices with directed rational log bounds. In a strong phase the root laws distinguish only letter 6, so all charts whose singleton is 6 have the same exponent. The replay compares the other charts strictly, including placing the weak chart in a different phase. The conditional candidate laws average to uniform in each phase, so the auxiliary candidate bound follows by the same concavity calculation as before. The transitive type-class theorem and the three independent permutations serving every root give the stated simultaneous constructions. [Root construction and common-code theorem](SATURATED-ROOTS.md)

There is also an unconditional lower bound for a related many-candidate count. Start with the $2.4402699\ldots$-rate family of full-degree words $y$. For each $y$, splitting its degree gives $G^n e^{-o(n)}$ distinct neighbors $x$ that individually admit $Q^n e^{-o(n)}$ pair completions with $y$. Over uniform schedules eligible for this $y$, the mean number of such compatible $x$ with the prescribed cell type is $\beta^n e^{-o(n)}$ on the exponential scale. Indeed each edge is accepted with probability $(\rho/B)^n e^{o(n)}$ over all schedules, and $y$ is eligible with probability $(\gamma/B)^n e^{o(n)}$ by type counting. The cap $\beta^n$ makes a fraction $e^{-o(n)}$ of eligible schedules rich in actual pair completions. Randomly permute any $L^n e^{-o(n)}$-member incompatible schedule packing within phases. Averaging simultaneously across all these $y$, then applying the per-candidate bound $C_Y$, gives a single packing and at least **$2.2963238\ldots$ on the exponential scale** different full-degree candidates, each with $T^n e^{-o(n)}$ packed schedules of this kind. Each of the corresponding roots has the stated pair completions with its candidate. Whether these roots also have near-full total degree, and whether these schedules each saturate their entire root population, remains open for this construction. The high-capacity necessity includes both requirements.

Sampling the schedules gives a stronger conclusion. In one incompatible packing the necessary number of highly serving candidates has the full growth base $B=3.3176298\ldots$, with the same per-word service threshold. Two schedules must share candidates of base $2.9144403\ldots$ at a prescribed joint type. [Uniform packing, sharp pair count and multi-schedule constructions](SCHEDULE-LIST-PACKING.md)

## Verification

Run `python3 -I disjoint-boxes/schedule_families.py` from the research package. It reconstructs the conditional laws and calibrated row identities, checks the actual 367-word code and every orientation used, derives the packing and overlap constants, and checks the two looser root schedules and their refinement counts. The finite Lean statements cover pin intersections, ordered Hamming distances, Bernoulli variance, the Plotkin estimate, both numerical margins, and incidence counting. The entropy, Ramsey and asymptotic type-class arguments are given above. [Exact replay](disjoint-boxes/schedule_families.py) · [Certified intervals](disjoint-boxes/schedule-families-replay.json) · [Lean source](disjoint-boxes/ScheduleFamilies.lean) · [Compiler receipt](schedule-families-verification.json)
