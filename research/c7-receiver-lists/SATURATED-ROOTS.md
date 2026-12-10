# Many simultaneous saturated roots in a single seven-cycle code

There are genuine common seven-cycle codes with **$\rho^n e^{-o(n)}$ different root words**, each having **$D^n e^{-o(n)}$** ordered triples of other codewords that give the prescribed symmetric four-word histogram. Here
$$
 2.4187138<\rho<2.4187139,\qquad 17.346026<D<17.346027 .
$$
Both exponents hold in the same code along the same sequence of block lengths. The number of triples per root attains its known upper growth base. At a fixed partial specification of the root letters, the root count also attains its exact upper growth base $\rho$.

If $c=\Theta(C_7)\ge B=7(2^{22}/3^{90})^{1/112}=3.3176298032\ldots$, some codes would need $B^n e^{-o(n)}$ roots of this degree. Below we reduce that requirement to the fraction of partial specifications that can attain near-maximal counts in one code. The unconditional upper estimate needed to prove $c<B$ remains open. [Symmetric histogram, rooted degree and implication for the strict gap](SHARED-FOURTH-WORDS.md) · [Upstream problem](https://lefttosolve.com/p/itp-shannon-capacity-c7)

## Specifying some of the root letters

As in the four-word reduction, there are sixteen phases of equal length $m$ and $n=16m$. Each raw word is uniform on the seven letters within each phase. The common code separates all labeled ordinary seven-cycles, and words in the same auxiliary chart have disjoint fine-output boxes. There is one native weak phase with groups $(0246,1,3,5)$. Each native strong phase has specified letters 0 and 2, wildcard 4, the unmarked triple $(135)$ and singleton 6. The symmetric raw law $P_4$ takes four independent reverse-chart draws given one uniform ordinary edge. All its two-word marginals are the same raw law $\Pi$. Given a root $x$, write $\mathcal L(x)$ for the ordered triples of codewords of type $P_4$ with $x$. The native decoder gives $|\mathcal L(x)|\le D^n$ for $D=(B/7)^4\exp\bar H(P_4)/B$. Bars average over phases. [Definitions, calibration and separating headers](SHARED-FOURTH-WORDS.md)

A *schedule* fixes the native group of the root at every weak site with the prescribed counts. In each strong phase, it designates exactly $3m/28$ positions where the root must have letter 6. A root is free to use 6 in other positions as well. Uniform raw balance forces the relative counts on those other positions to be $(4,4,4,4,4,4,1)/25$. Let $U$ denote the schedule's label at a site, including its phase. The weak conditional root laws are uniform on their indicated groups. In the strong phase the two conditional laws are the point mass on 6 and the stated seven-letter distribution, at frequencies $3/28$ and $25/28$.

In the native weak chart all compatible roots have the same group sequence. In a strong phase the designated positions contribute no choice to the native chart. The free positions have coarse-cell frequencies $(12/25,12/25,1/25)$. Their two specified bits are equally likely and have combined mass $8/25$. Thus the upper rate for roots at a fixed schedule is
$$
 \log\rho=\frac{15}{16}\frac{25}{28}
       \left[H(12/25,12/25,1/25)+\frac8{25}\log2\right].
$$
For example, draw coarse cells from their empirical law and fine bits in proportion to the specified counts. Every compatible balanced root box has the same mass $\rho^{-n}$. The disjoint boxes bound the number of roots in any common code by $\rho^n$.

This rate is achievable separately in every auxiliary state. For a conditional input law $p$, a weak chart realizes rate exponent $H(D_{\rm coarse})$. A strong chart realizes $H(D_{\rm coarse})+(a+b)h_2(a/(a+b))$, where $a,b$ are the probabilities of the two specified letters. Within each coarse word, fix the wildcard positions of the prescribed counts and use every prescribed arrangement of the specified bits. Coarse and bit counts are imposed in each schedule cell. The replay enumerates the 35 weak and 420 strong labeled choices. It checks that no combination, including moving the weak phase, gives a lower exponent than $\log\rho$. Ties with the native value are checked as exact symbolic sums of logs. For the ordinary states the replay supplies a rate above $2.6245933$ in every one of the 360 labeled cycles. The finite-family capacity theorem on the transitive product type class consequently gives one common root code of rate $\rho$ at any prescribed schedule. The rate theorem is applied separately to the root class and the candidate class below. [Gargano, Körner and Vaccaro](https://doi.org/10.1016/0097-3165(94)90108-2) · [Use of transitive type classes in the four-word reduction](WHOLE-WORD-RECTANGLES.md)

## Choosing candidate words for all roots at once

Conditional on a schedule cell with root law $p_u$, the candidate letter distribution is $q_u(y)=\sum_x p_u(x)\Pi(y\mid x)$. Within each phase these candidate laws average to the uniform distribution. In the candidate type class prescribed by the $q_u$, a common code can cover a fraction at least $(B/7)^n e^{-o(n)}$.

For the auxiliary states this follows from the same conditional-entropy calculation as for the fixed adjacent anchor. In a weak chart the loss from raw entropy is $H(Y\mid D_{\rm coarse})$. In a strong chart it is $H(f(Y)\mid D_{\rm coarse})$, where $f$ merges the two specified letters. These are concave functions of the raw input law. Their averages over schedule cells are at most their uniform-input values in each phase. The phase-averaged uniform loss is $\log(7/B)$ for every auxiliary state. [Conditional chart construction](WHOLE-WORD-RECTANGLES.md)

For each ordinary labeling and cell, choose either a random translate of the checked 367-word seed in five coordinates, or independent random translates of the independent three-letter palette with offsets $0,2,4$. If a letter $y$ has inclusion probability $b_y$ in that palette, a word of cell type $q$ has inclusion probability $\exp(m_u\sum_y q_y\log b_y)$ on its $m_u$ sites. All words included in one draw are independent for that cycle. For the seed the coverage base is $367^{1/5}/7$. The same calculation with $p_u$ gives the ordinary root lower bound above after adding the root type entropy. The rational replay certifies that the smallest constructed candidate coverage base, multiplied by seven, exceeds **$3.3176345$** over all 360 labelings. This exceeds $B<3.3176299$. The finite-family theorem and transitivity now give the asserted common-code density throughout the candidate class. [Five-coordinate seed](https://arxiv.org/abs/1808.07438) · [Seed words checked by the replay](phase-patterns/seed367.json)

Fix a schedule and a common root code of size $\rho^n e^{-o(n)}$. Independently permute three copies of the candidate code within the schedule cells. These are **three choices total for the entire root code**. For every root $x$, prescribe the conditional type of the three candidate letters given $x$ to be $P_4(\cdot\mid x)$ separately in each phase and schedule cell. Their individual margins agree with $q_u$. For each root the number of candidate triples before the code restrictions is
$$
                  \exp[n(\bar H(P_4)-\log7)-o(n)] .
$$
Indeed the extra schedule label leaves the prescribed candidate law given $x$ unchanged, and the pooled root margin in each phase is uniform. Any particular candidate word of the cell type is equally likely to belong to its permuted copy. The three choices are independent, so the expected degree for each root is at least $D^n e^{-o(n)}$. The error is uniform over roots because all have the same cell counts. Summing over the roots shows that some **single choice** of the three copies gives aggregate degree at least $\rho^n D^n e^{-o(n)}$.

Give the roots and the three candidate copies distinct role headers of the same full four-word type. Their pair supports separate all states as in the symmetric construction. Choose the fixed header length in each phase to permit the indicated schedule fractions, then append a compatible schedule for the root header. The histograms and the input balance are preserved. Tensor powers synchronize the type denominators. The resulting union is a single common code. For each root its full degree still has upper bound $D^n$ at the final length. Splitting the aggregate at $D^n e^{-\epsilon_n n}$ for an $\epsilon_n\to0$ chosen more slowly than its error proves the simultaneous root and degree bounds. More explicitly, if the normalized mean over the chosen roots is at least $e^{-a_n n}$ with $a_n\to0$ and $a_n n\to\infty$, a fraction at least $e^{-a_n n}-e^{-2a_n n}$ has normalized degree at least $e^{-2a_n n}$.

The argument also works for any fixed positive number $k$ of candidate words using the symmetric $(k+1)$-word law. The one-candidate margin remains $\Pi$ and only the conditional joint type-class entropy changes.

## What the global estimate must control

Every balanced root is compatible with exactly
$$
 M_{\rm word}=\binom{m/7}{3m/28}^{15}
$$
schedules. The number of possible schedules is
$$
 M_{\rm all}=\binom{m}{4m/7,m/7,m/7,m/7}\binom{m}{3m/28}^{15}.
$$
The ratio has growth base exactly $B/\rho=1.3716503\ldots$. In fact its logarithmic rate is
$$
 \frac1{16}H(4/7,1/7,1/7,1/7)
     +\frac{15}{16}\left[h_2(3/28)-\frac17h_2(3/4)\right].
$$
The replay verifies $\rho\exp(\text{rate})=B$ by clearing denominators to the 448th power and comparing exact rationals.

For any subset of $M$ roots in one code, the **mean** number compatible with a uniform schedule is exactly $M M_{\rm word}/M_{\rm all}$, by counting incidences. Each schedule accommodates at most $\rho^n$ roots. If $c\ge B$, there is a sequence with $B^n e^{-o(n)}$ roots having degree $D^n e^{-o(n)}$. On that sequence a fraction at least $e^{-o(n)}$ of all schedules must each contain $\rho^n e^{-o(n)}$ of those roots, by truncating the mean as above.

This gives a sufficient remaining estimate. For some fixed $\delta,\eta>0$, show that, in every common code at large admissible lengths, at most an $e^{-\eta n+o(n)}$ fraction of schedules contain at least $\rho^n e^{-\delta n}$ roots of degree at least $D^n e^{-\delta n}$. That estimate would prove $c<B$. The construction shows that any particular schedule can attain both local exponents. It leaves open the fraction that can do so together in the same code.

## Verification

Run `python3 -I disjoint-boxes/saturated_roots.py` from the research package. The standard-library replay verifies the actual seed, raw and candidate margins, each palette bound with integer weights, the auxiliary chart minima, the strict candidate comparison and the exact schedule identity. The common-code construction and its asymptotic counting proof are given above. [Exact replay](disjoint-boxes/saturated_roots.py) · [Certified results](disjoint-boxes/saturated-roots-replay.json)

Lean verifies the finite root margins, independent role choices, simultaneous averaging, degree truncation, schedule incidence count, and rational candidate margin. The six declarations passed the guarded check. Later work constructs families of schedules that can saturate in the same code. [Lean source](disjoint-boxes/SaturatedRoots.lean) · [Compiler receipt](saturated-roots-verification.json) · [Disjoint schedules and their shared candidates](SCHEDULE-FAMILIES.md)
