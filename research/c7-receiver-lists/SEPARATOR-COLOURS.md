# Which pairs does a seven-cycle check separate?

Let $A_n$ be the independence number of the $n$th strong power of the seven-cycle, $c=\lim A_n^{1/n}$ its Shannon capacity, and $\theta=7\cos(\pi/7)/(1+\cos(\pi/7))$. Two words are near when their letters agree or are adjacent on the cycle at every site. The submitted reduction asks for a collision in a systematic encoder $(x,F(x))$ at $d=53t$ raw sites and $m=33t$ checks. [Left to Solve PR](https://github.com/lefttosolve2/open-math-agents/pull/241544)

## A four-color requirement at the submitted rate

Suppose the encoder has zero error. For each distinct near pair of raw messages, assign the pair to any check that separates it. Let $B_j$ be the graph on the messages with the pairs assigned to check $j$ as edges. Choices can depend on the entire pair. One may also assign a pair to several checks. The check values give a homomorphism $B_j\to\overline{C_7}$, and hence a proper four-coloring. Three colors suffice on fewer than **one check in a thousand**, for every assignment. At $t\le30$ every check requires four colors even on the pairs for which it is the sole separator. To see the latter statement, assign a pair to the designated check only when necessary.

If $q$ checks admit proper three-colorings, within each joint color class the raw sites and the remaining ordinary checks still separate all messages. The finite Lovász bound gives
$$
7^{53t}\le3^q\theta^{86t-q},\qquad
q/t\le\log(\theta^{86}/7^{53})/\log(\theta/3)=0.03263234\ldots .
$$
The stronger rational comparison $q<33t/1000$ gives the stated fraction of the $33t$ checks. The exact inequalities $3\theta^{2579}<7^{1590}$ and $7^{1643}<3\theta^{2665}$ put the first possible one-trit scale at 31 in this bound. The color-class argument, both strict comparisons and $30q<t$ are kernel-checked. [Lean source](disjoint-boxes/SeparatorColours.lean)

## A sufficient target with one noiseless trit per 31 units

At $t=31s$, take $1643s$ raw sites, $1022s$ ordinary checks and $s$ noiseless trits. A trit is one physical check taking the mutually distinguishable values $0,2,4$. Excluding these zero-error encoders for unbounded $s$ would prove
$$
c\le B_{31}=(7^{1643}/3)^{1/2665}=3.3176657536\ldots<\theta.
$$
It even suffices to exclude encoders whose ordinary check outputs belong to a single independent code. Existence at one scale requires $7^{1643s}\le3^s A_{2665s}$ by fixing the trits. Conversely, if $3c^{2665}>7^{1643}$ then $K=3^s A_{1022s}$ and $A=A_{1643s}$ satisfy $KA/N>\log N$ for every sufficiently large $s$, where $N=7^{1643s}$. Indeed $(KA/N)^{1/s}\to3c^{2665}/7^{1643}>1$. Use $K$ random translates of a maximum raw independent set. The expected number of missed messages is $N(1-A/N)^K\le N\exp(-KA/N)<1$, so some choice covers the raw domain. Assign each input to its first covering translate and label the translates by distinct elements of the product of the check palette and the trit strings. Inputs in the same translate are already distinguishable in their raw sites. The Lean proof constructs hybrid encoders at arbitrarily large multiples from a single ordinary code above the threshold. It also proves that exclusion at every positive scale implies both the upstream seven-cycle step and the strict capacity inequality, using the rational upper bound $3.317666$. The all-sufficiently-large statement above uses the ordinary capacity limit.

More generally, if $c>7^{53/86}$, the supremum of $q/t$ over all full zero-error encoders and assignments with $q$ three-colorable checks is exactly $(86\log c-53\log7)/\log(c/3)$. For necessity use $A_{86t-q}\le c^{86t-q}$. For sufficiency choose any smaller nonnegative rational fraction and take large multiples of its denominator. The cover argument uses $3^q A_{33t-q}$ output labels. The trit values themselves properly color each assigned trit graph.

## How many messages need four colors?

Choose for each check $j$ a subset $U_j$ on which its assigned graph admits $L$ colors. Let $H(x)$ be the number of those subsets containing $x$. For $z\ge0$,
$$
\sum_x(1+z)^{H(x)}\le\theta^d(\theta+Lz)^m .
$$
Expanding over subsets $S$ of selected checks counts their common retained messages. Color that intersection jointly at the checks in $S$ to bound its size by $L^{|S|}\theta^{d+m-|S|}$. This proof also applies when the original message set is a subset of the raw space. [Kernel-checked moment bound](disjoint-boxes/SeparatorColours.lean)

For $d=53t,m=33t$, convexity gives $\mathbb E H/m<0.308,\,0.610,\,0.909$ for $L=1,2,3$ respectively under uniform raw input. Thus making every check three-colorable requires deleting more than **9.1% of its input words on average**, even with a different deletion set at each check. Markov’s inequality also gives $\Pr[H\ge0.91m]<(399/400)^t$. The replay checks these comparisons at $z=1/32,3/100,1/20$ by raising rational bounds to integer powers. [Exact arithmetic](disjoint-boxes/separator_colours.py)

## A seven-message obstruction at every check

Assume $c>7^{53/86}$. For every sufficiently large $t$ there is a full zero-error encoder in which **every** assignment $B_j$ contains a copy of $\overline{C_7}$ at **every** check. Each graph therefore has the same homomorphism class as $\overline{C_7}$, fractional and circular chromatic number $7/2$ and complementary Lovász number $\theta$. The same 16 raw inputs can still witness the noncubic condition at all checks. [Circular coloring and graph homomorphism](https://doi.org/10.1017/S0004972700032627)

First build a zero-error encoder using $m-2$ checks. The translate proof applies since $(A_d A_{m-2}/7^d)^{1/t}\to c^{86}/7^{53}>1$. Append two zero markers. Give the $m$ designated checks and one additional face distinct raw addresses in $\{0,2,4\}^{\lceil\log_3(m+1)\rceil}$. Use four more raw positions and set any remaining ones to zero. Different addresses are far.

At the address for check $j$, use seven words indexed by $a\in\mathbb Z/7$. At the raw position for center $b\in\{0,2,4,6\}$ put $0$ if $a=b$, $2$ if $a$ is a neighbor of $b$, and $1$ otherwise. These four centers cover the edges of the cycle. Two distinct patterns are near precisely when their indices are nonadjacent. Send $a$ in check $j$ and keep all other checks fixed, with the two markers ordinarily 2. When $j$ is a marker its companion remains 2. Every ordinary input is separated from every override, and the 14 raw-near pairs at this address can be separated only by $j$.

At the last address use a binary four-face. Send ordinary checks zero and both markers 2 at its origin. Give the other 15 inputs distinct ordinary check strings in $\{2,4\}^{m-2}$ and both markers 4. Against the origin, every one-site near indicator restricts to the Boolean delta at zero. Its nonzero fourth alternating difference excludes degree at most three. The construction modifies only $7m+16$ raw inputs. The replay instantiates it on all $7^6=117649$ inputs of a six-input, eight-check encoder. The marker extension and the forced private edges have Lean proofs. [Common-face argument](https://github.com/lefttosolve2/open-math-agents/pull/241544#issuecomment-7566930582) · [Replay output](disjoint-boxes/separator-colours-replay.json)

## A lower-rate code that saturates partial colorings

The five-site code with raw $a,b,c$ has checks $-a-b-3c$ and $-2a-4b-c$ over $\mathbb F_7$. Each private graph contains seven disjoint triangular tori on $\mathbb F_7^2$, with directions $\pm u,\pm v,\pm(u+v)$. In raw coordinates take $u=(0,0,1),v=(1,1,0)$ for check one and $u=(1,0,0),v=(0,-1,0)$ for check two. All six differences distinguish only the designated check. The cosets of each plane partition the raw space.

The triangular torus has independence number 14. The replay tries all 29 independent masks for the first seven-cycle row, maximizes over six row transitions and checks the closing transition. One color class therefore contains at most $7\cdot14=98$ inputs. Any $L$ disjoint adjacent pairs of check symbols attain $98L$ for $L=1,2,3$ because each check is uniform. This holds for every assignment. Products inherit the same fractions by fixing all other raw blocks. Their rate is $7^{3/5}$.

A vector test still sees a saving on the second private graph. The map $(a,b,c)\mapsto(a,-b-2c)$ sends its eight private differences to edges of the triangular torus. Use the real and imaginary parts of the three characters $(2,2),(2,3),(3,2)$, normalized to unit length. Their inner product on each torus edge is $\rho=(2\cos(4\pi/7)+\cos(6\pi/7))/3$. For $x=2\cos(2\pi/7)$ this is $(x^2-x-3)/6$. Its cubic $x^3+x^2-2x-1=0$ gives $1<x<5/4$. Adjoin one common coordinate with squared weight $-\rho/(1-\rho)$ and rescale the three character components to preserve unit length. Endpoints of each torus edge are now orthogonal. The reciprocal of the squared common overlap is $1-1/\rho<139/43<\theta$. Thus a vector bound detects a loss even on a graph whose ordinary and fractional color counts are saturated. The seven-message construction explains why applying such bounds to large subsets of inputs is the outstanding issue. [Lovász’s orthogonal-representation argument](https://www2.math.ethz.ch/t3/fileadmin/math/ndb/00238/07403/Lovasz_eth_orth1.pdf)

## A triangle-free separator graph with the full Lovász value

Neither archived 367-word code contains a private copy of $\overline{C_7}$ at any of its five sites. To check this, seek seven vertices, one per physical symbol, whose 14 required edges are all private. This tests all copies. An endomorphism of $\overline{C_7}$ has at most two preimages in any adjacent pair of letters. The seven adjacent pairs count each input twice, so each adjacent pair has exactly two preimages. Odd cycle length forces each letter to have one, and the endomorphism is an automorphism. The replay checks all ten private graphs. [Five-site constructions](https://arxiv.org/abs/1808.07438)

Absence of even **every triangle** can coexist with the full single-check Lovász value. Let $K=\overline{C_7}$, let $H$ be the Hoffman–Singleton graph, and form the categorical product $B=K\times H$, where both coordinate pairs must be edges. This $350$-vertex graph has $4900$ edges and no triangles. Projection gives $B\to K$. Nevertheless $\vartheta(\overline B)=\theta$. This is also an instance of the categorical-product theorem for complementary Lovász numbers. [Godsil, Roberson, Šámal and Severini](https://arxiv.org/abs/1305.5545) · [Hoffman–Singleton graph](https://mathworld.wolfram.com/Hoffman-SingletonGraph.html)

Here is a direct certificate. Put $a=\cos(\pi/7)$ and $L_{ij}=(a+\cos(6\pi(i-j)/7))/(1+a)$. This positive semidefinite matrix has diagonal one, zeros on adjacent seven-cycle symbols, nonnegative entries and row sum $\theta$. The matrix $D=(L-I)/(\theta-1)$ is stochastic and symmetric, with spectrum in $[-1/(\theta-1),1]$. For the adjacency matrix $M$ of $H$ the replay verifies $M^2=6I+J-M$ at all $2500$ entries. The graph is 7-regular, so its normalized adjacency has nonconstant eigenvalues in $\{-3/7,2/7\}$. Since $\theta<10/3$, the matrix
$$
W=I+(\theta-1)\,D\otimes (M/7)
$$
is positive semidefinite. It has unit diagonal, row sum $\theta$, and off-diagonal support on $B$. Dividing by 350 makes it a feasible trace-one certificate for the complementary Lovász number with objective $\theta$. The physical projection gives the reverse bound.

This graph can occur as the **entire private graph of a check**, up to isolated inputs. For each vertex $v$ use one raw coordinate and send the word that is 0 at $v$, 1 at its neighbors, and 2 elsewhere. Distinct words are near exactly on graph edges. Give these words the first component of $v$ as their designated check, hold the other ordinary checks constant, and give them another marker equal to 2. Off this finite set send zero at the designated check and marker, together with any base zero-error encoder. Each special/ordinary pair is separated by the marker. Outside the patch the designated check is constant. At the submitted dimensions a base with two spare checks exists for sufficiently large $t$ if $c>7^{53/86}$. The same construction is unconditional with enough base checks, for example by doubling each raw symbol. [Exact graph realization in Lean](disjoint-boxes/SeparatorColours.lean)

More generally, for **any fixed $h$** the private graph can have $\vartheta(\overline B)=\theta$ while every set of at most $h$ vertices is bipartite. Choose a nonbipartite 30-regular Lubotzky–Phillips–Sarnak graph $H$ with girth greater than $h$. One can use $p=29$ and sufficiently large primes $q\equiv1\bmod116$, so 29 is a quadratic residue modulo $q$. Its nonconstant normalized eigenvalues have absolute value at most $2\sqrt{29}/30<3/7$, giving the same matrix certificate. An odd cycle of length at most $h$ in $B$ would project to an odd closed walk in $H$, and hence to an odd cycle of at most that length. These are finite graphs for each fixed $h$. The embedding can require many raw sites. [Lubotzky, Phillips and Sarnak](https://doi.org/10.1007/BF02126799) · [Parameters of the nonbipartite family](https://arxiv.org/abs/1009.3130)

The large-girth example also has the full fractional chromatic number. The ratio bound gives $\chi_f(H)\ge 1+30/(2\sqrt{29})>7/2$. Zhu’s product theorem gives $\chi_f(B)=7/2$. Both factors are vertex-transitive, so $\alpha(B)/|B|=2/7$. For $L=1,2,3$ the largest $L$-colorable induced subset has density exactly $2L/7$, attained by taking $L$ adjacent pairs in the first coordinate. These densities concern the vertices of $B$. The systematic realization adds ordinary raw inputs, which are isolated in this designated private graph. [Zhu’s fractional product theorem](https://doi.org/10.1016/j.ejc.2011.03.004)

Run `python3 verify.py --separators` from the public research directory to compare the finite computation with the recorded output. Adding `--mathlib-project PATH --repo PATH` checks the upstream files and the research modules with Lean 4.33.1. The unrestricted inequality and the one-in-31 exclusion remain open.
