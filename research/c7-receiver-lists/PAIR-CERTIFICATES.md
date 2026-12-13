# Exact optima of the recursive cylinder bounds

Use the [pair problem and notation](PAIR-CYLINDERS.md) on the full word space. In the ordinary recursion take $U_0=1$ and $U_d=\lfloor P(G_d,U)\rfloor$ for each successive length. In the strengthened version supply $U_3=33$. We show the respective optima equal $\tau^n$ from $n=4$ and $n=5$ onward. This concerns the proposed relaxation, even at lengths where true codes are smaller.

The [exact verifier](disjoint-boxes/pair_certificates.py) uses Python integers and rational numbers. Run `python3 -I disjoint-boxes/pair_certificates.py` and compare the output with [the receipt](disjoint-boxes/pair-certificates.json). The arithmetic certificate is independent of the floating point optimization that suggested the seeds. The proof of how the inequalities cover all lengths is given below. [PairPure.exact_value](disjoint-boxes/PairPure.lean) verifies the implication from cylinder feasibility of the unscaled kernel to exact optimality. The finite arithmetic and interval induction are separate from Lean.

## Lengths one through seven

Use a symmetric function $f$ of the histogram of the letters' cyclic distances from zero, in the order 0, 1, 2, 3. Set $X_{xy}=f(x-y)/7^n$. This is feasible if $f(0)=1$, $f$ is nonnegative and zero on nonzero near differences, every Fourier coefficient is nonnegative, and every cylinder sum is within its cap. The characters of the finite abelian group diagonalize $X$ and the zero-frequency coefficient of $f$ is its score.

The [seeds](disjoint-boxes/pair-seeds.json) give one entry for each weak composition of $n$ into four parts in increasing lexicographic order. A record $[x,y,z,d]$ denotes $(x+ya+za^2)/d$, where $a$ is the unique root of $a^3+2a^2-a-1=0$ in $(0.8019377,0.8019378)$. See [PairSeed](disjoint-boxes/PairSeed.lean) for this identification. Multiplication reduces the cubic exactly. The checker recognizes algebraic zero by the three coefficients, then certifies all other signs by interval bounds after bisection. An unresolved sign fails the run.

For a frequency of distance $i$, form the local row
$$
 \left(1,2\cos(2\pi i/7),2\cos(4\pi i/7),2\cos(6\pi i/7)\right).
$$
The three nontrivial doubled cosines are $a^2+2a-1$, $(a^2+2a-1)^2-2$, and $-1-a$. A fixed edge or free position instead gives one of
$$
 (1,1,0,0),\quad (0,1,1,0),\quad (0,0,1,1),\quad
 (0,0,0,2),\quad (1,2,2,2).
$$
In particular the edge between 3 and 4 counts twice at distance three. Multiply the corresponding linear forms for all positions. Dotting the resulting monomial coefficients with the seed computes the Fourier coefficient or cylinder sum. The full set of histograms covers every frequency and translate. The replay checks 364 frequency histograms and 853 proper cylinder histograms over eight seeds.

For $n=1,2,3$ the seeds have scores $3,21/2,35$. The first is optimal by the single edge constraint and positivity of the one-letter matrix as follows. Write the symmetrized first row of $7X$ as $(1,0,x,y,y,x,0)$. The edge at distances 2 and 3 gives $x+y\le1$. Averaging over translations and inversion preserves feasibility and score, so $1+2x+2y\le3$. At lengths two and three the one-edge projection upper bounds are $(7/2)3$ and $(7/2)10$. At length four the ordinary seed has score $\tau^4$. The alternate seed `4s` has score $231/2$ under the cap 33, meeting $(7/2)33$. At lengths five to seven the seeds have score $\tau^n$ even with caps $1,3,10,33,115$ and subsequently $\lfloor\tau^d\rfloor$. They therefore also work in the ordinary recursion. The upper bound at these lengths is Lovász's.

## All lengths from eight onward

Take the unscaled first-difference kernel $K$. A cylinder with $g$ edges containing zero, $h$ others and $d$ free positions has $s=g+h$ and total mass at most $\tau^d R(g,h,d)$. Set $R(0,0,d)=1$. Conditioning on the first position gives the recurrence
$$
 (s+d)R(g,h,d)=gR(g-1,h,d)+hrp^{s-1}
   +d\left(\frac{R(g,h,d-1)}{\tau}+(1-1/\tau)p^s\right)
$$
for $s>0$, omitting zero-coefficient terms. A fixed edge missing zero uses the worst edge sum $r$. Write $L=3.317667$, $H=3.317668$. The code uses $1/L$ for $1/\tau$, $1-1/H$ for the other free coefficient, $p_+=2H/7$ and $r_+=(H-1)/2$. Every substitution increases the bound.

Take $w_0=1$, $w_1=w_2=w_3=0.9$, $w_4=0.94$ and $w_d=0.997$ for $d\ge5$. Then $\tau^d w_d$ is no larger than the supplied cap. For $d\ge5$ use $0.003 L^5\ge1$. At $n=8$ the verifier evaluates the recurrence for all $g,h,d$ with $s>0$ and checks $R\le w_d$.

For the induction step $s+d\ge9$, a constrained position costs at most
$$
 A=\max\left(\begin{cases}1&s=1\\w_d&s>1\end{cases},\ r_+p_+^{s-1}\right).
$$
A free position, when present, costs at most $B=w_{d-1}/L+(1-1/H)p_+^s$. We need $sA+dB\le(s+d)w_d$. For $s\ge7$ both $r_+p_+^6$ and $1/L+(1-1/H)p_+^7$ are below 0.9. For $1\le s\le6$ check $9-s\le d\le\max(9-s,6)$. Thereafter $A,B,w_d$ are constant for that $s$, and $B<w_d$. This proves the claim for every larger length.

## Exact inputs through a positive fraction of the length

Assume $n\ge1440$. Supply the true $\alpha_d$ for every $27d\le20n$ and $\lfloor\tau^d\rfloor$ for the remaining proper dimensions. The preceding induction already covers the latter. We show the same kernel meets the exact caps using only explicit lower bounds on the smaller codes.

The [five-letter witness](disjoint-boxes/pair-five.txt) is the archived 367-word construction in base seven, one integer per word with leading zeroes restored. The [Polak–Schrijver bound](https://arxiv.org/abs/1808.07438) is also verified directly here by testing all 67,161 unordered pairs. Products with the one- and two-letter codes of [PairActual](disjoint-boxes/PairActual.lean) give
$$
 \alpha_d\ge L_d^*=367^{\lfloor d/5\rfloor}
    (1,3,10,30,100)_{d\bmod5}
 \ \ge\ \tfrac45 367^{d/5}.
$$

For $0\le d\le10$ the recurrence at $n=24$ already gives cylinder mass at most $L_d^*$. For $n\ge25$ a good fixed position inherits that bound. A bad one costs at most $r_+H^d p_+^{24-d}$. A free position costs at most $L_{d-1}^*+(H-1)H^{d-1}p_+^{25-d}$. Both are within the cap by the verifier, skipping the free case when $d=0$.

For $11\le d<720$ we have $s\ge d$. For $d\ge720$ in the supplied range we have $20\min(s,d)\ge7d$. Use (2) of the [main note](PAIR-CYLINDERS.md). The twentieth power of its ratio to $(4/5)367^{d/5}$ is at most
$$
 (29/20)^{20}\left(\frac{H^{20}p_+^e}{367^4}\right)^d
$$
with $e=20$ and $7$, respectively. The bases are bounded above by $1/2$ and $9895/10000$. The displayed quantity is below one already at $d=11$ and $d=720$ in the respective cases. This completes the all-length certificate for the claimed range. The cutoff 1440 is sufficient and was chosen for a short proof.
