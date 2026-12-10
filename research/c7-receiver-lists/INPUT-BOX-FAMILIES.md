# One encoder on a family of overlapping input boxes

In the open systematic step for $C_7$, a raw word $x\in\mathbb F_7^{53t}$ gets $33t$ check symbols. A check map is zero-error on a domain $U$ when every distinct pair in $U$ that is equal or cyclically adjacent at every raw coordinate has a pair of check words that differ by at least two around the cycle at some coordinate. A box is a Cartesian product of subsets of the seven input letters. A coordinate of a box is full when its subset is all seven letters. Different boxes may have different full coordinates, and their overlaps may be arbitrary.

* At every $t\ge1$, **any prescribed family of at most $7^t$ boxes with no full coordinates has a single zero-error encoder on its union**. In particular, this holds for families of binary input cubes.
* At every $t\ge2048$, **any prescribed family of at most $2^{\lfloor t/128\rfloor}$ boxes, each with at most $31t$ full coordinates, has a single zero-error encoder on its union**. At the first scale this allows 65,536 boxes. The check values of an input in several boxes are the same throughout the family.

The boxes can even arrive one at a time, with each choice depending on the check words already assigned. The encoder can answer each round with permanent values for every newly covered message. This rules out a contradiction forced solely by that many adaptive box queries. The global problem still requires one map on the entire input space. The construction extends the earlier restricted-domain argument to arbitrary overlaps and differing sets of full coordinates. [Earlier construction](https://github.com/lefttosolve2/open-math-agents/pull/241544#issuecomment-7566930582)

## Coloring the input and assigning output words

Any proper subset of the seven input letters lies in a six-vertex path, obtained by removing a missing letter from $C_7$. Color its vertices alternately with two colors. For a box with no full coordinates, use the resulting binary color vector. Two distinct near inputs in the same box have different vectors.

For a family of $M$ boxes, assign each input to the first box containing it and tag its color by that box's index. This gives a proper coloring of the whole domain with at most the sum of the per-box color counts. Inputs assigned to different boxes have different tags. Inject these colors into one independent code of check words. Any two near inputs with distinct colors then have separated checks, including on overlaps.

Let $A_n=367^{\lfloor n/5\rfloor}3^{n\bmod 5}$. This is the size of an explicit independent code on $n$ sites, obtained from the verified length-five code and the one-site triple $\{0,2,4\}$. Six copies of the length-five code and three triples give **65,972,075,856,968,763** check words on 33 sites. This is more than $7\cdot2^{53}$. Taking $t$ copies supplies the $7^t2^{53t}$ colors sufficient for the first result. [Length-five code](phase-patterns/seed367.json)

For the adaptive version, reserve disjoint groups of independent check words for rounds $1,\ldots,M$ before any box arrives. The color bound for one box is uniform over its shape. Upon receiving a box, use its round's group for the previously unseen messages in it, leaving all earlier answers fixed. Two near messages first seen in the same round have different colors. Messages first seen in different rounds use distinct independent check words. The argument applies after every round, whatever information the next choice uses.

## Boxes with full coordinates

Enlarge each box, if needed, to one with $u=31t$ full coordinates. To color the full part, take uniformly random translates of the independent code of size $A_u$ in $\mathbb F_7^u$. If $k=\lceil(2u+1)7^u/A_u\rceil$, the expected number of uncovered words is at most $7^u\exp(-k A_u/7^u)<1$. Some collection covers every word. Assign the color of its first covering translate. The number of colors is at most $(2u+2)7^u/A_u$. This standard translation argument is also used in the relation between strong-power coloring and Witsenhausen's rate. [Graph powers and coloring](https://www.cs.tau.ac.il/~nogaa/PDFS/witsen.pdf)

Color the other $22t$ positions by binary vectors. All the boxes together can be encoded once
$$
M(62t+2)2^{22t}7^{31t}\le A_{31t} A_{33t}.
$$
Set $\gamma=367^{1/5}$. We have $3<\gamma<7/2$ and $(6/7)^4>1/2$, so $A_n>\gamma^n/2$ for every $n$. It therefore suffices that
$$
4M(62t+2)\le E^t,\qquad E=\frac{\gamma^{64}}{2^{22}7^{31}}.
$$
Exact integer arithmetic gives $E>65/64$. Since $(129/128)^{128}>2$, the stipulated $M$ is at most $(129/128)^t$. The quotient of these two exponential bases is $130/129$. At $t=2048$ we have $(130/129)^t>4(62t+2)$. From that point on, $130/129$ is greater than the ratio of two successive linear factors. This proves the inequality at all permitted scales.

The exact replay checks the one-letter colorings, the length-five code, and all numerical comparisons. It also runs seven adaptive six-by-six queries on two raw coordinates. The first four rounds cover 36, 47, 48 and 49 messages, and the verifier checks all 196 near pairs on the full torus while preserving every previous answer. The large-scale cover follows from the expectation bound. [Verifier](disjoint-boxes/pair_mask_model.py) · [Exact output](disjoint-boxes/pair-mask-model-replay.json)
