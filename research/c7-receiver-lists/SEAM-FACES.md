# Exceptional linear changes on many binary faces of the seven-cycle

Here is a limitation of the [direction count](COLLISION-DIRECTIONS.md). Take $m=53t$ raw letters and $33t$ check letters for a positive integer $t$. Two words are near when all differences lie in $\{0,\pm1\}$ modulo seven. Call the edge between 6 and 0 the seam. A binary face chooses a pair of adjacent letters independently at every raw position. Count how many of its chosen edges are the seam.

**Construction.** There exists one encoder $F$ and a space of linear perturbations $A$ of dimension $53t\lfloor t/4\rfloor$ over $\mathbb F_7$ such that **every** $F(x)+Ax$ in the family avoids collisions on **every** face with at most $\lfloor t/10\rfloor$ seams. Each of these encoders nevertheless has a collision using at most $2\lceil t/4\rceil$ seams. One may rotate the chosen seam separately on each coordinate before constructing the encoder.

In particular there are at least $7^{53t\lfloor t/4\rfloor}$ exceptional choices passing these local tests simultaneously. On even one prescribed full face, Section 2 of the direction count bounds the fraction of successful perturbations for any $F$ by $2^{-(53t)^2/1024}$ for $t\ge20$, using $m=53t$ there. The two facts are compatible. A very small fraction can contain a large linear space.

## The first 32t checks

Record the parity of each letter in its representative from 0 through 6. Pack these $53t$ bits into $16t$ decimal digits since $2^{53}<10^{16}$. Encode each digit by the corresponding pair in this list.

```
00 12 24 26 32 44 46 51 63 65
```

Different pairs on this list are non-near. Hence two inputs that differ in any parity bit have separated check words. For a near pair with the same parity vector, all changes are between 0 and 6.

## Detecting a few changes across the seam

Put $s=\lfloor t/10\rfloor$ and $r=\lceil 3t/4\rceil$. Choose an $r$-by-$53t$ matrix $H$ over $\mathbb F_3$ whose kernel contains no nonzero vector of weight at most $s$. Such a matrix exists. The number of vectors of those weights including zero satisfies

$$
\sum_{j=0}^s {53t\choose j} 2^j
\le 1024^s(1+2/1024)^{53t}
\le [2(513/512)^{53}]^t < 3^r .
$$

The last step uses $[2(513/512)^{53}]^4<27$. Each fixed nonzero vector maps to zero with probability $3^{-r}$ for a uniform matrix, so the union bound suffices.

Encode $H(\mathbf 1_{x_i=6})_i$ coordinatewise into $\{0,2,4\}$ on the next $r$ checks. For two distinct near inputs with the same parity vector and at most $s$ changed positions, the difference of the indicator vectors has between one and $s$ nonzero entries. These checks separate them. This covers all pairs in each claimed face. It also separates every distinct near pair changing at most $s$ raw letters regardless of location.

Set the last $t-r=\lfloor t/4\rfloor$ checks to zero. They may be replaced by arbitrary functions, in particular by the rows of an arbitrary linear map into those positions. The space of those linear maps has the dimension claimed above.

## Where the construction must fail

This part works for **any** encoder whose first $32t$ checks are functions of the parity vector. Restrict all raw letters to $\{0,6\}$. All the parity checks are constant. Consider just the words with $a=\lceil t/4\rceil$ occurrences of 6 and zeros elsewhere. They are pairwise near and there are

$$
{53t\choose a}\ge(53t/a)^a\ge212^{t/4}>(7/2)^t
$$

of them. The first bound follows by writing the binomial coefficient as a product of $a$ ratios. For the second, $x\log(53t/x)$ increases on $[t/4,t]$. The last bound uses $212>(7/2)^4$.

Each remaining check word has $2^t$ possible received words on adding zero or one independently to each coordinate. In an alphabet of size $7^t$ two of these sets must overlap. The corresponding labels give a collision with at most $2a$ changed raw positions. It lies in a face with just those positions crossing the seam, using the edge from 0 to 1 or from 5 to 6 at any unchanged position. This proves failure even after arbitrary changes to the final $t$ checks.

## A fully specified example

At $t=20$ take 1,060 ternary columns consisting of a leading one and the 14 base-three digits of the indices 0 through 1,059. No two are proportional. The first three sum to zero. With the last five checks set to zero, the all-zero message and the message beginning with three sixes and otherwise zero have identical checks. All faces with at most two seams pass. A face with three seams fails.

[Replay source](disjoint-boxes/seam_faces.py) · [Exact output](disjoint-boxes/seam-faces-replay.json)

```sh
python3 -I disjoint-boxes/seam_faces.py | diff - disjoint-boxes/seam-faces-replay.json
```

This is a written construction with an exact replay. It does not settle the [unrestricted problem](https://lefttosolve.com/p/itp-shannon-capacity-c7.R2.H1).
