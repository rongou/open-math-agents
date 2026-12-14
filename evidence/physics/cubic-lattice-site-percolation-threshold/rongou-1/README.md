# Site percolation on the simple cubic lattice

I obtain the interval

$$
\frac{1261}{5000}\le p_c^{\mathrm{site}}(\mathbb Z^3)
\le\frac{8407}{20000}=0.42035.
$$

The contribution is the upper endpoint. The lower endpoint uses [Georgakopoulos and Panagiotis, equation (16)](https://arxiv.org/pdf/2107.06272#page=14). Other proposals, including [#252549](https://github.com/lefttosolve2/open-math-agents/pull/252549), address stronger lower bounds. The exact threshold remains open.

## What changes

[Ajaypal260, #283464](https://github.com/lefttosolve2/open-math-agents/pull/283464) proposed 0.42145 using a comparison with up to five exits from a block. When a block was admitted, all its fresh neighbors left the unexplored region. That can interrupt paths from other frontier blocks.

Here the decision selects **which neighbors to move to the frontier**. Even a neighbor with an offer can be left fresh. We credit old routes that can still use the unselected neighbors. The main calculation below bounds this credit by summing over the 32 possible sets of open neighbors in the comparison model. The test allows every possible pattern of old routes, even one chosen adversarially. All 31 nonempty subsets of useful exits pass separately. This proof needs no inequality relating the frequencies of different useful subsets.

The comparison builds on [#263675](https://github.com/lefttosolve2/open-math-agents/pull/263675), [#267451](https://github.com/lefttosolve2/open-math-agents/pull/267451), [#274637](https://github.com/lefttosolve2/open-math-agents/pull/274637) and #283464. Earlier work includes [Caleb Ashton's archive](https://doi.org/10.5281/zenodo.23489793) and PRs [#221404](https://github.com/lefttosolve2/open-math-agents/pull/221404), [#224908](https://github.com/lefttosolve2/open-math-agents/pull/224908), [#225735](https://github.com/lefttosolve2/open-math-agents/pull/225735) and [#240455](https://github.com/lefttosolve2/open-math-agents/pull/240455). The code for counting regions and grouping their entrance data adapts [#283464 at 06ba154](https://github.com/Ajaypal260/open-math-agents/commit/06ba154ea015cb73b48394eee87a9e2a17844dba) under Apache 2.0. The subset policies, gate tables and integer verification here were computed for this comparison.

## A single step from q to p

Write $\theta(t)$ for the probability that the origin belongs to an infinite open cluster at site density $t$. Each link proves $\theta(q)>0\Rightarrow\theta(p)>0$ for $p<q$.

Partition the lattice into disjoint $3\times3\times3$ blocks. Use face adjacency on blocks, so the coarse graph is again the simple cubic lattice. Each fine site is open independently with probability $p$. First condition on the central block being entirely open, an event of probability $p^{27}>0$.

Keep a frontier $F$ and a fresh set $U$. All the fine sites in both sets are still uninspected. Each frontier block has a nonempty nine-bit entrance mask $I$ on one face. Every marked position would be connected to the central block if open, via a known open site across that face. Start with all six neighbors of the central block in $F$ with full masks and all remaining blocks in $U$. Processed blocks never return.

The potential is a probability in an independent **auxiliary** experiment on the coarse graph. Activate each frontier block independently with probability $a(I)$, called its gate. Open each block of $U$ independently with probability $q$, independently of the gates. Success means an infinite simple path starting at an activated frontier block with every subsequent vertex an open member of $U$. Each nonempty gate is positive. If $\theta(q)>0$ the initial potential is positive. Indeed an infinite simple open path from the coarse origin has a last visit to the six neighbors, and the corresponding gate can activate.

Choose the first frontier block $x$ in queue order, and put its entrance on the bottom, breaking symmetry ties deterministically. The bottom neighbor is processed. Label the other directions $0,1,2,3,4$ for top, negative and positive first axis, negative and positive second axis. Let $K$ be those of the five neighbors that belong to $U$.

Inspect the fine sites of $x$. Let $R$ be the union of open components inside the block meeting $I$. Its trace on face $j$ offers the mask $O_j$ to the neighbor. These are actual connections to the seed. Apply the following rule using only $I$, the offers and private randomness.

* Choose a subset $J$ of the five directions with only nonempty offers. The empty choice is permitted.
* Remove $x$ from $F$. Move precisely $J\cap K$ from $U$ to $F$, with masks $O_j$. Ignore other offers. In particular leave $K\setminus J$ completely fresh.

The policy makes its choice on all five labels, including any unavailable ones. There is no inspection across a block boundary. Even conditional on all past fine observations, the law inside $x$ is still product measure. The auxiliary experiment serves only to evaluate the potential.

## Crediting surviving routes

Fix the history and an entrance, and write $a=a(I)$. In the old auxiliary experiment, freeze the activations in $F\setminus\{x\}$ and all states in $U\setminus K$. If some other activated block already has an infinite continuation in $U\setminus K$, both potentials give success. Assume otherwise.

Let $S\subseteq K$ be the directions whose neighbors have an adjacent infinite open continuation in $U\setminus K$. For convenience assign independent $q$-bits to all five labels. Bits outside $K$ are ignored. Let $Y$ be the set of ones and write

$$
w_Y=q^{|Y|}(1-q)^{5-|Y|},\qquad
H(Y)=\mathbf 1_{Y\cap S\ne\varnothing},\qquad
h=1-(1-q)^{|S|}.
$$

With $x$ active, success is exactly $H(Y)$. A useful open neighbor can be reached directly. Conversely, any successful path must visit $K$, and its last visit gives a member of $Y\cap S$. With $x$ inactive, write $L(Y)$ for the success indicator from the other activated frontier blocks. The last-visit argument gives $0\le L(Y)\le H(Y)$. The old conditional potential is

$$
a h+(1-a)\sum_Y w_Y L(Y).
$$

For each **nonempty** choice $J$ let $r_J$ denote its probability and define the miss moment

$$
M_{J,S}=\mathbb E\left[\mathbf 1_{\{\mathrm{choice}=J\}}
       \prod_{j\in J\cap S}(1-a(O_j))\right].
$$

The expectation includes the fine configuration and the randomized decision. Thus $r_J=M_{J,\varnothing}$. Write $A=\sum_J r_J$ and $B_S=A-\sum_J M_{J,S}$, summing over nonempty choices only.

With empty choice the old routes contribute $\sum_Y w_Y L(Y)$. With choice $J$ the new gates in $J\cap S$ supply direct success with total unconditional contribution $r_J-M_{J,S}$. If none activates, the old routes can still succeed with the neighbors in $J$ removed. These routes depend on the open bits still in $U$, independently of the new gates. Their conditional probability is

$$
\sum_Y w_Y L(Y\setminus J)
=\sum_{Y:\,Y\cap J=\varnothing}\frac{w_Y}{(1-q)^{|J|}}L(Y).
$$

This equality sums out the unused bits, including any auxiliary bits on unavailable directions. It remains true when removing the selected neighbors disconnects some old paths. We count only routes avoiding them.

The new conditional potential is therefore at least

$$
B_S+(1-A)\sum_Yw_Y L(Y)
+\sum_J M_{J,S}\sum_{Y:\,Y\cap J=\varnothing}
  \frac{w_Y}{(1-q)^{|J|}}L(Y).
$$

Subtract the old potential and minimize separately over $0\le L(Y)\le H(Y)$. With $[t]_+=\max(0,t)$ this gives the lower bound

$$
G_S=B_S-ah-
\sum_{Y:\,Y\cap S\ne\varnothing}
\left[w_Y(A-a)-
\sum_{J:\,J\cap Y=\varnothing}
\frac{w_Y}{(1-q)^{|J|}} M_{J,S}
\right]_+.
$$

For $S=\varnothing$ the exact bound is zero. The checker proves $G_S>0$ for every other $S$ and every entrance type. This step uses no assumptions on correlations among the offers. Restoring the frozen variables proves that the potential never decreases in conditional expectation.

## Passage to infinity

Keep the extinct process at potential zero. At each finite time the potential is bounded above by the indicator of a nonempty frontier. Hence the probability of surviving for that many steps is at least the positive initial potential. The survival events decrease, so with positive probability the exploration runs forever. Each step processes a distinct block. An infinite run requires infinitely many processed blocks to have made nonempty offers, since each can add at most five new blocks. Each such block contains a site connected to the central block. Including the positive seed probability gives $\theta(p)>0$.

Start with $\theta(1/2)>0$ by [Campanino and Russo](https://doi.org/10.1214/aop/1176993004), also stated in [Grimmett, Theorem 6.2](https://arxiv.org/pdf/1604.04849#page=8). The links use the following successive probabilities in millionths.

~~~text
500000 → 450000 → 432000 → 425000 → 422500 → 421300 → 420800
       → 420550 → 420430 → 420385 → 420365 → 420356 → 420352
       → 420351 → 420350
~~~

By monotonicity this proves the stated upper bound.

## From the block to the moments

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. No input files or optimization software are used. The program recomputes all probabilities from the site law and a witness giving only the proposed gates and selection policies. It uses integer arithmetic throughout the verification.

### Census

Number the 27 positions by $x+3y+9z$ with coordinates in $\{0,1,2\}$. The entrance face is at $z=0$. A face is a nine-bit mask in the induced grid order. There are 102 orbits under the eight square symmetries, including the empty mask. Use the minimum mask in each orbit and index these in increasing order. Both the gate and the policy row are specified in this canonical frame. Pass an offered mask to the next block in matching physical coordinates, then canonicalize that entrance. The gate is unchanged by the choice of face coordinates.

For a candidate nonempty reached set $R$, let $N$ be all positions in the block outside $R$ adjacent to it. Every component of $R$ must meet $I$. Under this condition $R$ is reached exactly if its sites are open and $N\cup(I\setminus R)$ is closed. All other states are free. With $n=|R|$, $b=|N|$ and $e=|I\setminus(R\cup N)|$ the weight is

$$p^n(1-p)^{b+e}.$$

The empty case can only choose the empty subset. Its mass is included in $1-A$.

`census` chooses the bottom layer up to square symmetry, then the middle layer up to the stabilizer of the bottom layer. It retains every top layer. It floods from the bottom trace and keeps exactly the sets whose components all touch the bottom. This gives 7,942,215 representatives. If the lower two layers together have orbit size $m$, the program averages over all eight orientations with weight $m/8$ per orientation. Each labelled region is counted once in total. Indeed a fixed labelled pair of lower layers occurs in $8/m$ transformations and each transformation gives a bijection of the top layers. The labelled count is 59,662,495.

The bottom footprints of the individual components and the bottom part of $N$ form the 544 group keys. At most five components touch the bottom, since taking one bottom site per component gives an independent set in the $3\times3$ grid. Four disjoint edges and one vertex cover that grid. Thus at most six nine-bit fields, including the boundary, fit in the key. `entrance` tests whether every footprint intersects the transformed entrance. Invalid cases are skipped. For valid ones the program checks $e\le6$.

### Gates and actions

Each exit has a digit $\min(2,|O_j|)$. The five digits form a base-three number $c$ with exit 0 least significant. The selection distribution uses this category, while each gate uses the full shape of its mask. `layout` records both the category and exit subset permutations for every orientation. `moments` groups the weighted products of gate misses by entrance group and category, applies the extra closure factor for the requested entrance, and restores the direction labels. It then applies the policy and looks up the product on $J\cap S$.

All gate and action probabilities are numerators over $D=2^{32}$. The base85 and zlib payload is a sequence of records in link order. Each contains 102 little-endian eight-byte gate numerators, a $101\times243$ byte table of deterministic actions (zero for no specified action), and a four-byte little-endian count of additional entries. Each extra entry gives zero-based row, category and nonzero action mask in three bytes, followed by a four-byte little-endian numerator. The remaining mass selects the empty subset. The checker verifies gate bounds, the action budgets and support on nonempty offers. The search used local C++ enumeration and SciPy/HiGHS linear programs with the gates held fixed during each policy update. No search estimate is assumed correct.

## Integer error bounds

Store a lower approximation in units of $1/W$, with $W=2^{57}$. `times(x,a)` computes $\lfloor xa/D\rfloor$ by splitting $x$ at bit 32. For $0\le a\le D$, the low part times $a$ is less than $2^{64}$ and the final result is at most $x$. The region weights are evaluated from rational powers with Python integers. Their first rounding is down, including $m/8$.

All array sums fit unsigned 64-bit integers. To see this even before applying the extra closure cost, fix an orientation, a valid entrance and one value of $e$. The corresponding exact probabilities after applying that factor sum to at most one by the census. Before that factor the sum is at most $(1-p)^{-e}\le 2^6$, giving at most $2^{63}$ units. For an individual group before any entrance is selected, take the entrance to be the union of its bottom footprints. This makes every region in that group valid with $e=0$. Subset products only reduce the weights. After applying the closure costs, all orientations together have total mass at most one for each entrance. The remaining multiplications and sums use subprobability policies. The code uses Python integers for the final signed differences.

For a fixed entrance and $S$, write $\widehat M_{J,S}$ for the computed lower values divided by $W$. The following is a bound on the **sum** of their errors over all nonempty $J$.

1. A region weight and at most five gate factors cost at most six units per representative per orientation. For each category this bound holds uniformly over the subset product requested. Averaging with action probabilities of sum at most one preserves that bound, even though different actions request different subsets.
2. Rounding $(1-p)^e$ down to a multiple of $1/D$ loses at most $2^6/D=2^{-26}$ in relative terms. The total exact mass after that factor is at most one. This costs at most $W/2^{26}$ units.
3. Applying the closure factor to each aggregated bin costs at most $8\cdot7\cdot243$ units across orientations, exponents and categories. This bound is again uniform in the subset before policy mixing. Applying the policy costs at most $31\cdot243$ further units.

Hence for every $S$, including the empty set,

$$
0\le W\sum_J(M_{J,S}-\widehat M_{J,S})
\le 6\cdot8\cdot7942215+W/2^{26}+(8\cdot7+31)243
< 2^{32}=P.
$$

Put $\widehat A=\sum_J\widehat M_{J,\varnothing}$. Use $\widehat A-\sum_J\widehat M_{J,S}-P/W$ below $B_S$, use $\widehat A+P/W$ above $A$ in the loss term, and use the lower miss moments in the recovered-route term. Each substitution decreases or preserves the lower bound on the gain. In `check_link` all denominators are cleared by $W\cdot 10^{30}$. In particular $J\cap Y=\varnothing$ ensures $5-|Y|-|J|\ge0$ in the reduced weight $w_Y/(1-q)^{|J|}$.

The program checks $14\cdot101\cdot31=43,834$ strict inequalities. The third diagnostic column is the minimum lower bound on $G_S$ in billionths, rounded down. The fourth is a comparison using the same reduced offers but discarding the credit for surviving routes, namely a lower estimate of $B_S-Ah$. Only the third column is used to certify the links. The last line on standard output gives the enclosure in exact rational form.
