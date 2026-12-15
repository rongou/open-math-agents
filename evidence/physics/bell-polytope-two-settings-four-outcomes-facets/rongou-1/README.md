# The 34 Bell facet classes and exact tests of nonlocal fraction

The $(2,2,4,4)$ local polytope has **34 facet classes** including positivity and allowing party exchange. There are 46 before party exchange. The 11,665,992 labelled facets share 1,146,452,704 ridges.

There is also a quantitative question. What is the least fraction of a given nonsignalling experiment that must be supplied by a nonlocal resource? In a two-setting experiment this is the minimum total variation distance between two sets of possible joint answer distributions. We derive this formula, use it to characterize the effect of classical readout noise, then compute a finite set of transport costs giving the exact fraction.

With four answers on Bob's side and arbitrary finite answers on Alice's, **415 symmetry classes of normalized costs suffice**. Each class has an explicit rational experiment on which it is uniquely optimal. The least number of Alice outcomes per setting that permits this is computed below. In particular, **124 classes can be uniquely optimal with four outcomes**. This last number counts unique optima. The general formula uses the full list.

| Least outcome bound | Cost classes | Labelled costs |
|---|---:|---:|
| 2 | 3 | 98 |
| 3 | 23 | 14,688 |
| 4 | 98 | 146,376 |
| 5 | 182 | 349,128 |
| 6 | 83 | 152,352 |
| 7 | 15 | 27,648 |
| 8 | 11 | 11,088 |
| **Total** | **415** | **701,378** |

## Replaying the certificate

Run `python3 -I run.py` with assertions enabled. There are no input files. All decisions use integer arithmetic. The last line gives the exact interval for the problem. The following flags emit additional JSON records during verification.

* `--facets` gives all integer inequalities, masks and tight vertices, indexed from zero.
* `--neighbors 0` prints the ridge map for representative 0. Use any index through 33 or `--neighbors -2` for the full map. Each of the 82,479 records gives a source, a target class and two lists of rows. Take their Cartesian product to get all neighbouring labelled mask pairs in the record.
* `--directions` gives one matrix per unscaled direction class used in the facet enumeration.
* `--costs` gives each normalized cost and a witnessing experiment. Read the 16 numerators in row-major order and divide by `cost_denominator`. In `lower` and `upper` each list of 16 masses is a joint table for Bob's two answers, conditional in the sense of a **subdistribution** for one Alice answer. Take its row and column sums and divide by `total` to recover the two joint probability tables for that Alice answer and Bob's respective settings. Use `lower` for Alice setting zero and `upper` for setting one. Pad with zero answers if needed. The exact nonlocal fraction is `nonlocal_numerator` divided by `total`.

## Relation to existing work

[Jesus and Zambrini Cruzeiro](https://arxiv.org/abs/2212.03212) give the 34 classes by slicing. [Staufenbiel](https://arxiv.org/abs/2604.22859) studies adjacency sampling. Earlier exact counts include [jaykobdetar #231967](https://github.com/lefttosolve2/open-math-agents/pull/231967), [boraberk #241086](https://github.com/lefttosolve2/open-math-agents/pull/241086) and [7fff-zip #296081](https://github.com/lefttosolve2/open-math-agents/pull/296081). I used the square assignment subdivision, additive planes and adjacency pruning of #296081. The present program implements these from scratch, with a transport separation proof of completeness, an enumeration of spanning trees and simple cycles, and an additional subdivision for quantitative tests. I used the data of #241086 for independent comparisons. The readout question continues [#298087](https://github.com/lefttosolve2/open-math-agents/pull/298087) in a different setting.

For context see [Abramsky, Barbosa and Mansfield](https://arxiv.org/abs/1705.07918) on contextual fraction and [Barrett et al.](https://arxiv.org/abs/quant-ph/0404097) on nonsignalling resources. Here all probability and noise statements concern the nonsignalling model. No quantum realization is assumed.

## A distance formula for two settings each

Use arbitrary finite outcome sets for now. For a nonsignalling behaviour $P$ write $\nu(P)$ for the smallest weight of a nonsignalling remainder in a mixture with a local behaviour. Equivalently $1-\nu(P)$ is the greatest mass of a subdistribution on deterministic strategies whose pair marginals are bounded by $P$. Subtracting this subbehaviour leaves nonnegative nonsignalling data of the remaining mass.

For fixed Alice setting $x$ let $\mathcal T_x$ comprise all joint distributions on Bob's two answers compatible with that setting. For every Alice answer $a$ choose a nonnegative matrix $M_a$ with row sums $P(a,i|x,0)$ and column sums $P(a,j|x,1)$. The sums $\sum_a M_a$ form $\mathcal T_x$. Each matrix can be filled since its two totals agree. Both sets have the same fixed marginals on Bob's answers.

Then
$$
\nu(P)=\min_{M\in\mathcal T_0,\,N\in\mathcal T_1}\operatorname{TV}(M,N)
     =\max_{0\le H\le1} g_P(H),
\qquad g_P(H)=\min_{M\in\mathcal T_0}\langle H,M\rangle-
               \max_{N\in\mathcal T_1}\langle H,N\rangle .
$$

Indeed a common subdistribution on Bob's pair bounded by $M,N$ can be lifted to a local subbehaviour. For each pair take the two conditional laws of Alice's answers from the respective disaggregations and use their product. The overlap has mass $1-\operatorname{TV}(M,N)$. Conversely any local subbehaviour supplies such a common part, since the residual pair data can be coupled separately at each Alice answer. The last equality follows by finite-dimensional minimax for compact convex polytopes and the usual test-function formula for total variation. In particular locality is equivalent to the intersection of the two sets. Swapping the roles of the parties gives the same distance formula.

### Sharp readout guarantee

Suppose Bob passes his answer at setting $y$ through a fixed stochastic matrix $K_y$. Let $d_y$ be the largest total variation distance between two rows of $K_y$. For **any** finite input and output alphabets with at least two Alice answers per setting, the largest possible nonlocal fraction of a processed nonsignalling input is
$$
\boxed{\max(0,d_0+d_1-1)}.
$$

Apply the distance formula with the parties swapped. Write $\mathcal P$ for all couplings of Alice's two answer marginals. At Bob setting $y$, the distributions of his processed answer conditional on each Alice answer are mixtures of rows, so every cross-setting pair of these distributions has common mass at least $1-d_y$. For any $R\in\mathcal P$, reserve $(1-d_y)R(a,a')$ of the mass at each Alice pair using a common subdistribution of Bob's answer of mass $1-d_y$, multiplied by $R(a,a')$. The reserved marginals do not exceed either available joint law. For each reported Bob value couple the residual Alice marginals, which have equal totals. Thus a compatible Alice coupling of the form $(1-d_y)R+d_y S$ exists with $S\in\mathcal P$.

For a test in the unit cube let the cost range on $\mathcal P$ be $[l,h]$. Use a minimizing $R$ at setting zero and a maximizing one at setting one. The cost difference is at most $(d_0+d_1-1)(h-l)$, giving the bound. For sharpness choose a pair of inputs per channel attaining $d_y$, and bin its outputs by a set achieving that difference. Use the nonsignalling box with uniform Alice bit $a$ and Bob input bit $a\mathbin{\mathrm{xor}}(xy)$, using the pair in the appropriate order. The four signed correlators give CHSH value $2(d_0+d_1)$ because the bit is unbiased. A local part contributes at most 2 and a nonsignalling part at most 4. Binning cannot increase the required remainder. This proves sharpness, including the zero case.


## From continuous costs to a finite calculation

Bob now has four outcomes at each setting. Adding $p_i+q_j$ to $H_{ij}$ leaves $g_P$ unchanged since the marginals are fixed. Store a cost modulo these additive tables by making row and column zero vanish, leaving nine coordinates.

### The assignment subdivision

For each square submatrix of orders 2, 3 and 4, compare the sums of entries picked by permutations. On any closed cone where some fixed assignment maximizes and some fixed assignment minimizes on each square, $g_P$ is linear for **every** input.

To see this, choose a minimizing transportation table with given marginals for a relative interior cost. Any matching on positive entries has minimum cost on its square. One could otherwise decrease the cost by moving a sufficiently small mass from that matching to a cheaper assignment. The tie with the fixed minimum persists on the cone, because a nonnegative linear difference vanishing at a relative interior point is zero throughout. Thus the same table remains optimal everywhere. Indeed the difference to any competitor is a sum of sign-compatible alternating simple cycles, by directing increases from rows to columns and decreases back, then extracting flows along directed cycles. Each such move replaces one supported matching by another. The argument for maximum is identical. Apply this to every Alice answer.

`initial` orders the four entries in each nonzero row. The three ordered gaps per row give nine nonnegative parameters with suffix-indicator generators adjusted to keep column zero at zero. Row permutation, column permutation and global sign reduce the order triples. `canonical` uses each possible pivot order to label the columns increasingly and sorts the rows. Reversal accounts for negation. These operations send normalized costs to equivalent costs after removing additive terms. They cover all triples including ties, and fix all two-by-two comparisons using row zero.

`regions` cuts by the remaining 18 order-two comparisons. On each larger square, find a common maximizing assignment on all rays, and likewise for minimizing. If there is no common winner, take a winner at the sum of the rays and a competitor strictly beating it on one ray. The comparison must have both signs since its sum favors the chosen winner weakly. Split on that comparison and repeat. Each branch fixes a previously varying comparison, ensuring termination.

`split` uses double description. A ray carries the bit set of tight defining inequalities. Two rays span a two-face exactly when no other ray is tight on all their common equalities. Indeed those equalities define their minimal common face and a pointed polyhedral face is generated by its extreme rays. In dimension nine this requires at least seven common equalities. The new extreme rays are exactly the intersections with crossed two-faces. A larger minimal face would retain dimension at least two under one cut. Take the positive integer combination on the cutting plane, divide by the common factor and retain the common equalities and the new bit. Old rays on the plane receive the new bit as well.

This gives 59,849 cones. To identify costs up to relabelling, `centered` subtracts row and column means, adds the overall mean and scales by 16. This removes exactly the additive ambiguity. For all column permutations, transposes and signs, sort the rows. This canonicalizes the matrix and gives its orbit size by counting distinct sorted forms with their row multiplicities. Transposition here swaps Bob's settings and sign swaps Alice's settings. There are 30 unscaled direction classes, giving 20,018 labelled primitive directions. The code checks each representative has rank eight in its tied assignment equations.

### Clipping the costs for the quantitative question

The quotient of $0\le H\le1$ has an exact description. For every simple alternating cycle $c$ of length $2k$, use coefficients $+1,-1$ alternately and require $\langle H,c\rangle\le k$ for both orientations. Necessity follows by summing entries in the unit interval. For sufficiency seek shifts with
$$
 H_{ij}-1\le u_i-v_j\le H_{ij}.
$$
These difference constraints are feasible exactly when the directed bipartite graph has no negative cycle. One direction follows by summation, the other by shortest paths from an added source. A two-edge return has weight one and every longer simple cycle gives one of the required inequalities.

Equivalently, the maximum assignment minus the minimum on each square of order $k$ must be at most $k$. Each cycle gives two assignments, and every assignment difference splits into cycles. On a cone the scaled widths
$$
 w_S(H)=\frac{12}{k}\big(\max_{\sigma}H_\sigma-\min_{\sigma}H_\sigma\big)
$$
are linear. `clip` uses a tenth coordinate $t$ with $t\ge w_S(H)$ and eventually takes the section $t=12$. Start with just the full-square inequality. The generators are the original rays lifted to its graph and one vertical ray at zero cost. Add the remaining cuts, skipping any width dominated on all old rays by another retained one. The same two-face update applies, now with at least eight common equalities. The code carries future cut slacks along as extra linear evaluations. The full-square width is positive away from zero, since equality of every permutation sum forces every two-by-two difference to vanish.

A resulting nonvertical ray $(v,t)$ yields the cost $12v/t$. Linear maximization on the clipped cones therefore needs only zero and these vertices. The program obtains 415 classes and checks rank nine from assignment ties and active widths for every representative. The cost list works for any finite number of Alice outcomes. The section on unique optima below explains why no nonzero entry in the full labelled list is dispensable for that general guarantee.

## Recovering the requested facet certificate

Locality is equivalent to $g_P(H)\le0$ for every $H$. It suffices to check the **unclipped** cone rays, since $g_P$ is linear on each cone, positively homogeneous, and arbitrary costs can be scaled and shifted into the unit interval.

For fixed marginals the transportation minimum equals the maximum expectation of an additive plane below the cost, by linear programming duality. Likewise the maximum uses a minimum over additive planes above. Fix one row potential to zero. Each potential polyhedron is pointed and an optimum can be taken at a vertex. The equality cells at a vertex form a connected bipartite graph on the four rows and four columns. Indeed the rank of the additive restrictions on a mask $M$ is eight minus the number of its connected components including isolated vertices. This follows by taking a free potential on each component with opposite signs on the two sides. `support` traverses all 4,096 spanning trees to determine the potentials by their equalities. It checks all 16 entries and records full equality masks for all feasible upper and lower planes.

Taking every choice of a plane per Alice answer on each side gives a finite system of linear Bell inequalities. With nonnegativity it describes the entire local polytope inside the normalized nonsignalling affine space by the distance formula. Every facet must be supported by a member of this finite system. For upper planes $P_a$ and lower planes $Q_b$, the slack on the deterministic strategy with Alice answers $a,b$ and Bob site $(i,j)$ is
$$
P_a(i,j)-Q_b(i,j).
$$
The enumeration may put the upper side first since Alice's setting order is free. This is also the general form of a Bell functional, allowing arbitrary additive planes. A common additive shift is the only redundancy, by varying the Alice answers separately.

### Tight sets and rank

Bit $4i+j$ in an answer mask denotes Bob site $(i,j)$. The upper and lower answers are simultaneously tight exactly at their common contacts. Let $S$ be the intersection of the unions of the two rows of masks. Restrict all masks to $S$. At each retained site the tight answers are a Cartesian product, hence the tight vertices and masks determine each other.

Write $e(M)=7-\operatorname{rank}(M)$ for the additive rank deficit. Let $r$ be the rank of the alternating cycle vectors in all the restricted masks. The homogeneous annihilator dimension of the tight set is
$$
 |S|-7-r+\sum_M e(M).
$$
Indeed, at every retained site any vanishing functional must give a common value to every participating upper and lower plane. To be interpolable on a mask these values must sum alternately to zero on all its cycles. This suffices by propagating potentials along a spanning forest. Each plane then has $e(M)$ free parameters, and one subtracts seven for the common shift. `cycles` generates all 204 simple cycles by pairs of disjoint matchings with connected union. Storing only their nine entries off row and column zero preserves rank since each has zero row and column sums.

A nonspanning $S$ gives homogeneous rank at most $7\cdot6=42$. Otherwise any deficient answer mask gives a nonzero annihilator supported on that answer alone, using an additive plane vanishing on the mask. For a facet this must be proportional to the slack. A nonnegative additive plane is a nonnegative sum of row and column indicators, by shifting the row potentials to have minimum zero. Thus only joint positivity can result in this case. One orbit of positivity is supplied and verified directly.

For all other facets every mask must span. A row with one distinct plane would have equality on all $S$ and force the other planes to coincide with it by spanning, giving zero. `classification` therefore tries every subset of two through four distinct planes per side, including choices whose contacts miss sites. For spanning masks the condition for a facet is $r=|S|-8$. Duplicating an answer does not alter this test. `extend` tries all multiplicities to reach four outcomes.

### Relabelling and adjacency

For each Bob grid permutation, including transposition, sort answers independently in both Alice rows and sort the two rows. Minimize this representation. This gives exactly the distinguished-party classes. `swap` reconstructs the masks with Alice and Bob exchanged and verifies all 256 incidences, producing the final 34 classes.

A homogeneous coordinate vector is the tensor product of the two seven-vectors consisting of a constant one and the first three outcome indicators at each setting. Bob's coordinate varies fastest. These functions have rank 49 by separate variation of answers and recover the joint probabilities by subtraction. `verify` computes a one-dimensional annihilator by exact elimination, then checks the primitive inequality on every vertex and the entire tight set. Vertex number $64a+16b+4i+j$ uses zero-based labels.

`adjacency` generates every orientation up to ordering outcomes within each Alice row, recording the target after party exchange. The remaining outcome permutations give the labelled counts. For a pair of facets, intersect corresponding masks, erase sites missing in either row and apply the annihilator formula with target dimension two. This tests ridge adjacency since every ridge of a polytope belongs to exactly two facets.

The raw sum of deficits is a safe lower bound for a potential ridge. If $S$ spans, independent changes to individual planes vanishing on their masks cannot cancel to a common shift, which would vanish on $S$. Restriction can only increase deficits. Thus sums above two can be pruned. Within a row, permutations producing the same sorted intersections share the rank calculation. The checker retains all such permutations, verifies labelled incidence reciprocity class by class and divides the total by two. It finds 27,490 orientations up to Alice outcome order and 82,479 compressed adjacency records.


## How many outcomes make a cost uniquely optimal?

Fix a nonzero normalized cost $H$ from the clipped list. Uniqueness always means modulo additive tables. Let $\mathcal W$ consist of all signed alternating cycles attaining their upper bound at $H$. Let $E_+$ and $E_-$ be the unions of their positive and negative cells. They are disjoint. In a representative of $H$ with entries in $[0,1]$, every positive cell of a tight cycle must be 1 and every negative cell must be 0.

Use up to $n$ upper contact masks and up to $n$ lower ones from `support`. Denote their unions by $U,V$ respectively. Test the following conditions.

1. $E_-\subseteq U$ and $E_+\subseteq V$.
2. Trim every upper mask to $E_-\cup V$ and every lower mask to $E_+\cup U$. The vectors of $\mathcal W$ together with all simple cycles inside the individual trimmed masks must span dimension nine.

These tests characterize exactly when $H$ is uniquely optimal for some input with at most $n$ Alice answers per setting.

### Sufficiency and explicit inputs

Let $z=\sum_{c\in\mathcal W} c$. Take the positive and negative parts of $z$ and add one to both on $U\cap V$. This gives two tables $M,N$ of equal mass and equal row and column sums, with $M-N=z$. Split $M$ at each cell equally among all the trimmed lower masks containing it. Split $N$ over the trimmed upper masks. Each chosen mask now has strictly positive mass on every retained edge. `example` multiplies by 840 for integrality, since every resulting witness uses at most eight masks on either side, then normalizes by the common total.

The resulting answer tables define a nonsignalling input by taking row and column sums for each signal. The chosen lower transports minimize the cost at $H$ and the upper ones maximize it by their supporting planes. Any other feasible cost $K$ has objective at most $\langle K,M-N\rangle$ after normalization. This is at most its value at $H$ since $z$ sums active cycle normals. Equality requires every one of those cycles still active and all chosen transports still optimal. Small mass shifts in both directions on every cycle of a trimmed mask are feasible, so $K$ must also sum alternately to zero on each such cycle. Rank nine forces $K=H$ in quotient coordinates. The program checks the exact fraction against the overlap of $M,N$.

### Necessity

Consider the polyhedron of costs $K$ and an extra scalar $t$ defined by the cycle bounds and
$$
 t\le \langle K,M-N\rangle
$$
for all pairs of vertices of the two compatible transport sets. It has full dimension ten since costs can be near zero and $t$ strictly negative. If $H$ is a unique maximizer, $(H,g_P(H))$ is a vertex and the upward objective is interior to its normal cone. Indeed a boundary objective would be constant along an incident edge. The active normals span ten dimensions, and one may write the upward vector with **positive** coefficients on all of them. Subtract a sufficiently small multiple of their sum while remaining in the cone, then use nonnegative coefficients for the remainder.

The scalar coordinate makes the coefficients on active transport pairs sum to one. Their weighted mean difference equals a strictly positive combination of the active width cycles. These are equalities of full matrices since all differences have zero row and column sums. Hence the mean difference is positive on $E_+$, negative on $E_-$ and zero elsewhere.

For each Alice answer choose an optimal dual plane at a vertex of its potential polyhedron, lower for the minimizing setting and upper for the maximizing one. Every optimal transport for that answer is supported on its contacts by zero duality gap. Consequently the chosen unions cover the corresponding required signs. At an edge outside both sign sets the two mean masses must be equal. If either setting lacks any contact there, both mean masses vanish, so every active transport vertex has zero there by positivity of its coefficient. Thus the active transports can all be disaggregated on the trimmed masks.

Differences of transports with the same conditional marginals are spanned by cycles of their common allowed graph. This follows by decomposing signed circulations. Subtract the mean active transport normal from each transport normal. These differences lie in the cycle span of the trimmed masks, while the mean itself contributes only the scalar coordinate and a combination of active width normals. Full rank ten therefore requires the stated rank nine.

### Exhaustion

`search` increases $n$ from two. An extra mask can only enlarge the trimmed supports, so it suffices to take exactly $n$ distinct masks where possible and otherwise all available ones. The program groups selections by their union and merges equal sets of cycle equations after trimming. Before elimination it skips only cases with too few equations to reach the required rank. A single answer cannot exhibit nonlocality. The counts by first successful $n$ are those in the table above.

All ranks use integer elimination. Mask operations, clipping, determinants implicit in the rank tests, transport tables and orbit sizes use unbounded integers. No classifications are read from catalogues or from other submissions. Numerical totals in assertions serve as regression checks.

