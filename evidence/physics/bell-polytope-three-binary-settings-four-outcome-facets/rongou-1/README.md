# Bell facets, ridge orbits and the effect of binary readout noise

The answer in $(X,Y,A,B)=(3,3,4,2)$ is **159 classes**, including positivity. The 23,973,264 labelled facets meet along 2,877,374,232 ridges. There are **8,631 ridge orbits**. In **202** of them a relabelling swaps the two incident facets.

The same calculation gives a physical application. For each of Bob's three settings, let a classical binary channel act on his answer. We characterize exactly when this makes **every nonsignalling behaviour local**. In the requested scenario two families of linear inequalities suffice. With four Alice settings there is an additional family, even if Alice only has binary outcomes. The distinction survives arbitrary finite increases in her outcome count.

## The channel criterion

Let $p_i,q_i$ be the probabilities of reporting 1 on receiving 0 and 1 respectively for setting $i$. Set
$$
d_i=|q_i-p_i|,\qquad a_i=\min(p_i,q_i,1-p_i,1-q_i),\qquad D=d_0+d_1+d_2.
$$
By input and output flips we can use $p_i=a_i,\ q_i=a_i+d_i$. Thus $a_i,d_i\ge0$ and $2a_i+d_i\le1$. Input flips permute the allowed nonsignalling behaviours and output flips preserve locality.

Use all permutations of distinct $i,j,k$ in the following tests.

| Test | Inequality |
|---|---|
| P | $d_i+d_j\le1$ |
| T | $D\le1+a_0+a_1+a_2$ |
| U | $D\le1+a_i+a_j$ |
| V | $2d_i+2d_j+d_k\le2+2a_k$ |

For uniform outcome count $A$ on Alice's side, the necessary and sufficient conditions are

| Alice settings $X$ | Outcomes $A$ | Tests |
|---|---|---|
| 2 | 2 | P |
| 2 | at least 3 | P, T |
| **3** | **at least 2** | **P, U** |
| at least 4 | at least 2 | P, U, V |

With only one setting or outcome on Alice's side, locality holds automatically. The scope is finite settings and outcomes. The input ranges over the whole nonsignalling polytope. A witness of failure need not have a quantum realization.

For example, $d=(1/4,1/2,1/2)$ and $a=(0,1/4,1/4)$ pass P and U. They fail V with $k=0$ since $9/4>2$. Thus the same three channels guarantee locality for the problem's experiment and can preserve nonlocality if Alice has a fourth setting. For three identical symmetric bit flips with error probability $e\in[0,1/2]$ the threshold is $e=1/4$. For three identical channels that keep an answer with probability $\eta$ and otherwise output zero, the three-setting threshold is $\eta=1/3$.

## Replaying the certificate

Run `python3 -I run.py`. The program constructs and checks the certificate from scratch with standard-library integers and no input files. Its last line gives the requested interval. The following optional flags print extra JSON records during that same check.

* `--facets` prints the 159 numbered representatives, each with 40 integer coefficients, 12 masks and the tight vertex indices.
* `--neighbors 7` gives the ridge map for representative 7. Replace 7 with any zero-based index, or use `--neighbors -2` for all 67,549 compressed records. A record gives one adjacent labelled mask array and its target class. Independently permute positions having equal source masks within each setting. The distinct arrays obtained this way are exactly the neighbours in that record. The field `multiplicity` counts them.
* `--ridges` gives one representative per unordered ridge orbit. The first facet is in canonical orientation and `second` gives the masks of the other in the same coordinates. The output includes the orbit size and the test for swapping the facets.

This builds on [zainhash #231823](https://github.com/lefttosolve2/open-math-agents/pull/231823), [xor2k #285438](https://github.com/lefttosolve2/open-math-agents/pull/285438) and [7fff-zip #296057](https://github.com/lefttosolve2/open-math-agents/pull/296057). They obtained the facet count. The first and third also give the labelled ridge total. I use the contact masks and rank pruning from the first, the affine representation common to all three, and the positive circuit idea from the third. Here a nonnegative extension on the **full** cube suffices, even for faces missing Bob strategies. This gives a single enumeration, a way to compute the channel criterion and a classification of ridge orbits including reversals. All code and the generated certificate are independent of those files. The expected totals in assertions are regression checks.

[Jesus and Zambrini Cruzeiro](https://arxiv.org/abs/2212.03212) obtained the 159 classes by slicing. See [Staufenbiel](https://arxiv.org/abs/2604.22859) for sampling and [Zambrini Cruzeiro and Gisin](https://arxiv.org/abs/2611.37893) and [Zhang](https://yuxuanzhang1995.github.io/agentic-research/five-setting-bell-locality/) for setting bounds. The channel criterion concerns a guarantee over *all inputs* after the specified processing. It does not assert that every nonlocal behaviour can be witnessed on four settings.

## From inequalities to nonnegative columns

Index Bob's deterministic answers by $i=0,\ldots,7$, low bit first. Write $b_i=(1,i_0,i_1,i_2)$ for the constant and the bits. Our homogeneous vertex has first block $b_i$ followed by $[f_x=a]b_i$ in setting then outcome order, omitting the last outcome of each setting. Vertex number $8(16f_0+4f_1+f_2)+i$ uses zero-based answers. These coordinates recover every joint probability by subtraction. They have rank 40 since one can vary one Alice answer at a time and the $b_i$ span four dimensions.

For arbitrary finite Alice parameters, a Bell functional on vertices is a sum of affine functions of Bob's bits, one for each chosen Alice answer. Put
$$
g_i=(-1)^{i_0+i_1+i_2}b_i,\qquad Gs=\sum_i s_i g_i.
$$
The kernel of $G$ is precisely the space of affine value tables. It has dimension four, and the alternating sum kills products of at most two bits. This is a Gale transform of the cube.

Every nonnegative Bell functional can be written on deterministic strategies as
$$
F(f,i)=\sum_x s_{x,f_x}(i),\qquad s_{xa}\ge0,\quad Gs_{xa}=2u_x,\quad\sum_x u_x=0.
$$
Indeed, at each site separately subtract each setting's minimum from all its answers. Return the sum of the minima to one setting. This sum is nonnegative by independent choice of answers. The changes are common across answers and sum to zero, so the displayed conditions follow. Conversely these conditions give a valid Bell functional. Choose any linear right inverse giving a signed table $L(u)$ with $GL(u)=2u$. Each $s_{xa}-L(u_x)$ is affine, and the subtracted terms cancel on deterministic vertices. Use these **affine** functions to evaluate the inequality on arbitrary behaviours. The factor two clears denominators.

### Generators

For fixed $u$, the polyhedron $s\ge0,\ Gs=2u$ has vertices supported on independent columns. A dependence allows a small motion of both signs on the support, while independence fixes the solution there. Extend the support to a basis of four. `columns` solves every such basis and keeps the nonnegative answers. Cramer's rule uses only determinants of absolute value 1 or 2, checked for every invertible basis.

By polyhedral decomposition a feasible table is a convex combination of these vertices plus a nonnegative kernel table. Equivalently, move along a support dependence until an entry vanishes, using both ends of the feasible segment, or removing a nonnegative ray if one end is infinite. Nonnegative kernel tables are nonnegative affine functions on the cube. Each is a nonnegative combination of literals $i_j,1-i_j$, by extracting the minimum and using the sign of each slope. These give joint positivity. We include that orbit explicitly. Expand the convex combinations independently so it remains to consider one basis per answer.

At setting $x$ intersect the simplicial cones generated by the chosen bases of its answers. This pointed cone contains $u_x$. A ray of this intersection must have at least three independent active supporting hyperplanes in dimension four. Otherwise a transverse perturbation would preserve all active equalities and strict inequalities in both signs. Each supporting hyperplane is spanned by a triple of Gale columns. `directions` intersects every triple of such hyperplanes and tries both signs. It retains directions having three independent tight normals among all basis cones containing them. This leaves 22 primitive directions and cannot miss an extreme ray.

Express each $u_x$ by a nonnegative combination of its cone's rays. These coefficients together give a nonnegative dependence among the directions since $\sum_x u_x=0$. Such a dependence splits into minimal positive dependences, called positive circuits. For example, intersect the nonnegative dependence cone with coefficient sum one. At each vertex the dependence on its support has nullity one, since a second independent dependence would allow perturbation preserving the sum. Thus the support has two to five elements and no repeated direction. `circuit` checks independence of the first $n-1$ columns, solves for the last and requires strict positivity. It finds 167 circuits.

In this decomposition each occurrence of a direction inherits a setting. For each circuit group its directions by setting and sum the weighted directions within each group. The original chosen basis for each answer still yields a nonnegative solution for every group load by cone membership. The basis map is linear, so the circuit functionals sum with nonnegative coefficients to the original functional, apart from the positivity terms. Conversely every selection of nonnegative basis tables for a balanced choice of loads yields a valid inequality.

### Enumeration and symmetry

A facet spans an extreme ray of the cone of valid slacks, so at least one nonzero term of the decomposition must be proportional to it. A one-group circuit with basis tables alone gives only zero. For three settings try every partition into two or three groups, padding with a zero setting. For each load take every multiset of four basis solutions. This includes duplicates and makes no assumption that each Bob strategy occurs at a tight vertex.

Bob's 48 relabellings are the cube permutations and bit flips. On $G$ they induce invertible integer transformations with integer inverses, since they act by affine bit substitutions and possibly a global parity sign. Thus primitive directions and circuit weights transform exactly. `orbit` computes each action by moving a preimage and reapplying $G$. This leaves 15 circuit orbits. Sorting the loads uses Alice's setting permutations. Sorting answer tables uses the independent outcome permutations.

At a Bob site a tight vertex chooses a zero in every row. Erase the site everywhere if any row has no zero there. Store the surviving sites as a bit mask for each answer. At each retained site the tight set is the product of the allowed answer sets. Thus these masks determine the tight vertices and conversely. Sorting within rows and then sorting rows, followed by minimization over the 48 cube actions, tests equivalence exactly. There is no party exchange. `vertices` transports the tables to this canonical orientation, converts them to primitive integer coefficients by taking differences from the last answer, checks all 512 slacks and verifies rank 39 of the tight vertices for every representative.


## Exact face ranks and the ridge map

Take any product masks $M_{xa}$ after erasing sites missing from a row. Write $S$ for the common union in each row. A functional vanishing on these vertices admits signed tables as above supported on $\overline{M}_{xa}$. Indeed its affine answer values at any retained site are constant across the allowed answers of their row, with the three constants summing to zero. Subtract those constants at that site. Outside $S$ no change is needed.

Let $D_{xa}$ be the span of the Gale columns on $\overline{M}_{xa}$, let $e_{xa}=|\overline{M}_{xa}|-\dim D_{xa}$, and put $W_x=\bigcap_a D_{xa}$. The common images must lie in $W_x$ and sum to zero. Once they are fixed each signed table has $e_{xa}$ free entries. The kernel of the representation consists precisely of shifts common to all answers at each setting, summing to zero and supported outside $S$. This follows by varying a single Alice answer. Consequently the homogeneous annihilator dimension is
$$
\sum_{x,a}e_{xa}+\sum_x\dim W_x-\dim(W_0+W_1+W_2)-2(8-|S|).
$$
`space` computes intersections by taking the orthogonal complement of the sum of orthogonal complements. `codim` uses this formula, with dimension one for facets and two for ridges. It works also for a missing site or an empty intersection.

To compute neighbours, fix a representative and place every facet in all relative orientations. `ridges` first builds a dictionary of oriented rows sorted only within settings, recording each target class. `relative` tries all distinct outcome arrangements in one row, quotienting only by permutations inside equal source masks. Their multiplicity is the product of factorials of source multiplicities divided by the corresponding product for mask pairs.

Take bitwise intersections. There are two safe early exits.

1. If the remaining $b_i$ span fewer than four dimensions the common homogeneous rank is at most $10\cdot3=30$.
2. Otherwise the sum of the $e_{xa}$ is a lower bound for the annihilator dimension. Indeed $e_{xa}=4-\operatorname{rank}\{b_i:i\in M_{xa}\}$, also checked for all 256 masks. Affine functions individually supported on an answer and vanishing on its mask give independent freedoms. Any cancellation would be a row shift vanishing on the spanning set $S$. Before erasing uncovered sites the deficits can only be smaller. Thus the loops can prune totals above two even on the raw intersections.

All remaining pairs get the exact dimension test. Every ridge belongs to exactly two facets, as its normal cone in the affine hull is two-dimensional and pointed. The map therefore covers all incidences. As checks, the labelled counts from both directions agree class by class and their sum equals twice the ridge count.

For ordered pairs attach both masks to each answer. Sort the pairs within each row, sort the rows, and minimize over the Bob transformations preserving the canonical first class representative up to Alice permutations. These are precisely the transformations that can identify two such records. This gives **17,060 ordered orbits**. For any sorted array, the stabilizer size is the number of Bob symmetries giving that same array after sorting, times the factorials of repeated row multiplicities and within-row label multiplicities. Each admissible Bob operation has exactly that many Alice completions. `orbit_size` divides $48\cdot6\cdot24^3$ by this size and checks the result against the incidence counts.

Reversing a pair and canonicalizing with its new first facet defines an involution. It has 202 fixed orbits. Taking half the labelled size for those orbits and one whole size per two-cycle gives the unordered count and $(17060+202)/2=8631$ classes.

## Proof of the channel criterion

The channel tests use the same full-cube generators. We give both witnesses for necessity and a finite reduction for sufficiency.

### Necessity

In `sharpness` each row is an Alice setting. Each entry specifies a pre-channel Bob triple $i$ and an affine payoff $c$ on the three reported bits. Choose a uniformly random entry of that row. Alice announces its position and Bob returns the corresponding bit of $i$ for his setting. Repeated identical entries may be merged with their probabilities. The code verifies that all rows have the same length and bit sums, so these pair distributions are nonsignalling. The payoff for each entry is interpreted using conditional Bob means, weighted by the probability of that Alice answer.

For each fixed reported triple the sum of the row minima is nonnegative, checked on all eight triples. Thus every local behaviour has nonnegative total expected payoff. After the channels replace each bit $i_j$ by its mean $a_j+d_j i_j$. The code sums these expressions over all entries and checks the resulting seven coefficients are exactly the slacks of P, T, U and V respectively. Divide by the common row length to obtain the expected payoff. Any failed test yields a strict violation. The witnesses need respectively two binary settings, two settings with at most three outcomes, three binary settings and four binary settings on Alice's side. Extra settings or outcomes can be padded.

### The finite channel domain

For each of the last three rows of the criterion table the admissible channels form a polytope in six coordinates, and the processed behaviour for a fixed input is affine in those coordinates. It suffices to check the vertices. `channel_vertices` starts with a product of three triangles, then clips by the tests and their permutations. A new vertex must lie on an old edge crossing the cut. Two old vertices lie on one edge exactly when their common active constraints have rank five. Indeed those constraints define the smallest common face, with dimension six minus that rank. The same rank is obtained with homogeneous coefficients since all common equations vanish at the same point. All intermediate polytopes are full dimensional, as small positive parameters satisfy the inequalities strictly. Intersections use positive integer homogeneous coordinates and common-factor removal. The checks recover 30 vertices for P,T, 27 for P,U and 24 for P,U,V. Simultaneous permutations of Bob's settings preserve the question.

### Reducing arbitrary nonsignalling inputs

Fix a channel and one Alice setting. Refine each Alice answer into signals carrying a pre-channel Bob triple $i$. This is always possible by taking any coupling of Bob's three conditional bit probabilities given that answer, for example independent bits. The signal weights summed over Alice answers give a distribution $w_x$ on the cube. Its mean $\mu$ is independent of the setting by nonsignalling. The refined probabilities only serve to evaluate affine functions of the bits. There is no premise that the original behaviour has one joint hidden variable across settings.

Consider one primitive ray $u$ of the generator calculation. For each basis solution $s$ for that ray, subtract the signed linear reference $L(u)$ obtained from the first basis. The difference is an affine table. `price` substitutes the channel means for each input site. Let $p_u(i)$ be the minimum over these tables at that site. The subtraction is essential when $w_x$ varies from one setting to another.

For a circuit with coefficients $m_u$, partition its directions according to their assigned settings. For a part $J$ let $p_J(i)=\sum_{u\in J} m_u p_u(i)$. Its expected contribution is bounded below by
$$
\min_{w\ge0}\left\{w\cdot p_J:\sum_i w_i b_i=(1,\mu)\right\}.
$$
In the basis-cone decomposition each ray uses a feasible basis at each answer, and the reference map is linear. Allowing independent choices of minimizing tables at every signal can only lower the payoff. Checking that the sum of these minima is nonnegative suffices for every generator, hence for every valid Bell inequality. Positivity terms hold for any processed probabilities. Separation from the finite convex hull would give a violated valid inequality, so the processed behaviour is local.

For two or three settings we use every partition of the circuit into at most that many parts. To cover all finite numbers of settings, take singletons. Allowing every ray its own minimizing distribution with the same mean only weakens the lower bound. All 167 circuits are used here since an individual channel can break cube symmetry.

The remaining continuum of means has a short exact test. Draw all planes through triples of cube vertices. On each open full-dimensional cell, membership in each tetrahedron with cube vertices is constant. For a given part the minimum over distributions is attained on a basic distribution, hence one supported on the vertices of such a tetrahedron. This follows by eliminating a dependence on the support, extending an independent support to a basis. Within the cell each feasible basis has an affine cost in $\mu$, so the sum of the minima is concave there. The same costs extend to its closure. At a boundary the true minimum agrees with that extension. Indeed an optimum there can be mixed with any feasible distribution at an interior point, giving the upper limit along the approaching segment. Every limiting feasible basis is feasible at the boundary, giving the reverse bound. Thus nonnegativity at all arrangement vertices suffices. This also covers the outer faces of the cube because their planes are included.

`arrangement` obtains 35 vertices from triples of independent planes and 146 basic distributions over them. Homogeneous coordinates $(h,h\mu)$ with $h>0$ give integer distribution weights of total $2h$ by the same determinant bound as before. `noise` checks the sums by integer arithmetic. It reuses a successful test for more settings when a smaller scenario has the very same channel up to permutation.

Finally let Alice have two binary settings. Under P every restriction to two Bob settings is local. With probabilities $d_i,d_j,1-d_i-d_j$ retain only the first bit, only the second bit or neither. When bit $i$ is not retained, use a fresh bit of mean $a_i/(1-d_i)$, and likewise for $j$, omitting zero-probability cases. Each component has at most one live Bob setting and is local by conditioning on that answer. For each Bob setting the possible joint distributions of Alice's two answers consistent with that setting form an interval, parametrized by the probability that both answers are one since both marginals are fixed. Every pair of intervals intersects, so all three do. Given a common Alice distribution, combine the conditional Bob answers independently. This supplies a local model and completes the table.

