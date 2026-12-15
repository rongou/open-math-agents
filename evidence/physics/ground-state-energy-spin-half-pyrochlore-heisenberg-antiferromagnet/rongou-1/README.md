# Pyrochlore spin-1/2 energy per site

For exchange one my enclosure in the thermodynamic limit is

$$
\boxed{-0.5303891815 \le e_0 \le -0.4885108254}.
$$

This narrows the interval in [#294666](https://github.com/lefttosolve2/open-math-agents/pull/294666) by 0.0003392840304. The lower endpoint increases by 0.0001950548204 and the upper decreases by 0.000144229210. The exact energy and ground-state phase remain open. In particular, the upper bound remains above the numerical dressed-hexagon estimate in the question.

Run `python -I run.py` with Python 3.12 and NumPy 2.2.6. Assertions must be enabled. The last line gives rational endpoints rounded outwards on the grid $10^{-10}$. The spectral comparisons and variational inequalities below are separate proofs of the two endpoints.

## Changes and sources

I adapted the Apache-2.0 code, data and proof of #294666 (revision `3083934fa29acb7c7156c7ab8b73452d146b157c`). Its eighth-moment error bound builds on [#287021](https://github.com/lefttosolve2/open-math-agents/pull/287021) for the exchange corrections, split Cholesky tests, single-leg norms and deletion bounds, in turn based on [#220834](https://github.com/lefttosolve2/open-math-agents/pull/220834) for the overlap construction and ring state. I retained the old coefficients as `DATA` and `PAIRS` and the same `RING` and `PARAMS`. For the physical background see the [crown method](https://arxiv.org/abs/2601.07800) and [hard-hexagon ansatz](https://arxiv.org/abs/2210.07235).

* On the lower side I varied the two ten-spin operators in coupled-spin coordinates, including off-diagonal multiplicity entries. I also varied the skew seven-spin operator. `UPDATE` contains all three changes. The spectral shifts are new.
* On the upper side I separate active paths in the two-leg boundary problem and evaluate their **signed** coefficients exactly. This counts, in particular, the four-ring circuits through a measured bond. I control both signs using two-sided norm ratios. `isolate` and `finish` bound the remainder, including all branches and longer paths. I also use the exact signed contribution when no leg leaves the marked pair.

## Lattice and finite volumes

Use $A=\{x\in\mathbb Z^4:\sum_i x_i=0\}$ and $B=A+e_0$, where $e_i$ here denotes a coordinate vector. Join $x\in A$ to $x+e_i$ for each $i=0,1,2,3$. Orthogonal projection off $(1,1,1,1)$ gives four equal steps with mutual cosine $-1/3$. These are diamond bonds. Put one spin on each bond. A diamond vertex gives all six spin pairs of a tetrahedron, each with Hamiltonian $h_{ij}=P_{ij}/2-I/4$ where $P$ swaps the bits. The triplet and singlet eigenvalues are $1/4,-3/4$.

Use tori modulo $LA$ with $L$ growing through multiples of six. They have $4L^3$ spins and $2L^3$ tetrahedra. All fixed neighborhoods below eventually embed and the periods preserve the covering. Cutting to a box in the three primitive directions $e_i-e_0$, $i=1,2,3$, changes $O(L^2)$ bonds of norm $3/4$. These boxes form a van Hove sequence, so the torus inequalities pass to the stated limit.

## Lower bound from two overlapping clusters

Average a ground-state density matrix over translations, direction permutations and inversion exchanging $A,B$ (negation followed by adding a unit vector). Write $\langle\cdot\rangle$ for this expectation. All spin bonds have equal means and $\langle[O,H]\rangle=0$ for every $O$. No symmetry of a particular infinite-volume ground state is required.

### A path of three tetrahedra

The crown uses a diamond hexagon with three directions repeated twice and alternating step signs. At vertex $i$, label the incoming spin $3i$, the unused spin in the three directions $3i+1$, and the fourth-direction spin $3i+2$. The outgoing spin is $3i+3$ modulo 18. Rename the directions at the start of a three-vertex segment as follows.

| Tetrahedron | Spin labels | Directions in that order |
| --- | --- | --- |
| 0 | 0, 1, 2, 3 | 0, 2, 3, 1 |
| 1 | 3, 4, 5, 6 | 1, 0, 3, 2 |
| 2 | 6, 7, 8, 9 | 2, 1, 3, 0 |

Let $H_i$ be the sum of the six bonds in row $i$. Write $U,T$ for conjugations by $(0\,2)(4\,5)(8\,9)$ and $(0\,9)(1\,7)(2\,8)(3\,6)$. These are commuting lattice symmetries on this patch. The former exchanges directions 0 and 3, the latter exchanges 1 and 2 and reverses the path. Set $\Pi=(1+T)/2$.

Let $L,S$ be symmetric matrices on these ten spins. On the first seven spins take a skew matrix averaged over the simultaneous permutations of triples $(0,1,2)$ and $(4,6,5)$ and over exchanging the triples. Call the average $O$. These twelve operations come from permutations fixing direction 1 and inversion in the shared bond midpoint. They permute transitively the six exterior tetrahedra touching the seven spins. Only these and tetrahedra 0 and 1 can fail to commute with $O$. Thus the expectation of $[O,H_0+H_1+6H_2]$ vanishes. Put

$$
 B_*=\Pi(1+U)S/2,\qquad
 A_*=H_1+(h_{36}-h_{45})/2+B_*+
 \Pi(1-U)L/2+\Pi[O,H_0+H_1+6H_2].
$$

The average $C$ of $A_*$ around the six segments of the crown has mean $\langle H_1\rangle+\langle B_*\rangle$. The star has four central spins $a$ and twelve outer spins $(a,b)$ indexed by arm $a$ and direction $b\ne a$. For every unordered pair $a,b$ with remaining labels $c,d$, use the order

$$
 ((a,c),(a,b),(a,d),a,c,d,b,(b,a),(b,d),(b,c)).
$$

This is the table under direction relabeling $(c,a,b,d)$. The invariances of $B_*$ under $T,U$ remove ordering choices. Let $D_*$ average $-B_*$ over the six pairs. For the torus energy per site $e_L$,

$$
 2e_L=\langle H_1\rangle=\langle C+D_*\rangle
 \ge\lambda_{\min}(C)+\lambda_{\min}(D_*).
$$

The expectation here uses the same global state on each embedded operator.

### Coefficients and search

In the search I diagonalized $2T_{\rm spin}+U_{\rm spin}$ on each ten-spin multiplicity space, where these symbols stand for the commuting permutation matrices. I varied symmetric entries within equal $T_{\rm spin}$ sign. Equal $U_{\rm spin}$ signs supply the transfer $S$ and opposite signs supply $L$. This gave 4,332 parameters before removing redundant directions. I included nine more directions from the image of the symmetrized skew-generator commutator. Repeatedly I compressed the two operators to low eigenspaces and optimized the sum of their minimum eigenvalues with a quadratic step penalty. Projected iterations on positive trace-one matrices solved the small dual problems approximately. I refreshed the low spaces using dense star spectra and crown subspace iterations, then checked all sectors afresh. This search used SciPy. Its convergence, the choice of basis and even the permutation eigenvectors are immaterial to validity.

`coup` generates real change-of-basis matrices for the three seeds. Read the upper triangles from `DATA`, in order $L,S,O_{\rm seed}$, with factors $(1.0018083,0.9934139,1.050171)10^{-8}$. Add `UPDATE` in the same order at scale $10^{-11}$. The stored arrays are base64-encoded zlib streams of little-endian signed 32-bit integers. Transform by weight and round at $u_0=2^{35}$. Complete by symmetry or skew symmetry, impose bit complement by reversing opposite blocks and take the floored complement average in middle weight. `PAIRS` adds integer swap multiples at scale $1/u_0$ to the first two seeds in lexicographic pair order. All subsequent claims concern the resulting integers. In particular the code checks symmetry and complement directly on both path operators.

The denominator is $M=96u_0$. The transfer and odd projection use four signed terms with coefficient 24. The skew sum before averaging represents $12u_0 O$. A swap commutator contributes twice the bond commutator. Multiplying the sum with its reflection by two thus gives $M$ times the desired averaged commutator. The central bond coefficients in units $1/8$ of $2P-I$ are 3 for $(3,6)$, 1 for $(4,5)$ and 2 otherwise.

### Middle weights and exact positivity

Use shifts $d=0.3291958396$ on the star and $c=0.7315825177$ on the crown, rounding each **down** to a multiple of $1/M$. `prove` includes all six embeddings in each case. In middle weight, the ten changing bits have weight between 1 and 9, since the spectator count is at most eight. The program sums all transitions within their weight and inserts the shift. Let $K$ denote this shifted cluster matrix times $6M$.

Both clusters commute with complement. For the star, simultaneous relabeling by XOR 1 and XOR 2 on arm and direction labels gives two more commuting involutions. `sectors` uses every sign choice of the three. For the crown use cell rotation $R$, reflection $F$ and complement. Reflection about vertex zero sends incoming edge $i$ to incoming edge $1-i$ and keeps each outer label at its reflected vertex. Path reversal $T$ ensures invariance. Use signs of $R^3,F$ and complement together with the projection $(I+R^2+R^4)/3$ or its orthogonal complement. They commute. On the latter space $R^2-R^4$ squares to $-3I$, commutes with $K$ and swaps reflection signs. Testing the positive sign suffices there. Expanding these projectors gives the sign weights in `sectors`, with the extra factors $(2,-1,-1)$ indexed by rotation modulo three on that space.

Write $Q$ for the projector times group order $g$ (8 or 24). Within each orbit take a column with positive diagonal where available and, in the last rotation case, a second if its two-column principal minor is positive. This proves independence since $Q^tQ=gQ$. Orbits are disjoint, and the trace equality checks that the selected index set $I$ has the full rank. The two sparse slots per row suffice because each orbit has at most two selected columns. The matrix in the column basis is $g(KQ)_{I,I}$, using commutation. The bins in `prove` construct $(KQ)_{I,I}$.

After a diagonal power-of-two congruence let this latter matrix be $B$. A Cholesky attempt on a slightly smaller diagonal suggests $U+V/s$ with integer matrices and $s=2^{20}$. Restore the true diagonal and form

$$
 R_*=s(B-UU^t)-UV^t-VU^t-\lfloor VV^t/s\rfloor.
$$

This rounds $s$ times the true Gram residual up by less than one per entry. The check $2(R_*)_{ii}>\sum_j|(R_*)_{ij}|+m$ for order $m$ gives strictly positive diagonal dominance of the true residual. Adding the Gram matrix proves positivity. Eight star and twelve crown sectors pass.

### Other spin weights

Let $J_+$ set each unset bit in turn and sum. For the integer local numerator form each raising commutator block $D_k$ going from weight $k-1$ to $k$. The eighth power of its largest singular value is bounded by $\operatorname{tr}((D_kD_k^t)^4)$, computed as the squared Frobenius norm of the squared Gram. `witness` rounds the largest eighth root up to a grid of $10^{-8}$ using integer roots and divides by $M$. Call the resulting bounds $\epsilon_D,\epsilon_C$. Blocks have orthogonal domains and ranges. Raising on spectators commutes with a local term, so averaging six embeddings preserves these bounds.

In weight $k<n/2$, $J_+^*J_+-J_+J_+^*=(n-2k)I$. Raising a unit lowest eigenvector produces a vector of norm at least $\sqrt{n-2k}$. Commuting the operator past raising and applying the Rayleigh quotient gives $\lambda_{k+1}\le\lambda_k+\epsilon/\sqrt{n-2k}$. Complement covers the other half. With $L_n=\sum_{k<n/2}1/\sqrt{n-2k}$ and square roots rounded down at $10^{-8}$, this proves

$$
 e_0\ge-\tfrac12(d+c+L_{16}\epsilon_D+L_{18}\epsilon_C).
$$

## Upper bound from a ring tensor state

### Covering and observable

The tag of a vertex $x$ is $(x_3\bmod 2,(x_1+3x_2+x_3)\bmod6)$ encoded as six times the first component plus the second. On translations this is onto by using $e_3-e_1$ and $e_1-e_0$. For each pair $(k,l)$ in `graph`, start rings on all $A$ vertices of tag $l$ using the zero-based $k$-th lexicographic triple of directions twice with alternating step signs. The check of 48 different pairs (tag of $A$ endpoint, direction) exhausts all spins once. Each diamond vertex has exactly two ring incidences.

Make a graph on rings, joining them at these incidences. Port $j$ on a ring meets spins $j,j+1$ modulo six with incoming spin numbered $j$. The start displacement from one ring to another is the difference of their incidence offsets. `graph` retains the integer displacement when checking six distinct neighbors per vertex, absence of loops and triangles, and at most two common neighbors for any two distinct vertices. These local checks suffice by periodicity. The upper estimates on degrees and common neighbors also hold in induced subgraphs.

Each vertex has physical index a six-bit word and six virtual indices in $\{0,\ldots,4\}$. Its tensor is $Y/\sqrt N$, where `RING` lists 265 rows of 64 integers with the same encoding as `DATA`. `atom` uses all virtual tuples with at most two nonzero labels, and zero elsewhere. $N=\sum Y^2$. It checks that rotation of spins and ports by one, and reflection of spins by $i\mapsto1-i$ with ports by $i\mapsto-i$, negate $Y$. The signs cancel on pairing bra with ket.

Using `PARAMS` in order $m,a,b$, form the positive unit vector

$$
 v=\frac{(m^2-3a^2-b^2,2ma,2ma,2ma,2mb)}{m^2+3a^2+b^2}.
$$

Write $d_i=1/v_i=t_i/q$. The edge contraction is $J\operatorname{diag}(d)$ where $J$ swaps labels 1 and 3, negates coordinate 2 and fixes 0 and 4. The resulting vector is nonzero by the norm proof below.

Let $h_x$ sum the six internal bonds on ring $x$ and $\mathbf T_x$ sum the two spins at the measured incidence. For $r=-0.488522$ put

$$
 B_{xy}=\mathbf T_x\cdot\mathbf T_y+(h_x+h_y)/6-2rI.
$$

The dot product accounts for the four cross pairs in one tetrahedron. The six incidences of each ring account for its internal bonds exactly once. The number of ring edges is half the spin count, so the trial energy per spin equals $r$ plus half the mean normalized expectation of $B_{xy}$.

### Local norm certificates

Double the tensor for bra and ket, contracting the physical index with the identity or the chosen operator. Write $u_{ij}=\delta_{ij}$, $P=J\otimes J$, $D=\operatorname{diag}(d\otimes d)$. Then

$$
 PD=uu^t+P R,\qquad R=D-uu^t\succeq0.
$$

Indeed $Pu=u$, $P$ is orthogonal and commutes with $D$, and $u^t D^{-1}u=1$. The first term terminates each end independently by $u$ (inactive). The second puts $R^{1/2}$ at each end and connects by $P$ (active). An entirely inactive identity vertex has value one.

For the doubled identity tensor with active set $I$ let $f(I)$ bound its Frobenius norm. Let $w(S)$ bound its operator norm from port zero to other active ports $S$ when $I=\{0\}\cup S$. Rotations give every input position. For a marked pair use the full $PD$ on their mutual edge. Let $c(S,T)$ bound the resulting Frobenius norm for $B_{xy}$ with external active sets $S,T$ relative to the two marked ports.

For each $S$ construct a matrix $X_S$ with row index (physical insertion, doubled port zero) and columns the doubled indices of $S$. The insertions in order are $T^z,T^+,T^-,I,4h_x$ evaluated at port zero. Trace out all other ports by $u$. Use $Y$ without dividing by $\sqrt N$. `gram` computes

$$
 X_S D^{\otimes |S|}X_S^t / N^2
$$

at integer scale $N^2q^{10}$, grouping sparse columns by their nonzero counts. The identity $D=R+uu^t$ gives the corresponding Gram $G_S$ with $R$ instead of $D$ by subtracting those for all proper subsets in increasing size order. Reflection about port zero permits reuse for the reflected set.

On the identity block $G_S^I$ the squared Frobenius norm is $\operatorname{tr}(RG_S^I)$. The squared operator norm is the largest eigenvalue of $R^{1/2}G_S^IR^{1/2}$. For nonempty $S$ write $H=q^2R$, $G=N^2q^{10}G_S^I$, $d_0=N^2q^{12}$. To certify the operator bound $z/10^7$, `opnorm` proves

$$
 z^2d_0 H-10^{14}HGH\succeq0.
$$

This is the desired inequality by congruence on the range of $R$. The null direction $D^{-1}u$ has nonzero first coordinate, so subtracting its multiple reduces the test to the principal submatrix $C_0$ deleting coordinate zero. With $a=\max|C_0|$ the program finds an integer $V$ and checks positive strict diagonal dominance of $2^{98}C_0-aVV^t$ in arbitrary precision. We can use the smaller of this bound and the Frobenius bound.

For the marked edge let $K$ couple the physical insertions with coefficients $1$ for $zz$, $1/2$ for each of $+-$ and $-+$, $1/24$ for each ordering of $4h_x$ with identity, and $-2r$ for the two identities. With $C=K\otimes PD$, the squared marked norm is $\operatorname{tr}(C^t G_S C G_T)$. `couplings` stores $C$ scaled by $24\cdot10^6 q^2$. The program rounds all norm bounds upwards by integer square roots.

### Boundaries and two-sided ratios

In an induced subgraph $G$, terminate all missing edges by inactive ends. Denote the identity contraction by $Z(G)$, with $Z(\varnothing)=1$. Designate a set $b$ of missing half-edges as open and active instead, with square-root factors included. Write $X(G,b)$ for the resulting boundary tensor and $F(G,b)=\|X(G,b)\|_F/Z(G)$. The claims for every size are positivity, bounds on $F$, and

$$
 \ell=\rho/(2\rho-1)\le Z(G-x)/Z(G)\le\rho,\qquad \rho=1.000356.
$$

To explain the simultaneous induction, first suppose the ratios are known at the current size. Remove a vertex $x$ with open inputs $I\ne\varnothing$. Expand the edges to surviving neighbors and let $S$ be the newly active directions. The boundary $b_S$ drops $I$ and adds one leg to each selected neighbor. Use $a(I,S)$ bounding the norm of the local map between $I$ and $S$. With one index on either side use the rotated $w$, otherwise use $f(I\cup S)$. The orthogonal $P$ costs one. The same operator bound works on a subset of tensor indices. Hence

$$
 F(G,b)\ \le\ \rho\sum_S a(I,S) F(G-x,b_S).
$$

An empty boundary costs one. All right-hand bounds can use strictly smaller graphs. Unknown unavailable directions may be included as extra nonnegative terms.

To establish the ratios first at each size, remove any $x$ from the undecorated contraction. The empty choice gives $Z(G-x)$. The absolute error divided by $Z(G-x)$ is bounded by $\delta=\sum_{S\ne\varnothing} f(S) B_S$, using smaller-graph bounds $B_S$ for the surviving neighbors opened in directions $S$. The check takes the maximum over all eight root types and verifies $\rho\delta\le\rho-1$. Thus $Z(G)/Z(G-x)\in[1-\delta,1+\delta]$, proving positivity and both ratio bounds. This argument starts with the empty graph. The two-sided test requires no sign condition on individual terms.

### Finite bounds used in the induction

Here are the details of `boundary` and `estimate` so that each refinement can be checked independently of convergence.

1. For $m$ open legs, $0.56^m$ works by induction. The test $\rho\sum_S a(I,S)0.56^{|S|}\le0.56^{|I|}$ includes all complementary positions for each input shape up to rotations and reflections.
2. A table key $(s,d,e)$ counts $s$ vertices with one open leg (singles), $d$ legs on vertices with at least two open legs, and an upper bound $e$ on edges among singles. Cap $e$ by $c(s)=\min(\lfloor5s/2\rfloor,\lfloor s^2/4\rfloor)$. The first follows from a missing edge at each single. For the second, adjacent vertices have disjoint neighbor sets. Summing endpoint degrees over edges and applying Cauchy–Schwarz gives $4e_{\rm actual}^2\le s^2e_{\rm actual}$.
3. Either remove a single of least degree among singles, with $u\le 2e/s$ single neighbors, or remove a multiple with $k\ge2$ inputs, taking the worst possible $k$. Let $t$ be the remaining number of old singles and $D$ the remaining multiple leg count. At most $\lfloor D/2\rfloor$ neighbors are multiples. For each choice of input shape and numbers of single and multiple neighbors, enumerate assignments of these types to the remaining positions, treating any other positions as fresh. One assignment is used for the whole sum. Each row collects weights by counts of selected types. Discarding componentwise dominated rows preserves the maximum.
4. If outputs hit $j$ singles, $h$ multiples and $l$ fresh vertices, the new counts are $t-j+l$ and $D+2j+h$. At most $\min(c(t-j),e-u)$ old edges survive a single removal, with $e$ in place of $e-u$ for multiple removal. Fresh singles are mutually nonadjacent and cannot touch any of the $u$ old single neighbors of the removed vertex. Each of the other $t-u$ old singles can touch at most two fresh ones by the common-neighbor test. Thus add at most $(t-u)\min(2,l)$ before capping at the new count.
5. Maximize for each removal strategy, then minimize over strategies and previous valid bounds. A missing strategy costs the trivial bound one. Use 52 passes for $s+d\le18$ and the starting bound outside. Each pass uses valid smaller-graph results. No limit is taken.
6. Refine two nonadjacent singles with at most $m=0,1,2$ common available neighbors by enclosing the shared directions at the removed vertex in a set of size $m$ and maximizing over placements. The number of chosen shared directions bounds the new edge count. One output outside this set leaves a nonadjacent pair. For removal of a lone single, two outputs share the removed vertex and therefore have at most one remaining common neighbor. `estimate` uses twenty passes of each refinement.

`evaluate` also uses the actual hole set of already deleted vertices. Each port number encodes a vertex and an incoming direction. For distinct singles, count the actual edges and any available common neighbors of a nonadjacent pair. To refine, remove any one single and start with the surviving adjacency count. Ignore outputs to holes. Each hit on another single subtracts its degree minus one and turns it into a multiple with two legs. Each fresh output adds its number of neighbors among survivors. These changes add exactly since neighbors of the removed vertex cannot touch one another. On a hit use the table. Without hits recurse or fall back to a proved bound. `signature` evaluates a one-step removal from this same information. Taking minima is valid for all eligible removals. In an induced subgraph with additional unknown holes, each actual branch is still covered. Extra nonnegative terms may overcount.

For the deletion test use up to two such removals when $|S|\le4$ and one otherwise. For marked edges use up to four for at most one external leg, three for two or three legs and two for the rest. `DEEP` and `LIMIT` stop some branches earlier. No branch is dropped at a depth limit.

### Separating the signed terms

Now work on the full torus and fix a marked edge $xy$. Remove $x,y$ and expand all their other edges. For external sets $S,T$ this gives a marked tensor contracted against the open boundary tensor in the remaining graph. All targets are distinct by triangle-freeness and simplicity. The absolute bound for the contribution after dividing by the full $Z$ is

$$
 \rho^2 c(S,T) F(G-\{x,y\},b).
$$

We can sharpen this when the number of external legs is zero or two. With zero, the signed scalar is `empty` and only the ratio for deleting two vertices is needed.

With two, name the target vertices $a,b$ in the remaining graph. Both legs may come from the **same** marked vertex. Separate every simple path from $a$ to $b$ of one through four edges avoiding the marked pair. For this term the path edges are active and **all** other incidences on its vertices are inactive apart from the specified incoming edges. Thus its contraction factors as a scalar $s_\gamma$ times $Z$ of the graph with the marked pair and every path vertex removed. Chords not used along the path are inactive. This specification gives disjoint expansion terms. If $n$ vertices were removed in total, the upper contribution is bounded by

$$
  U(s_\gamma,n)=s_\gamma
  \begin{cases}
   \rho^n & s_\gamma\ge0,\\
   \ell^n & s_\gamma<0 .
  \end{cases}
$$

This follows by telescoping the two-sided bounds. In particular a negative coefficient keeps a certified negative contribution.

For clarity, `circuits.block` constructs $X_S$ with $|S|\le2$ directly, ordering each doubled index as a bra/ket pair. With $p,l$ the two cyclic offsets on the marked vertex or vertices, the marked matrix is $X_p^t C X_l$ for different ends and the reshaping of $X_\varnothing^t C X_{p,l}$ for a common end. Symmetry of $C$ permits the latter expression at either end. Let $A_j$ denote the identity rows of $X_{\{j\}}$, indexed from the arrival port. If $\gamma$ has $k$ vertices, let $j_i$ be each departure port relative to arrival, using the marked edge of the boundary at the last vertex as the departure. Form

$$
 W_\gamma=(PR)A_{j_1}(PR)A_{j_2}\cdots(PR)A_{j_k}(PR).
$$

Sum the entrywise product of the marked matrix and $W_\gamma$ and divide by $N^{k+2}$. This is just the doubled contraction with all other legs terminated. In integer units `link` is $q^2PR$, so the complete denominator for the stored matrices is $24\cdot10^6 q^{2n}N^n$ with $n=k+2$. With no external legs the scalar is instead $X_\varnothing^t C X_\varnothing/N^2$ in unscaled notation.

### Remainder with the separated terms removed

`isolate` bounds the Frobenius norm of the remaining boundary tensor divided by the identity contraction on the graph at entry to that call. Expand the current single $a$ with the ordinary one-leg weights and normalize by one deletion factor. The expansions partition as follows.

* If the only output hits $b$, there are now two incoming legs at $b$. Expand $b$ immediately. Only its **empty** output is separated. `finish` includes every nonempty available subset, using $w$ for a singleton output and $f$ otherwise, then `evaluate` for the new boundary. Its factor $\rho$ pays for removing $b$.
* If an output hits $b$ together with other outputs, no separated path is possible on that branch. Use the table with $|S_{\rm out}|-1$ singles, two multiple legs and no edges among the singles. They were all neighbors of the removed vertex.
* A sole fresh output can continue a simple path. Add the removed vertex to the holes, decrease the edge budget and recurse if the target is reachable. `reachable` tests adjacency, then at two steps tests for a common vertex outside holes, and for larger budgets tries each allowed next vertex. It never prunes a qualifying path.
* Every other term uses `evaluate` on all remaining singles. This includes empty outputs, branching and continuations at the cutoff.

All the geometry used to separate terms has known holes. Thus this recursion excludes exactly the specified paths and bounds the rest by repeated triangle inequalities. The same remainder is obtained starting at the other end. Reversing a path reverses its list of turns and negates each modulo six. The code checks the two multisets and takes the smaller residual bound $B_{\rm rem}$. For these two legs use the better of the original absolute bound and

$$
 \rho^2 c(S,T)B_{\rm rem}+
 \sum_\gamma U(s_\gamma,2+|\mathrm{vertices}(\gamma)|).
$$

`separate` divides the signed sum by $\rho^2$ in internal units because `estimate` applies that factor outside. The zero-leg calculation uses the same convention with $U(\text{empty},2)$.

### Normalization and symmetry

Each of eight equally frequent roots has six possible directed marked edges. `edge_orbits` verifies three maps by checking transformed port, return port and displacement on every incidence. Each uses a signed coordinate permutation and a translation depending on the vertex type, with a dihedral permutation of ports. Thus the local calculations agree after relabeling. Reflection signs cancel in double tensors, $C$ is symmetric and the two directions of removal are both considered. Mark reversal also preserves the result. Seven representatives with multiplicities summing to 48 suffice. If $b_{xy}$ sums the normalized upper contributions for one edge, the variational principle gives

$$
 e_0\le r+\frac{1}{96}\sum_{48\ \mathrm{orientations}} b_{xy}.
$$

### Arithmetic checks

* Seed sizes are bounded by $2u_0$ before exchanges and $3u_0$ afterwards. Twelve skew images and swaps of total weight 48, including the reflection factors, fit signed 64-bit arithmetic. The final path entries are checked below $4M$ in absolute value. Each raising row or column has at most ten nonzeros. The first Gram of a raising error uses at most $252\lfloor M/10^8\rfloor^2<2^{63}$ per absolute dot sum. Higher powers use Python integers.
* The projector weights have total absolute value at most 32. The absolute accumulation for a compressed entry including shifts is bounded by $6\cdot32\cdot5M<2^{53}$. All integers here are exact in binary64. Congruence uses powers of two. Both parts of the factor have entries below $2^{26}$ in magnitude and squared row norms below $2^{52}$, checked with nonnegative sums. Cauchy–Schwarz then bounds absolute dot sums by $2^{52}$. The checked difference $B-UU^t$ has entries below $2^{39}$ in magnitude before multiplication by $2^{20}$. The integer subtraction fits and each final absolute row sum is below $4096\cdot2^{50}$.
* The ring entries are bounded by $2^{22}$ and $N\le2^{45}$. Physical insertion matrices have absolute row and column sums at most 18. Cauchy–Schwarz therefore bounds each absolute accumulation in `gram` and `block` by $18N<2^{53}$. All subsequent large contractions use Python integers. Norms use scales $10^7$ for $w,f$ and $10^8$ for $c$, boundary bounds $10^{11}$ and ratios $10^6$. Table coefficient sums are at most $2\cdot10^7$, so each table product sum fits below $2\cdot10^{18}$. Round upwards after dividing by $10^7$ before multiplying by the ratio numerator. Signed terms and the final enclosure use exact fractions.
