# A lower bound from three-crossing cuts through column 15

For square-lattice nearest-neighbour self-avoiding walks the enclosure is

$$
\boxed{\displaystyle 65807/25000\leq\mu_2\leq 2662343/1000000}.
$$

The lower endpoint is **2.63228**. It improves on the $5214/1981$ proposed in [#291386](https://github.com/lefttosolve2/open-math-agents/pull/291386). The upper endpoint comes from [Couronné](https://arxiv.org/abs/2211.16146) as allowed in the [one-sided contract](https://lefttosolve.com/physics/p/square-lattice-saw-connective-constant). The exact value remains open.

Use `python -I run.py` in Python 3.12 with NumPy. The program reconstructs the counting tables, checks a proposed vector of 6,400 weights and tests an exact rational inequality. Only the interval goes to standard output. The diagnostic decimals play no role in the test.

## Why use width 15

A width-15 half with three outgoing edges and no selected cut at positions 7 through 14 has two uses. As a left half it gives a new place to split a whole walk. As a right half it supplies a missing term in the recurrence for the long halves. The proof below accounts for each whole walk at most once. The new program computes the width-15 table directly for a subset of the gap pairs. It also replaces repeated iteration of the long-half recurrence by a single verified comparison, using one explicit half in every coordinate to justify that comparison even for infinite series.

## Why a weight above one suffices

Put $z=25000/65807$. A block of width $w$ is a simple path in columns $0$ through $w-1$ from a vertex in column 0 to one in column $w-1$. The endpoints carry outward left and right half-edges. Fix the starting height at zero. Allow a singleton in one column. Give each used vertex weight $z$ and each edge weight 1. Let $B_w$ be the total. Cut $k$ passes between columns $k-1$ and $k$. An irreducible block has no internal cut with just one crossing. Write $I_w$ for the irreducible sum. The first single crossing gives

$$
B_w=I_w+\sum_{k=1}^{w-1} I_k B_{w-k}.
$$

The seam edge uniquely aligns the heights, and the two column sets are disjoint. Any nonempty sequence of irreducible blocks yields a walk starting at the origin. Its single crossings recover exactly the seams, so the map is injective. If $\sum_w I_w>1$, a finite subset already has mass $m>1$. Arbitrary sequences from this subset force $\sum_{n\ge0}c_n z^{n+1}\ge\sum_{r\ge1}m^r=\infty$. The root test proves $\mu_2\ge1/z$.

Superscripts $-$ and $+$ below are certified lower and upper estimates. We compute both endpoints of $B_w$ through width 14 and a lower bound at 15. Solve the recurrence for $I_w$ through 14, always subtracting the opposite endpoint. To avoid accumulating subtraction errors in the total, compute

$$
q_0=1,\qquad q_j=1-\sum_{k=1}^j B_k^+ q_{j-k}\quad(1\le j\le14).
$$

The program checks $q_j>0$ exactly. Expanding $\sum_{w=1}^{15}q_{15-w} B_w$ by the recurrence, the coefficient of $I_i$ is at most $q_{15-i}+\sum_{k=1}^{15-i}q_{15-i-k} B_k^+=1$. Hence $S=\sum_{w=1}^{15}q_{15-w}B_w^-$ is a lower bound for $\sum_{i=1}^{15}I_i$.

One internal check concerns $I_2$. The odd number of crossings must be at least three. In two columns the crossing heights are strictly monotone, since reversing direction would revisit the previous crossing on that column. Sum over increasing heights and double by reflection. For an outer gap $d$ the adjacent endpoint can extend arbitrarily away from the other crossings, or back into the gap by 1 to $d-1$ places. This gives

$$
E=\sum_{d\ge1}z^d\frac{1+z-z^d}{1-z}
=\frac{z(1+z)}{(1-z)^2}-\frac{z^2}{(1-z)(1-z^2)}.
$$

Three crossings contribute $2z^4 E^2$. Each additional pair inserts two ordinary gaps and two edges. The exact $2z^4E^2/(1-(z^2/(1-z))^2)$ must lie in the computed interval.

## Halves and their extension

Select a cut if exactly three edges cross, at heights with successive gaps $1\le a,b\le80$ from bottom to top. Retain the left side of such a cut. There are two disjoint paths, one from the left port to one of the three right ports and the other joining the remaining pair. Planarity forces the former to end at the top or bottom. Let $A_w(a,b)$ count the top case, with right heights $0,a,a+b$ and arbitrary left height. Reflection gives the bottom case by transposition. Let $P_w$ impose the additional condition of no single crossing inside. By cutting at the first single crossing,

$$
P_w=A_w-\sum_{k=1}^{w-1}I_k A_{w-k}.
$$

In any such cut the single edge must carry the path from the left, so the piece to its left is an irreducible block. We enclose these tables through width 14. For width 15 we use lower bounds on the $60\times60$ subtable and zero for all other entries. This restriction affects only a lower bound. Two halves, the second reflected horizontally, form a block exactly when their gap pairs match and their orientations are opposite. Equal orientations would close a separate cycle. The total join weight for top tables $X,Y$ is therefore

$$
D(X,Y)=2\sum_{a,b} X(a,b)Y(b,a).
$$

Let $M_u$ append $u$ new columns to three incoming ports, producing a three-port output. It takes the top input table together with its reflected bottom case and returns the top output. Allow all internal cuts. Removing strips with a single crossing by its **first** occurrence gives a positive linear map

$$
J_u(X)=M_u(X)-\sum_{r=1}^{u-1}D(X,P_r) A_{u-r}.
$$

Indeed the segment up to the single crossing, viewed from the right, is a half of width $r$ with no earlier single crossing in that segment. Let $F_u$ impose the further exclusion of internal selected cuts. Splitting at the first such cut, or at the last one, gives both identities

$$
J_u=F_u+\sum_{r=1}^{u-1}J_{u-r}F_r
    =F_u+\sum_{r=1}^{u-1}F_r J_{u-r}.
$$

Products mean composition, rightmost map first. The maps have nonnegative entries by construction. No assumption of commutativity is needed.

## Disjoint contributions and a bound for the infinite sum

For $0\le j\le8$, take the halves at cut $7+j$ having no selected cut in the earlier part of the window starting at 7. By **first** earlier selected cut the corresponding table is

$$
R_j=P_{7+j}-\sum_{i=0}^{j-1}J_{j-i}(R_i).
$$

The appended strip may have any later selected cuts. The computation encloses $R_0$ through $R_7$ and uses only a lower estimate for $R_8$. For the latter it subtracts upper bounds on the exclusions from the partial lower table at 15 and clamps negative lower bounds to zero.

Write $T=\sum_{w\ge15}P_w$ entrywise, allowing infinity. All sums of nonnegative terms below can be grouped without a convergence hypothesis. Count complete irreducible blocks of width at least 16 by their **first** selected cut in positions 7 through 15. Some blocks have none and are omitted. At position $7+j$ the right width must be at least $9-j$. Thus the mass to be tested has lower bound

$$
S+\sum_{j=0}^8 D\left(R_j,\sum_{h=9-j}^{14}P_h\right)+\sum_{j=0}^8 D(R_j,T).
\tag{1}
$$

For the right halves use their **last** internal selected cut when it lies $u=1,\ldots,8$ columns from the end. The predecessor width is at least $15-u$. At width 15 we can also include $R_8$, which has no selected cut in that range. The cases are disjoint by last spacing and predecessor width. Consequently

$$
T\ \ge\ b+\mathcal F T,\qquad
b=R_8+\sum_{u=1}^8 F_u\left(\sum_{h=15-u}^{14}P_h\right),
\qquad \mathcal F=\sum_{u=1}^8F_u .
\tag{2}
$$

Every entry of $T$ is strictly positive. Run three straight horizontal paths across 15 columns at heights $0,a,a+b$ and join the lower two in the first column by a vertical segment. Give the top path the left port. All internal cuts have three crossings. This exhibits one half for every gap pair.

### Verifying a proposal

`WITNESS` is a list of positive integers in row-major order, scaled by $2^{-52}$ to give a trial table $X$. I generated it offline by approximating the affine fixed point of (2) with least-squares acceleration of successive residuals. The list can be arbitrary. Neither accuracy of that search nor convergence of (2) is assumed.

The program constructs $y\le b+\mathcal F X$ and $0\le b_0\le b$ where $b_0$ uses only $R_8^-$ and a lower estimate of $J_1(P_{14}^-)$. Here $J_1=F_1$. For components with $y_i\le X_i$ take the minimum of $b_{0i}/(b_{0i}+X_i-y_i)$ and 1, over all such indices, requiring positive numerator. Multiply the resulting minimum (1 for an empty set) by $1-2^{-32}$ to get $\lambda$. The program verifies every strict comparison as a rational inequality,

$$
b+\mathcal F(\lambda X)\ \ge\ (1-\lambda)b_0+\lambda y\ >\ \lambda X .
$$

It follows that $T\ge\lambda X$. Otherwise the minimum $t$ of $T_i/(\lambda X_i)$ over finitely many coordinates is positive, attained and less than one. Monotonicity in (2) gives $T\ge b+t\mathcal F(\lambda X)\ge t(b+\mathcal F(\lambda X))>t\lambda X$, contradicting attainment. This also works if some entries of $T$ are infinite. Substitute $\lambda X$ for $T$ in (1) and use lower endpoints for the other nonnegative terms.

### Computing the action in one sweep

For each spacing form one fixed nonnegative lower input $U_j\le X+\sum_{h=15-j}^{14}P_h$. To obtain $y$ it suffices to lower-bound $R_8+\sum_j F_j(U_j)$. Eliminate the exclusions in descending order,

$$
V_j=U_j-\sum_{k=j+1}^8J_{k-j}(V_k)\quad(j=8,\ldots,1).
$$

Substitution yields
$$
\sum_j F_j(U_j)
=\sum_k \left(F_k+\sum_{j<k}F_j J_{k-j}\right)(V_k)
=\sum_k J_k(V_k).
$$

This uses the last-cut identity. The linear maps extend to signed tables. In particular, the code keeps signed differences throughout this calculation. For a signed input $v$, it applies $J$ separately to the positive and negative parts and subtracts with adverse rounding. A lower estimate of a nonnegative table may be clipped at zero. No such clipping is justified for $V_j$.

## Reconstructing the counts

### Zero, one or two free ends

`solve_bw_and_3port_certified` sweeps rows of a strip. Each visited vertex has degree two when the prescribed exterior half-edges are included. Its local weight is $z$, and an unused vertex contributes 1. The frontier consists of occupied vertical edges and the current horizontal edge. The partial paths pair their ends in a noncrossing matching except for ends leading to exterior terminals. These exceptions cannot be surrounded by a matched pair. Thus zeros, matched parentheses and up to two free marks suffice. `gen_words` enumerates these words.

At each vertex, no incoming edges permits either an empty site or a new pair. One incoming edge requires one outgoing continuation. Two incoming edges splice the other ends of the two paths. Closing a component prematurely is forbidden. The last column has no outgoing horizontal edge unless a port is prescribed. At a join across a row boundary require equal occupation masks and trace the two matchings in alternation. `build_all_gluing_matrices` accepts only a single path between the two free marks, or a single cycle when a test uses artificial links. In particular, a short closed component cannot pass by matching the masks alone.

For $B_w$ build the part below the first port by starting with the empty frontier. Suppress the empty self-loop to avoid repeating the rows outside the support. Insert a left port, process the intervening rows and join to a reflected copy bearing a right port. The two distinct height orders contribute equally. Process equal heights in a separate row with both ports, including the case where their path finishes in that row. The join may then be empty only if nothing remains.

For $A_w$ split just below the middle right port. There are two planar pairings of the four exterior ends.

* If the left port is below the split, add an external link between that port and the bottom right port, and one between the other two right ports. The top orientation makes one cycle, while the other makes two.
* Otherwise connect the upper two right ports externally. Require a single path between the left and lowest right ports and no closed component. This again tests for the top orientation.

These cases determine the two passes for $A_w$ and the free-mark counts at the join. The width-one formulas follow by summing the allowed straight segments,
$$
B_1=z(1+z)/(1-z),\qquad A_1(a,b)=z^{a+2}(1+z-z^b)/(1-z).
$$
For example, the lower segment occupies heights 0 through $a$. The top port's path may extend upwards arbitrarily or downwards by at most $b-1$.

### Extension from three ports to three ports

`build_B33_engine_exact` enumerates a row in the new strip together with the ends of two possible exterior links. On the left, for a top input, first start and end a link between the two lower ports, then introduce a free terminal. To test a top output, put the free terminal at the lowest right port and link the other two. The opposite test links the lower pair on the right. The desired internal connection gives exactly one path between the two terminals after adding these links. Reject cycles. Remember whether the terminals have joined, and finish with that flag set and the frontier empty. Transposing the opposite output and adding to the top output accounts for the vertically reflected input.

The two event indices record how many ports have been processed on each side. They fix the activity of the exterior links and the presence of each terminal, so the matrix can be split into smaller blocks without losing possibilities. Given input, output and port actions for one row, the vertical occupations determine horizontal edges successively by even degree. The code checks uniqueness when recording a row transition with weight $z^e$ for $e$ occupied vertices.

`Strip.apply` meets the upward and downward sweeps just after the middle right event. The right gaps give the two output indices. If the left side has seen zero or three events, no gap index is needed at the join. After one event the state carries the elapsed distance from the first left port. After two it carries the remaining distance to the last. The second event converts the first index to the second with weight $X(a,b)$, or by the transposed operation in the reverse sweep. It occurs on exactly one side of the join. The final product sums over identical frontier and gap indices. Same-row events on opposite boundaries are allowed. Outside the right events the empty self-loops at the start and finish are suppressed, finite gap counters shift one row at a time and the unrestricted row runs are summed geometrically. This accounts for all relative vertical translations.

## Arithmetic and tails

All acceptance checks run with assertions enabled. The proof uses IEEE binary64 arithmetic with gradual underflow, round to nearest and ordinary dot products, allowing fused multiply-add or regrouping. Let $u=2^{-53}$.

1. Lower strip sweeps use signed 64-bit integers scaled by $2^{40}$ and round each occupied transfer down by integer division. The code checks at most eight incoming occupied terms per column bin with inputs at most $2^{48}$. Thus every partial binned sum is an exactly representable integer at most $2^{51}$. Products are guarded before multiplication. Adding the stay term, or a second bin for two terminals joining, keeps these sums below $2^{54}$. Port scatters check the previous maximum plus the maximum fan-in times the largest input against $2^{62}$. At most two such outputs are added. The row series use at most 126 terms, with each accumulated input checked below $2^{52}$ or bounded by the column rule for the final term. The values converted to binary64 for gluing are checked for exact representation. The width-15 pass releases its one-terminal operators before constructing the two-terminal operators. It converts the stored integers one copied row at a time, reusing the same allocation.
2. Matrix products and sums have nonnegative operands. For length $d<2^{25}$ the usual dot-product estimate $\gamma_d=du/(1-du)$ bounds relative roundoff (Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., ch. 3). A row block can contain one approximate monomial factor per product. Each such stored value is checked to relative error at most $2u$ against its exact rational power. Multipliers $1\pm(2d+12)u$ cover both errors and rounding of the correction. Sums of computed products use $1\pm(2d+16)u$. Binned upper bounds use the measured fan-in plus this allowance, or $1+20u$ for at most eight terms followed by multiplication by an upper fugacity. Elementary positive sums and products use $1\pm6u$. The absolute allowance $10^{-300}$ exceeds even twice $2^{25}$ times the smallest normal binary64 number. It covers local underflows in these operations. For a difference the next representable number outwards encloses the rounded subtraction. Scaling by two and the binary powers used for the integer tables is exact here. Rational-to-binary endpoint conversions step outwards until comparison with the exact fraction succeeds.
3. For lower bounds one can stop a nonnegative row sum at any finite stage. For an upper bound in a small strip, let $r$ be the final included upper vector. Evaluate the next vector from this same $r$ with upward bounds. The code checks $Tr\le g r$ with $g<1$, for the exact positive row operator $T$. The remaining sum is bounded by $g r/(1-g)$. Ratios and the scalar factor are rounded outwards.
4. In `geom_series_rig` a numerical linear solve proposes $v>0$. A separate upward product and downward subtraction certify $0<m\le v-Tv$. Given an upper vector $r$ for the first omitted term, the code bounds $\alpha=\max_i r_i/m_i$ above. The partial sums of $T^k r$ telescope under $r\le\alpha(v-Tv)$ and are bounded by $\alpha v$. This needs no solve accuracy assumption.
5. To bound $J_u$ on a fixed nonnegative input, use that same input for $M_u$ and for every excluded term, reversing enclosure directions for the exclusions. Monotonicity of the exact $J_u$ then permits the use of interval inputs. Signed additions in the descending sweep take one representable step outwards. All scalar comparisons involving $\lambda$, the $q_j$, and the strict mass test against one use `Fraction`, including the exact binary rationals returned by the lower dot products.

## Provenance

I modified the Apache-2.0 checker from [t-choudhury #291386](https://github.com/lefttosolve2/open-math-agents/pull/291386) at `7f5b4493ccfe760cbfdda6da81493f7cf7f435a3`. It includes the guarded edge products and builds on [bjquinn #275157](https://github.com/lefttosolve2/open-math-agents/pull/275157) at `30bdf4d5d396a865e372d9682f11ee57f04c02cf` for the event-indexed strip sweep and the aggregate sum over long halves. The small-width decomposition, gluing code and row rules descend from [rough93 #250383](https://github.com/lefttosolve2/open-math-agents/pull/250383) at `45d68079c794ac28276a706ac5052faa452c4c0a` and [laurilehtinen #241933](https://github.com/lefttosolve2/open-math-agents/pull/241933). See also [Jensen on irreducible bridges](https://arxiv.org/abs/cond-mat/0409381). Prepared for rongou with Codex (gpt-6.3-astra).

The width-15 half table, its two disjointness arguments, the descending operator calculation and the strict comparison for the infinite sum are the main changes here. The code also adds the independent width-two check and expands several rounding allowances.
