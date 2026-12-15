# Uniqueness on the square lattice through activity 2.864

The enclosure for the hard-core uniqueness threshold is
**$2.864 \le \lambda_u \le 5.3506$**. The contribution is the lower
endpoint. It applies simultaneously to every $0<\lambda\le 2.864$.
The upper endpoint uses Theorem 1.1 of
[Blanca, Chen, Galvin, Randall and Tetali](https://arxiv.org/abs/1611.01115)
as allowed by the problem. Coexistence above 5.3506 suffices for this
upper bound on the supremum. The separate upper-bound calculation in
[#294570](https://github.com/lefttosolve2/open-math-agents/pull/294570)
is independent of this proof. The precise threshold remains open.

Run `python -I run.py` with the project requirements. It constructs
the geometry and the contraction witnesses from scratch. Extending the
radius to nine in the final band gives 6,315,439 wall/action pairs and
638,253 distinct sums. The checked reduction leaves 4,721,785 pairs
and 607,025 sums. Nonuniform slopes and a tighter signed curvature
estimate allow a finer final check within the replay budget.

## Attribution

Code and proof adapted under Apache-2.0 from 7fff-zip
[#294339](https://github.com/lefttosolve2/open-math-agents/pull/294339),
commit `30cb18af3a17a1a09e7bd77e0bfde7d2760f7e63`, which reached 2.8595.
That work extends TataSatyaPratheek
[#292843](https://github.com/lefttosolve2/open-math-agents/pull/292843)
and Ajaypal260 [#284547](https://github.com/lefttosolve2/open-math-agents/pull/284547).
The latter retained both rear diagonals and introduced signed intercept
correction on restricted domains and shared child sums. Earlier work
includes mrcoven94 (#283247), NotoriousPyro (#270994), MoistGavin
(#267469) and nikcron (#261465). The recursion uses the deletion-tree
idea of Weitz. Sections 1–3 retain much of the earlier argument.
Changes by rongou include the transition check and reduction, the
radius-nine search, the activity bands, the slope sets and the
curvature and rounding analysis in Section 4.

## 1. Finite regions and geometry

Use a finite box and condition on an admissible exterior. Remove the sites
forbidden by occupied exterior neighbors. In a remaining graph let $R$ be
the occupied to vacant probability ratio at a vertex, and put
$h=\log(1+R)$. Delete that vertex, visit its remaining neighbors in order,
and delete each after querying it. If $h_j$ are their messages at the times
of their queries, then
$$
 R=\lambda\exp(-\sum_j h_j).
$$
Indeed $R/\lambda$ is the probability after removing the vertex that all
its neighbors are vacant. Condition successively on their vacancies.
Unrolling this relation gives a tree of queries. We only need the initial
part of this tree well inside the box, with at least three extra lattice
layers free from boundary effects. There the only holes are due to previous
deletions.

In each nonroot call put the queried vertex at the origin and its parent
at $(-1,0)$. A wall records sites certainly deleted. Within graph distance
one in the original lattice and on $(-1,\pm1)$ the wall is exact, so that
unmarked sites there are available. Farther away it can omit deletions.
The root can use cyclic order. Its children have the parent and some
subset of the two rear diagonals deleted, with the opposite root neighbor
possibly omitted. The four initial masks cover these cases, with two identified by reflection.

Complete the second Manhattan shell by trying all additional deletions at
$(2,0),(1,\pm1),(0,\pm2)$. The remaining site $(-2,0)$ cannot be reached
in two steps through a live first neighbor. For the extra test in
`automaton`, each missing first neighbor other than the parent must have
at least one deleted neighbor on the second shell. In fact the previous
queries on the path are connected, and all earlier siblings removed along
it are adjacent to this path. Thus any such missing neighbor lies in a
connected set of deleted sites containing the distinct parent. The origin
is available and all the other neighbors of the missing site are on the
resolved shell. In particular an actual completion always passes.

The crop starts at the origin. At each round it adds all neighbors to the
reached set, notes the wall sites hit and removes them from the reached
set. It stops after the stated radius or the round hitting the wall budget.
It keeps the sites hit and both deleted rear diagonals, and chooses a
canonical reflection about the incoming axis. The budget always exceeds
three. All marked first neighbors and all marks reachable in two steps
via an available first neighbor therefore survive. The bit layout has an
extra layer of padding, including for the last neighbor expansion.

After resolving and cropping, query forward, up, down in the resulting
frame, skipping deleted neighbors. For each child, add the current site
and earlier neighbors to the deletions, translate and rotate into its
frame, and crop again. Every first neighbor of that child is the parent
or was reachable in two steps through it. Its rear diagonals were first
neighbors of the parent. Their new status, including earlier siblings,
is known exactly. Thus the invariant holds inductively. A discarded
faraway mark is only forgotten. It never asserts availability.
Permuting the terms of an already constructed sum does not alter it.
The loop over the growing list of states exhausts these transitions.
The code also checks that all scenarios at any state have the same
number $d$ of children.

### A smaller graph for the calculation

Start with one color for all walls and a separate symbol for missing
children. Each pass refines a wall's color using its previous color and
the **set** of its actions. An action is the sorted triple of child colors,
including missing slots. Repeated actions are irrelevant for a maximum.
Repeated children inside one action count with their full multiplicity.
The colors refine a finite partition, so their count eventually stabilizes.

It suffices to exhibit a map from walls to classes preserving all required
actions. Assign the potential of a class to every wall in it. If every
action of a wall maps to some action of its class, a bound for the latter
covers the former. No converse or optimal reduction is needed.

`collapse` directly checks this certificate. It compares every projected
child triple to the triple indexed by its action label. It also checks
that every original pair (wall, action) maps into the retained relation,
by looking up the key $cN+a$ in a strictly increasing array, with class
$c$, action index $a$ and $N$ distinct projected actions. The key fits
in 64 bits since there are fewer than a million walls and three million
actions. Equal-length integer rows are compared as byte strings only to
suggest groups. The final tests use integer values. The degree check
is on the reduced data.

## 2. One inequality for a band

Take a band $L\le\lambda\le A$ with $\lambda>0$. Write
$t=\log(1+\lambda)$, $T=\log(1+A)$, and use the coordinate $x=Th/t$.
Then $0<x\le T$. Define
$$
 p_t(x)=1-e^{-tx/T},\qquad
 S_t(x)=\frac{T}{t}\log\frac{e^t-1}{e^{tx/T}-1}
       =\int_x^T\frac{dz}{p_t(z)}.
$$
The sum of child coordinates is $S_t(x)$ and the absolute derivative
with respect to **each** child coordinate is $p_t(x)$. At fixed $x$,
$S_t$ decreases with $t$ while $p_t S_t$ increases. The latter is the
integral of $p_t(x)/p_t(z)$, whose logarithmic derivative has the sign of
$f(tx/T)-f(tz/T)$ for the decreasing function $f(y)=y/(e^y-1)$.
Consequently $S_T(x)\le S_t(x)\le dT$, so the closed domain used for
degree $d$ can be taken to be
$$
 I_d=[\log(1+A/(1+A)^d),\,T].
$$
This includes the singleton $I_0$. A leaf's derivative vanishes but its
message still matters in sums.

For the four bands starting at zero the program uses the following parameters.
The crop budget applies to each complete layer, counting all distinct hits so far.

| Upper activity $A$ | $D$ | Radius | Budget | Raw walls | Classes |
|---:|---:|---:|---:|---:|---:|
| 2.6 | 1 | 5 | 6 | 2,138 | 1,674 |
| 2.8 | 16 | 6 | 7 | 17,166 | 12,805 |
| 2.841 | 120 | 7 | 7 | 81,463 | 59,908 |
| 2.864 | 200 | 9 | 7 | 310,672 | 227,900 |

Write $\rho=1-1/D$. The program checks
$(1+L)^D\ge(1+A)^{D-1}$ in rational arithmetic with $L$ the preceding
endpoint. Thus $t/T\ge\rho$, and concavity gives $p_t\ge\rho p_T$.
The first band allows arbitrarily small positive activity.

For each state $i$ let
$$
 g_i(x)=\min_u\{F_{iu}+u x\},\qquad
 B_{iv}=\max_{\text{scenarios of }i}\sum_{j\text{ child}} F_{jv}.
$$
Here $u,v$ are slopes on the same finite grid.
For every common slope $v$, the sum of child potentials is bounded by
$B_{iv}+v S_t(x)$. Set $P=p_T$ and $S=S_T$. For $B=B_{iv}$ put
$\bar B=\max(B,\rho B)$. We have
$$
 p_t(x)\sum_j g_j(x_j)
 \le \max\bigl(0,P(x)(\bar B+v S(x))\bigr).
$$
For $v\ge0$ use $p_t B\le P\bar B$ and $p_t S_t\le PS$.
For $v<0$, first use $B+v S_t\le \bar B+v S$, then use $p_t\le P$
when the upper bracket is positive. Rounding $\bar B$ upward is safe.

For each cell of $I_d$, the verifier picks a single $v$. It proves that
the right side is at least $\eta=12/(mZ)$ below **every** affine
function $F_{iu}+u x$, where $Z=10^6$ and $m$ is the accepted slope
denominator for this band. For degree zero it also checks the endpoint
$T$. Hence $g_i\ge\eta$ everywhere on its domain, and
$$
 p_t(x)\sum_j g_j(x_j)\le g_i(x)-\eta.
$$

## 3. Why this implies uniqueness

There are finitely many continuous potentials on compact domains with a
common finite maximum $M$. Interpolate the normalized messages linearly
at depth $k$ in the common initial query tree of two boundary conditions.
Recompute all earlier levels. All coordinates stay in their stated
domains by the sum identity and $0\le x_j\le T$. Measure the speed at a
site by $|\dot x|/g_i(x)$. It is at most $T/\eta$ at the frontier, and
at any nonroot site with children it is at most $1-\eta/M$ times the
largest child speed. Leaves have zero speed below the frontier.
The root costs at most a fixed factor $4M$ in ordinary coordinates.
Integration shows that boundary variation in the single-site marginal
tends to zero as $k$ grows.

For joint laws, order occupations upward on even sites and downward
on odd sites. Couple the finite-box heat baths using the same random
site and uniform random number to update them. A site is occupied with
probability $\lambda/(1+\lambda)$ if all neighbors are vacant, and zero
otherwise. This update preserves the order, so all exterior choices are
bracketed by the two checkerboard exteriors. The common empty start is
admissible. The finite chains converge by detailed balance, irreducibility
through the empty state and a self-loop. In an ordered coupling of the
limiting laws, disagreement on any fixed set is bounded by the sum of
the extreme single-site differences there. This goes to zero. Conditioning
infinite Gibbs measures on the exterior now gives equality on every
cylinder. Existence follows by a diagonal limit of finite-volume measures,
since each finite conditional Gibbs identity is local.

## 4. Exact replay

The search can suggest arbitrary integers. `warm_start` transfers a
trial table to a finer grid by interpolation. The iteration replaces
the table with its required bounds for a while, then only raises entries. Only `T <= F` entrywise
in `certify` accepts a table. Here the code variable `T` is the required intercept
table. In each grid the slopes are $u=a/m$ for a subset of integers $-2m\le a\le4m$.
Intercepts and the child sums are in units $1/(mZ)$. A missing slot uses
a zero row. The maximum over scenarios is exact and the signed correction
adds $\lceil\max(0,-B_{\rm int})/D\rceil$ to the integer sum.
Consecutive differences divided by slope spacings suggest slopes in `choose`. No convexity or
optimality of that choice is assumed.

Use rational odds $r$ including every domain cutoff. At a knot,
$x=\log(1+r)$, $P=r/(1+r)$ and $S=\log(A/r)$.
The arrays `h,p,s` are lower bounds scaled by $Z$. The error for `p` is
less than one unit. For a logarithm reduce by powers of two into $[1,2]$
and sum $2\operatorname{atanh} z$ through degree 31 with
$z=(y-1)/(y+1)$. There are at most 17 such terms including repeated
$\log 2$ evaluations. Each omitted tail is bounded by
$2(1/3)^{33}/(1-1/9)$. Including the final floor gives an error below
two scaled units.

Let $b$ be the corrected integer sum and let $j$ be the selected slope
numerator. We need an upper bound on
$H=P(b+j Z S)$ in integer units. At a knot `val` is $b+j\,s+2|j|$,
an upper bound on the bracket. Multiply by `p+1` if positive and by
`p` otherwise, then divide by $Z$. Inside a cell,
$$
 -H''=(1-P)(b+j Z S+j Z/P).
$$
Here $S$ decreases and $P$ increases. Take the larger of the two
endpoint upper estimates $j\,s+2|j|$ for $jZS$. For $jZ/P$ take
$jZ^2/p_{\rm left}$ for $j\ge 0$ or $jZ^2/(p_{\rm right}+1)$ for
$j<0$, with $p$ the scaled integer floor. `curv` adds the floor of
that term plus one. If $C$ is
$$
 1+\left\lfloor
 \max(0,b+\mathrm{curv})(Z-p_{\rm left})/Z
 \right\rfloor,
$$
then $-H''\le C$ everywhere in the cell. In particular we keep the
negative contribution of the reciprocal term when the slope is negative.

For cell width $w$, the chord plus $Cw^2/8$ bounds $H$ above by
convexity of $H(x)+Cx^2/2$. The integer
$W=h_{\rm right}-h_{\rm left}+2$ bounds $Zw$ above. Thus
`w2` $=1+\lfloor 8W^2/Z\rfloor$ bounds $64Zw^2/8$ above.
The endpoint product with the signed rounding described above is
divided by $Z$ with floor. To both endpoints add
$2+\lfloor C\cdot\mathrm{w2}/(64Z)\rfloor$ to cover curvature and both
floors. At each knot take the maximum of zero and the bounds for
incident cells. Its linear interpolation dominates both $H$ and zero
on each cell, even when adjacent cells use different slopes.

Discard knots below the exact domain cutoff, itself included as a knot.
For each parent numerator $a$, maximize the remaining knot values minus
$a\,h$. Add $2|a|$ to cover the error in subtracting $aZx$ and 12 more
units for the strict margin. If this is at most the stored intercept,
the corresponding affine function dominates the cell bounds with the
required margin, by linearity. At $d=0$ the retained knot is $T$ and
the sum over children is empty.

All proof arithmetic fits. The program checks $|F_{\rm int}|<310000000$.
Three-term sums have magnitude below $930000000$, and consecutive
differences below $1860000000$. Signed corrections and differences
therefore fit int32. Indices and counts are much smaller. The endpoint
and curvature products use int64. With $|j|\le120$, `p` at least 35000,
`s` below $4500000$ and `h` below $1500000$, the bracket has magnitude
below $1.5\cdot10^9$, the curvature bound below $5\cdot10^9$ and
the product with $Z-p_{\rm left}$ below $5\cdot10^{15}$. As
$W<10^5$, `w2` is at most 80001 and its product with $C$ is below
$4.1\cdot10^{14}$. The knot bounds are checked below
$1.1\cdot10^9$ before casting. The discarded-knot sentinel is
$-1.1\cdot10^9$. Subtracting a line of magnitude below $1.8\cdot10^8$
and adding the margins still fit int32. A discarded knot cannot win
against the nonnegative bound at a retained knot.
