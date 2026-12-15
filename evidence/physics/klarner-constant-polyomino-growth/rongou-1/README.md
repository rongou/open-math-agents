# Keeping more information across strip boundaries

For [fixed polyominoes](https://lefttosolve.com/physics/p/klarner-constant-polyomino-growth)
I obtain **$4.00253\le\lambda\le 4.15667$**. The upper endpoint is
0.00028 below the proposal in [#295757](https://github.com/lefttosolve2/open-math-agents/pull/295757).
The other endpoint uses the published [Barequet–Rote–Shalah lower bound](https://page.mi.fu-berlin.de/rote/Papers/pdf/Lambda-4.pdf).
The exact value remains open.

The estimate uses two counting arguments, according to the perimeter.
For small perimeter I retain the FIFO code. For large perimeter I count
pieces in overlapping strips. Actual returns to a strip cannot collect
sites that would have been taken during an earlier visit. I keep more
of these restrictions in four ways.

1. Across a gap of two vacancies, the first visit can block the next
   run's attachment even when the intervening interior site is absent.
   A tenth endpoint type records that case. It affects both directions
   of the scan and the bound for arbitrarily long runs.
2. On a return near a previously visited run of at least two sites,
   either its nearer end was supported or one more position in the
   adjacent row is unavailable. I count the excluded leaves for the
   two possibilities separately.
3. I propagate deductions for a piece with a single further run through
   three passes, retaining the option to take advantage of the next
   attachment in each pass.
4. I apply the monotone column maps seven more times starting from
   the two verified supersolutions, including the checking application.
   This reduces the slack introduced to find the supersolutions.

A polyomino is a finite, nonempty edge-connected set of squares
in the integer grid. Identify translates, retaining distinct rotated
and reflected shapes. Write $n$ for area, $P$ for the number of
exposed unit edges including holes, and $\rho=803/500$.
We bound counts separately for $P\le\rho n$ and $P>\rho n$.
All claims about growth of a subclass mean limsup of nth roots.
The full limit is Klarner's constant by the concatenation inequality
in the brief.

## Prior work and attribution

I adapted the Apache-2.0 verification program and the corresponding
parts of this proof from [green87945, #295757, revision 38f8e3e](https://github.com/green87945/open-math-agents/tree/38f8e3e61c9a45fb23251ce493ebe251c7f34645/evidence/physics/klarner-constant-polyomino-growth/green87945-1).
That contribution supplies the perimeter code, the earlier attachment
and reflection arguments and the basis of the strip arithmetic.
It extends the strip method in [mrcoven94, #649](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/649)
for the same mathematical problem in the other track. The earlier
implementation is [revision 80b01e5](https://github.com/mrcoven94/left-to-solve-biology/tree/80b01e59f525cc0d8cc22b3df442ce5c95d9b239/evidence/klarner-constant-lattice-animals/mrcoven94-5).
It builds on the strip construction of mrcoven94
([#416](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/416),
[#478](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/478),
[#576](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/576),
[#608](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/608))
and the packed transfer and perimeter split of
[TheBeems #400](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/400).
Further antecedents include woud420, lucasfreund2-cmd and darbybailey
as credited in those contributions.

No computed strip sum or vector is supplied as input.
The proof uses the actual integer tests performed during this run.

## A FIFO code for small perimeter

Set $s=6180339/10^7$ and $t_0=2s$. We will prove
$$
  \sum_A s^{n-1+P} t_0^{-2-P/2}\le1.
$$
The important choice is to process occupied cells in discovery order.
This lets us trade information already available at discovery for a
bound on the cost of later queries.

Translate the lexicographically first cell to zero, declare it occupied,
and enqueue it. Pop the first queued cell, query its as yet unlabelled
neighbours in fixed compass order, and label them as soon as each answer
arrives. Append each newly occupied cell to the queue. Stop when the
queue empties. Connectivity gives recovery, and the decision strings
are prefix-free.

At a query write $k,b$ for the numbers of already labelled occupied
and vacant neighbours of the queried site. Thus $1\le k\le4$ and
$0\le b\le4-k$. Give vacant and occupied answers the respective raw weights
$$
  s^k,\qquad s^{1+b}t_0^{\max(0,k-2)},
$$
dividing both by $t_0$ when $(k,b)=(1,0)$. Call the latter queries plain, as their weights are equal before the following adjustment.
There is one obstruction to using these weights directly. A site with all
four neighbours known occupied has total weight
$A_4=s^4+st_0^2>1$.

We pay for that query in advance. Just before querying $y$, reserve
every unlabelled neighbour $x$ of $y$ with its other three neighbours
already known occupied. Such a site will be queried because it touches
the occupied set. At that query its total raw weight is $A_4$ if $y$
is occupied and $B_4=s^3+s^2t_0$ if $y$ is vacant. Multiply the two
raw weights at $y$ by $B_4^r,A_4^r$, respectively, where $r$ is the
number reserved now. When each reserved site is queried divide its
weights by the corresponding prepaid factor. All its neighbours are by
then labelled, so it makes no further reservations. Reservations are
unique, since $y$ was the last unlabelled neighbour, and every $(4,0)$
query was reserved at its last neighbour's discovery.

The adjusted weights at a reserved site sum to one. For unreserved
sites, `coding_bound` checks in exact fractions that
$$
 s^k B_4^r+s^{1+b}t_0^{\max(0,k-2)}A_4^r
 \le t_0^{[(k,b)=(1,0)]}
$$
for all $1\le k\le3$, $0\le b\le4-k$, $0\le r\le4-k-b$.
Consequently the products along terminating strings sum to at most one,
and on each string the prepayments cancel.

Treating $t_0$ as a separate factor, the exponent of $s$ before the plain divisions is
$n-1+P$. Every occupied discovery contributes one, and every
occupied-vacant edge is charged at its later endpoint's discovery.
Let $M$ count occupied discoveries with $k\ge2$. When such a cell is
processed, exactly its $k$ earlier discovered occupied neighbours
have preceded it in the queue. Any unlabelled neighbour has a direction
perpendicular to one of these earlier neighbours. Shifting that earlier
neighbour by the query direction gives a second labelled neighbour
of the query, so the query is never plain. For $k=1$ only the forward
direction can be plain by the same reasoning. Including four possible
plain queries at the origin gives $F\le n+3-M$.

Every internal edge contributes once to the sum of $k$ over occupied
discoveries. Hence the extra exponent of $t_0$ before the plain divisions is
$$
  \sum_{\rm occupied}\max(0,k-2)
  =2n-P/2-(n-1)-M=n+1-P/2-M.
$$
Subtracting $F$ proves the claimed lower bound on each product and thus
the series inequality. For $P\le\rho n$ the exponential growth rate is
at most $s^{-1-\rho}t_0^{\rho/2}$. We use $\rho=803/500$.

The resulting rate for this class alone is less than $4.154626$.
Use $\beta=0.29112$, $Q=1.13292$, $b=0.291154$ for the other class.
The marked scan uses $b$ to test its infinite tail. Actual seam
payments use $\beta$. All decimal constants are rational.

### An exact form of the perimeter estimate

The same argument gives a simple series inequality with the golden
ratio $\varphi=(1+\sqrt5)/2$. Independently of the strip calculation,
$$
 \boxed{\displaystyle\sum_A \varphi^{-n(A)}
              (2\varphi)^{-P(A)/2}\le 4\varphi^{-3}}.
$$
Indeed take $s=1/\varphi$ for this paragraph. Then
$A_4=5s-2$, $B_4=6s-3$. The slack in the displayed local
inequality above, reduced with $s^2=1-s$, is as follows.
Entries in each row are ordered by $r$ starting at zero.

| $(k,b)$ | slacks |
|---|---|
| $(1,0)$ | $0,\ 18s-11,\ 117-189s,\ 2230s-1378$ |
| $(1,1)$ | $0,\ 2-3s,\ 2s-1$ |
| $(2,0)$ | $0,\ 5-8s,\ 115s-71$ |
| $(3,0)$ | $0,\ 0$ |

All are nonnegative by $0.6180339<s<0.6180340$.
For each omitted row increasing $b$ from the last listed row
with the same $k$ only reduces the occupied term and the range
of $r$. The root constant in the sum is $s(2s)^2$.
In particular two additional exposed edges, at fixed area,
reduce a shape's guaranteed mass by a factor of $2\varphi$.
The executable uses the slightly smaller rational $s$ above so
it need not represent any algebraic numbers.

## Strip decomposition and edge weights

Use $W=16$, $D=W-1=15$. Place the lowest occupied row at a chosen
height in $0,\ldots,D-1$. The strips are the closed bands between
successive seam rows $y=kD$. On a seam a run is a maximal horizontal
interval of occupied cells.

Take the component of the leftmost lowest cell in the strip from 0 to
$D$ as the root piece. Visit all its cells. Every newly visited seam run
calls the strip across that seam. For a call on $R$, take the component
of $R$ within the new strip using only $R$ and cells still unvisited.
Visit the piece, marking $R$ in it. This can be just the mark. Recursively
process its new runs before returning. Use the lower seam first. On a
seam with no mark proceed left to right. On a marked seam treat the mark
as already processed, then go outwards on the left from nearest to
farthest, then likewise on the right. The mark never calls back.

Horizontal edges ensure by induction that a run is first taken in full.
Each new run causes just one call and the procedure terminates. Interior
cells cannot leave an unvisited neighbour within their strip. On seams
the call covers every remaining neighbour on the other side. Thus no
edge joins the final visited set to another occupied cell outside it.
Connectivity gives full coverage. Record pieces up to horizontal
translation with their marks and ordered children. The shared run fixes
each child's displacement and strip. Taking the union reconstructs
the animal, so this is injective for each placement.

For each interior site of row $i=1,\ldots,D-1$ pay $z_i$. For each
horizontal occupied edge on that row pay $h_i$. For each vertical
occupied edge from row $i-1$ to $i$ pay $v_i$, $1\le i\le D$.
All prices are positive and symmetric under vertical reflection.
Pay $\beta^l/Q$ once for a seam run of length $l$, at its mark.
This defines the actual placement weight. In summing piece trees, count
the interior sites and the indicated edges present within each piece.
Every edge between two interior sites belongs to exactly one piece
by the component rule. A vertical edge incident to a seam occurs at
most once since its interior endpoint occurs only once. It might be
missing, but $v_1=v_D=t\le1$. Omitting it only increases the weight. Below we restore a subset of
these missing payments. Every restored edge must be absent from all
pieces, and we must charge it only once.

Put
$$
B=\prod_{i=1}^{D-1}h_i\prod_{i=1}^D v_i,\qquad
J=\beta B\prod_{i=1}^{D-1}z_i,\qquad K=QB .
$$
Across all $D$ phases and both the original and transposed orientations,
each cell receives every site price twice, including $\beta$. Each
internal edge receives the product $B$ once, since it is horizontal
in one orientation and vertical in the other. There are $2n-P/2$
such edges. Horizontal and vertical run counts sum to $P/2$ by counting
their exposed end edges. Thus the product of the $2D$ actual weights
is $J^{2n}K^{-P/2}$. If each placement sum is finite, arithmetic
mean bounds geometric mean for each animal. Summing gives
$$
\sum_A J^{n/D}K^{-P/(4D)}<\infty .
$$
For $0<K\le1$ the growth rate for $P>\rho n$ is at most
$J^{-1/D}K^{\rho/(4D)}$.

## Passing a restriction to the next call

At each end of a run, distances are measured outwards in columns from
that endpoint, which is at distance zero. All observations are local to
one piece. Let $S_d$ and $I_d$ denote occupancy at distance $d$ on the
seam and on the adjacent interior row, respectively. A gap is short
if the nearest run has one or two intervening vacancies. Otherwise
the end is wide, including when there is no such run.

For a run making a call, its first end faces the mark on a marked seam,
or left on the other seam. The second faces the opposite way. At the
first end a short-gap neighbour is already processed. At the second
end a short-gap neighbour will be processed later. Use the following
indices for the two ends, called $i,j$ respectively. The tests and
multipliers in the table concern the corresponding end of the child's
mark. The seam price array is $p=\texttt{pr}$ with $p_0=1$.
A wide parent end uses index zero if $I_2+2I_3=0$, otherwise
$2+I_2+2I_3$.

| Index | Parent description | Required child vacancies | Extra multiplier |
|---|---|---|---|
| 0 | wide | none | 1 |
| 3 | wide | $S_2$ | $p_7/p_2$ if $S_3=1$, else 1 |
| 4 | wide | $S_3$ if $S_2=0$ | 1 |
| 5 | wide | $S_2,S_3$ | 1 |
| 1 | first, gap one | $S_2,S_3,I_2$ | 1 |
| 2 | first, gap two | $S_2,S_3,S_4,I_3$ | 1 |
| 6 | second, gap one | $S_2,S_3$ | $t^{I_2}(p_7/p_1)^{[I_1+I_2>0]}$ |
| 8 | second, gap two | $S_2,S_3,S_4$ | $t^{I_3}(p_7/p_2)^{I_2}(p_9/p_2)^{(1-I_2)I_3}$ |
| 7 | restricted first, either short gap | $S_2,S_3,I_0,I_1,I_2$ | 1 |
| 9 | restricted first, gap two | $S_2,S_3,S_4,I_0,I_1,I_3$ | 1 |

Here are the reasons for the tests.

* Each $S_1$ is automatically vacant. A parent interior bit prevents
  the child from adding the corresponding seam site. It would have
  joined the parent. For index 4 we deliberately relax this to
  forbidding a gap of exactly two vacancies. A child run starting at
  distance 2 is allowed even when it continues through distance 3.
  This only enlarges the sum and matches the restart tests in the code.
  At a short gap of size $r$, the neighbouring seam
  site at $r+1$ and both sites immediately beside it cannot be newly
  added by the child. They would be part of an already visited run.
* On the first side of such a gap, the neighbour's previous call has
  already taken any available interior neighbour at $r+1$. If that
  run was the mark, the piece that supplied the mark already covered
  that side. This gives the interior vacancy for index 1 or 2.
* Suppose two successive ordinary runs face across a short gap of
  size $r$. In the earlier run's child, look at the interior cell at
  distance $r$ towards the later run. If occupied, it lies one column
  before the later endpoint. The later child cannot use this cell or
  either horizontal neighbour. Any occupied sites among the three
  would already be visited by the end of the earlier call. This gives
  index 7 on the later run, dropping any other restrictions from the
  first end except those displayed. The multiplier on the earlier
  child accounts for replacing $p_r$ by $p_7$ in the later price.
* For a one-vacancy gap there is another way to trigger 7. If
  $I_2=1$ in the earlier child, then the later child loses its
  $I_0,I_1$ by occupation and horizontal adjacency. Its $I_2$ is
  already unavailable by the ordinary first-side rule. Both triggers
  together cause just one change of price.
* For a gap of two, put the earlier endpoint in column zero and
  the later one in column three. If the earlier child includes
  its interior site in column three, the later child cannot use
  that site or its horizontal neighbour in column two. Moreover
  the interior site in column zero has already been taken if
  occupied. In coordinates of the later child these are precisely
  $I_0,I_1,I_3$. The seam restrictions of index 2 still hold.
  If the stronger trigger for 7 already fired we keep 7 alone.
  Otherwise this gives index 9, with $p_9/p_2$ paid by the
  earlier child. The two price adjustments are mutually exclusive.
* For either gap, $I_{r+1}=1$ in the earlier child witnesses a missing
  vertical edge to the later run. That seam site has been visited in
  the parent and is absent from this child, while the interior site
  belongs only to this child. Hence this edge has no payment within a
  piece. Restore $t$ here. The interior site determines the child and
  the side of the mark, so no other such restoration can use this edge.
* When the earlier run is the mark, there is no sibling call at that
  run. Usually we keep the default index 1 or 2. For incoming index 3
  we know that the piece supplying the mark contained the interior
  site two columns out. If $S_3=1$ in the present piece, its next run
  starts across a gap of two. Its call back to the supplying strip
  must avoid that interior site and both horizontal neighbours. Any
  occupied ones would have been visited when the mark was supplied,
  or earlier. Thus the first index on this new run can be 7, giving
  the $p_7/p_2$ multiplier. This observation applies on either end
  of a mark.

Each test in the table concerns sites in the child piece itself. A
site missing from the child can of course be in some other piece.
The restoration argument only uses occupancy that is actually recorded.

Brackets around a condition denote its zero or one indicator.
Write $d=\texttt{discount}$ and
$$
A(1)=a,\quad A(l)=ag e^{l-2}\ (l\ge2),\qquad
X(l,i,j)=A(l)p_i p_j d^{[l=1]([i\in\{1,2,7,9\}]+[j\in\{6,8\}])}.
$$
The ordinary weight of a piece is its site and edge payments times
$X$ for each run other than the mark, using the default first codes
(without 7 and 9). The mark itself has no run payment in this weight. Let
$H(l,i,j)$ sum ordinary weights of connected strip sets with one
bottom run of length $l$ marked starting at column zero, imposing the
two tests with the first end on the left, including the table's extra
multipliers. There are no endpoint restrictions at the root. In the new table $p_2=0.7833$, $p_8=0.793(0.782/0.7833)$
and $p_9=0.58$. This keeps the ordinary gap-two product unchanged.
All entries are exact fractions in the program.

A first sufficient condition is a
finite unmarked ordinary sum modulo horizontal translation together with
$$
\beta^l H(l,i,j)\le Q X(l,i,j) \qquad(l\ge1). \tag{1}
$$

We will weaken (1) below. To see its sufficiency, orient a call's mark at the bottom by reflection.
A short gap between two ordinary runs has a factor $p_r p_{4+2r}$
and a factor $d$ for each incident singleton, regardless of which run
comes first. Before the table multipliers, a short gap incident to the mark has only $p_r$ and
the possible singleton discount for the other run. Wide factors are
independent of order. Hence reversing a seam's processing direction
under reflection leaves the product unchanged, with the boundary tests
reflected as well.

Induct on allowed tree depth. For a given piece, sum over children
retaining the indicated tests and the rules triggering indices 7 and 9. We
may drop all other consistency checks. On each outward list of runs
sum from last back to first. Once the later subtrees are bounded by
their $X$ prices, a triggering observation changes the next price by
exactly $p_7/p_r$ or $p_9/p_2$, since its singleton exponent is unchanged. Thus
the sum for the current call, including that possible factor, the
restored edge price and any index 3 adjustment on its own children, is at
most $\beta^l H(l,i,j)/Q$ by the bound at smaller depth on its own
descendants. This is bounded by (1), for every incoming restriction.
The last run has no pending neighbour. At depth one the same bound
holds by retaining only pieces with no new runs. The root is therefore
bounded by the unmarked sum. Nonnegativity lets the depth tend to
infinity, proving the required finiteness.

## Reflection and the weight of a scan

Only ordinary runs receive the following changes. Move all wide-end
prices to the right by squaring right wide prices and omitting left
ones. Move the singleton discounts to the left by squaring those on
the left and omitting those on the right. Leave gap prices and the
table's tests and multipliers unchanged. Call the resulting marked
sums $H^{\ast}(l,i,j)$. For each piece, the geometric mean of its modified
weight and that of its horizontal reflection with exchanged tests is
the desired weight. Restore the mark's location by translation. Thus
$$
H(l,i,j)\le\tfrac12(H^{\ast}(l,i,j)+H^{\ast}(l,j,i)). \tag{2}
$$
The same argument applies without a mark.

### Estimates for calls back into a strip

Write $U_{lij}$ for the scan's upper bound on the arithmetic mean
in (2). Replace it by one for a singleton with $i\in\{7,9\}$, checking that
the original bound is at least one. Its only possible piece is the
mark, since its adjacent interior site is forbidden. Use
$$
D_{lij}=\frac{\beta^l U_{lij}}{Q X(l,i,j)},\qquad
R_{lij}=\max(0,1-D_{lij}).
$$
The code uses these ratios through length eight. In this section
a price includes the entire subtree rooted at the indicated mark.

The induction is on the number of permitted levels. Suppose the $X$
bound has been proved at all smaller depths. An ordinary child can
therefore use $X$ and can also use $XD$, since the latter estimate
only requires $X$ on its own children. This gives the price
$X(1-R)$. At depth zero the available sum for a required child is
zero. The following refinements apply only when the current piece
has **exactly one** ordinary run, on the same seam as the mark.
Thus the child has an outward wide end and no pending sibling.
For every other piece keep the original $X$ majorant and (2).

Place the ordinary run to the right, starting at distance $r$ from
the right endpoint of the mark. The incoming test at this endpoint
is $j$, which may be either kind of index after reflection. The
ordinary run has length $m$, outer index $o$ and inward index $k$.
In the short cases $r=2,3$ use $k=r-1$ except for $j=3,r=3$,
where $k=7$. This absorbs the table multiplier $p_7/p_2$.
For $r\ge4$ use both wide codes from the two interior masks.
The following facts permit further bounds.

* If $j=1,6$ let $s=2$, and if $j=2,8$ let $s=3$. There was a
  visited seam cell at distance $s$ in the piece supplying the
  mark. For $r-s=2$ or 3 we can use an alternative inward test
  $k'=r-s-1$. In the strip to which the sole child returns, the
  visited cell and its horizontal neighbors cannot be newly taken.
  Its adjacent interior cell was visited already if occupied,
  because the supplying piece covered that side. These are exactly
  the required vacancies for the alternative code. No other
  multiplier is required on this end. Use the smaller of the
  ordinary price and $X(m,k',o)D_{mk'o}$. In particular the latter
  estimate uses the full one-step ratio, with no truncation at one.
  Only the local tests have been established for this alternative.
  No subsequent inference about an actual sibling is made from it.
* For $j=4,5$ the supplying piece contained the interior site at
  distance three. For $r=4,m=1$ the returning mark's interior
  neighbor is therefore unavailable by horizontal adjacency.
  Only the singleton piece is possible, with price $\beta/Q$.
  For $j=4,r=2$ the same conclusion holds when $m=1$. When $m>1$
  this latter case is impossible because the seam site at distance
  three would have joined the supplying piece. These are valid
  deductions even though the main scan deliberately allows a
  restart at two to continue through three for index 4.
* There are two optional refinements. If $j=0$ and the supplying
  piece had its distance-one interior site occupied, then for
  $r=2$ the returning child loses $I_0,I_1,I_2$ by occupation
  and horizontal adjacency. Its mark already loses $S_2,S_3$.
  We may replace first code 1 by 7. Separately, for $j=1,2$
  if the run supplying the neighboring seam site at $s$ had
  length at least two extending away from the current mark,
  there was a visited site at $s+1$ too. A restart at $s+2$
  is then impossible by horizontal adjacency.

In each use of horizontal adjacency, an occupied neighbor either
was visited earlier or joined the component when the indicated
site was taken. For the revised price with code 7 we need only
the code 7 tests, since neither extra assumption concerning a
neighboring seam run is made at that end. The deductions for codes
1, 2, 6 and 8 concerning the supplying piece are used only for
actual short gaps. They do not depend on the choice of scan direction.

### Three successive bounds for returning pieces

For each of the three passes, `reflection_gain` takes a subset of
connected pieces with just the mark and one further run on the same
seam. Clip the strip to heights 13, 13 and 14 respectively (bottom
row zero included). No correction is used for a first index 9. That type is checked
by the upper scan directly, including the exact single-site case.
All positive row indices retain their original interior prices. Use lengths $1\le l,m\le8$. Write $u=p_k$ for a wide inward
end and $v=p_o$ for the outer end. Let $P$ be the selected upper price
of the sole child. With the interior charges and the mark's other
test factors left outside, subtract the following quantity from the
directional arithmetic mean.
$$
\begin{cases}
A(m)p_k(1+(d^{[m=1]}v)^2)/2-P,&r=2,3,\\
A(m)(u^2+v^2)/2-P,&r\ge4.
\end{cases}
$$
The first mean uses directional factors 1 and $d^{2[m=1]}v^2$,
the second $u^2$ and $v^2$. In each case the original $X$ price
is their geometric mean times the common factors. Taking the minimum
with any further upper price keeps the saving nonnegative.
For an impossible configuration take $P=0$. The computations for
a left-hand child exchange $i,j$. The two subfamilies are disjoint.

In the first pass start with $P=X(1-R)$, applying the alternative
test and singleton bounds above. The `trigger` term computes the
additional saving for the optional distance-one observation, namely
the positive part of the current price minus
$X(m,7,o)(1-R_{m7o})$. The `impossible` term saves exactly the
remaining price after the alternative test for the optional longer
neighbor. Each extra saving uses the same paths as the corresponding
ordinary correction. The code applies the first optional term at
the outward end of the incoming mark and the second at its inward
end, hence these corrections refer to disjoint families.

Let $G$ be the sum of the two directional savings including any
applicable optional terms, rounded down as described below. The
resulting upper estimate for that call is
$\beta^l(U_{lij}-G)/Q$. In the code `revised` converts it to a rebate
by dividing by $X$ and subtracting from one, clipped below at zero.
For a singleton with first code 7 or 9 keep the exact estimate throughout.

In each of the next two passes use the previous bounds for the
actual sole child, indexed also by the available information at
the two ends. Retain the maximum with zero when turning an improvement
into a rebate. At an actual short gap facing test zero, the present
mark is itself the neighbouring old run. Its length and support
determine which improvement below applies. At a wide restart the
alternative bounds still use only the local information about the
intervening run and the first pass's excluded leaves. The impossibility
and singleton cases for indices 4 and 5 continue to apply.

In a later pass the optional trigger at distance two must deduct
only what remains after any support adjustment. At fixed child length,
outward index and outward adjacent bit let $r_*$ be the smallest
remaining fraction of $X$ among the longer, supported and jointly
longer-and-supported cases for first index 1. Each case is computed
separately. Let $r_7$ be the remaining fraction for first index 7.
The additional saving in units of the original price is at least
$\max(0,r_*-(p_7/p_1)r_7)$. Indeed the actual remaining fraction
is at least $r_*$ among the bounds used for these three cases.
If only a basic estimate is available, it is at least as large as
each strengthened estimate. For the optional impossible restart
use the remaining price in that same pass after the alternative
minimum. These optional terms refer to different sides of the mark.
They are passed forward separately and used only when their hypotheses
are known.

For the depth induction, suppose $X$ is a valid upper bound on
every smaller allowed depth. At any such depth the one-step estimate
requires only $X$ on descendants. Each successive pass uses a bound
on the child at a smaller depth obtained from the preceding pass.
Thus all passes are valid simultaneously under this hypothesis.
It suffices to check $\beta^l(U_{lij}-G')\le QX(l,i,j)$ with $G'$
the final pass's two deductions. Set $G'=0$ beyond length eight and
for index 9. For a singleton with first index 7 or 9 check
$\beta\le QX$ directly. A required subtree at depth zero contributes
zero, so the same estimates cover limits on the depth of the tree.

### Which return leaves cannot occur?

Call the strip containing the piece which issues the current call
the **supplying strip**. Fix that piece and the history before
summing the call. An ordinary run of this piece has to be attached
to at least one adjacent interior cell of this same piece. This
follows from connectivity, since it is a whole maximal seam run
and the piece has other sites. In particular, if the piece has a
mark then the ordinary run is distinct from it. At the root the
only exception would be a piece consisting of a single run. The
lowest occupied row was placed below the upper seam. A root
consisting of just a seam run therefore has nothing below, and no
occupied neighbour above, so is the entire animal. We may set aside
these horizontal bars, whose placement sum is finite since
$0<\beta<1$. Equivalently one can give their empty calls the
separate weight $\beta^l/Q$. A mark next to an ordinary run in the
same piece also has an attachment by the same argument.

Consider a return into the supplying strip. Use coordinates *from
the new returning mark*, measuring positive distances towards the
old run. Let the nearest site of the old run be at distance
$h=k+1$, for $k=1,2$. In the returning strip write $I_d$ and $J_d$
for occupation of rows one and two at distance $d$ from the new
mark, independently of the scalar $J$ used for placement weights.
As in the code $k$ test, $I_h$ cannot appear in the returning piece.
If the old run is at least two sites long, $I_{h+1}$ cannot appear
either. Each such site was visited earlier if occupied. If the
nearest old site is known to have an attachment, that attachment
belonged to the supplying piece. Its three interior neighbours
were already visited or would have joined that piece. Consequently
$$
  I_{h-1}=I_{h+1}=J_h=0.
$$
These are required vacancies **in the new piece**. The corresponding
sites of the original animal need not be vacant.

For example, use seam row zero and the singleton at column zero
attached at $(0,1)$. The other side can join it to $(2,0)$ through
the three sites of row $-1$. A return at $(2,0)$ can take $(2,1)$.
It cannot take $(1,1)$ as a fresh site, even though the single
vacancy test at $(0,1)$ alone would allow this.

To quantify the exclusion, consider connected return pieces with
**no** ordinary runs. The only seam sites are the returning mark.
At its inward end require code $k$, at the outer end any wide code
$0,3,4,5$. Thus all seam tests pass, all extra multipliers are one
and the only additional vacancy to enforce is $I_h=0$. The arithmetic
mean in (2) already includes their full weight. Define $E_{mk}$
as a lower sum over these leaves hitting one or more of
$I_{h-1},J_h,I_{h+1}$. This is excluded whenever the nearest old
site has a supporting interior neighbour. Define $V_{mk}$ by the
same rule with hit set $I_{h+1},I_{h+2}$.

**Why two further sites can be tested.** Suppose the old run has
at least two sites. If its nearest endpoint is attached, use $E$.
Otherwise $I_{h+1}$ is unavailable since the second old site was
visited. If the old run has three or more sites, the same argument
applies at $h+2$. If it has exactly two sites, the second site
must have been attached. The horizontal neighbour of that attachment
at $h+2$ is unavailable as well. In this second case we may therefore
use $V$. Without knowing which case holds, take
$L_{mk}=\min(E_{mk},V_{mk})$. For a supported endpoint use $E$ alone,
even when the run is longer. Thus a leaf is never subtracted twice.
These corrections are disjoint from the single-ordinary-run deductions.

The following rules apply in both refinement passes.

1. When $j=0$ on the side of the current mark facing a short
   restart ($r=2,3$), that mark is the old run relative to the
   return. For $l=1$ its attachment is forced. Use $E$. For
   $l\ge2$ use $L$ as well as the earlier longer-neighbour
   correction. For $l=2$ and both tests zero, one endpoint is
   supported. Choose such an endpoint in the fixed supplying
   piece. Use $E$ in place of $L$ on that side only, keeping the
   longer-neighbour correction on both. Reflection gives the same
   lower sum on either side, so the code averages the two values
   before adding the two directions. It takes no credit for a
   second supported endpoint. These subtractions are made in the
   one-step sum before conversion to a rebate and clipping.
2. For a wide restart there may be an intervening old run. For
   $j=1,2,6,8$, its near site as seen from the current mark is
   known at $s$ as above. When $r-s=2$ it must be a singleton.
   Otherwise the returning mark would touch an already visited
   seam site. Use the code 1 alternative with $E_{m1}$ removed.
   When $r-s=3$ it has length one or two. A singleton gives the
   code 2 alternative with $E_{m2}$ removed. A pair has its closer
   site as seen from the return at distance two, so it gives
   code 1 with $L_{m1}$ removed. Take the larger of these two
   bounds and intersect with the original code 2 bound. In both
   cases also retain the ordinary wide bound by taking a minimum.
   The intervening run and the supplied run are distinct, so
   even if the intervening run was a mark, it has an attachment.
   A code used as an alternative here invokes only the one-step
   estimate and the excluded leaves. No assumption about future
   siblings is inferred from it.

In algebraic terms the code starts with $D_{mko}$ for the two
alternative codes, so $p_k D_{mko}$ is the one-step price divided
by $X_{\rm out}=A(m)p_o d^{[m=1]}$. Removing a leaf sum $C$
reduces that normalized price by $\beta^m C/(QX_{\rm out})$.
This explains the order of maximum, minimum and rescaling in
the second case. Neither code is artificially capped at one.
The bit mask called `extended` uses bit 1 for a longer old run
and bit 2 for a supported endpoint in the first use.

To compute the two leaf sums, use the first pass's clipped region.
Propagate forward vectors with no hit and with an earlier hit. At
each prohibited column transfer entries with the relevant occupied
bit from the former to the latter. Row one uses mask 240 and row two
uses mask 3840. Start the test columns at $h+1$ for $E$ and at $h+2$
for $V$, scanning towards the mark. For $E$ test distances
$h+1,h,h-1$, using row two only at $h$. For $V$ test row one at
$h+2,h+1$. Require $I_h=0$ on both paths in either calculation.
Each shorter prefix starts in the unhit vector. After the returning
mark contract the hit vector against a vacant-seam suffix. The two
addends at a hit are below $2^{52}$. The sums are rounded down,
and the finite test domain suffices since we only need lower bounds.

### Implementation of the lower sums

* The column scan below is run forwards through the mark and backwards
  to its right. There are up to `span` columns of free interior at each
  extreme beyond the three test columns. The bottom is vacant
  except for the two specified runs. The left scan includes shorter
  prefixes by adding the empty unit at each possible starting column.
  The backward scan accepts through the end of the free suffix. Accepting
  earlier represents implicit vacancies. Where subsequent prescribed
  bits might conflict with acceptance the program suppresses it.
  This can discard contributions, which is safe for a lower sum.
  In particular, the scan never accepts before the ordinary run.
* On the left the three distances are read in order 3, 2, 1. On
  the right the ordinary run's outer mask is fixed by two bits
  at distances 3 and 2. Then the run is read backwards. Combine
  the four possible outer masks using the displayed losses,
  keeping the inner mask separate in the wide case.
* For $r=2,3$ use the allowed restart test and charge the short
  factor. For $r=4$ indices 2 and 8 prohibit the restart. For
  $4\le r\le6$ the inner mask bits are at distances $r-2,r-3$
  from the mark. Apply any mark tests at those same positions,
  counting each column once. The ordinary run's near vacancy at
  $r-1$ needs no interior test for $r\ge5$. For $r=4$ the only
  tests of $I_3$ are already excluded by the restart prohibition.
  For $r\ge7$ there are two disjoint three-column windows separated by
  zero through `span-1` free bottom-vacant columns. The recurrence for
  `far` sums those `span` possibilities once each.
* `gap_step` imposes adjacent vacancies and extra edge and price
  factors. For index 6 put $c=p_7/p_1$. Use $c$ times the
  unrestricted sum with weight $t^{I_2}$ and $1-c$ times the
  sum restricted to $I_1=I_2=0$ (auxiliary index 10).
  This gives exactly the multiplier in the table.
* For index 8 use $c_2=p_7/p_2$, $c_9=p_9/p_2$. For the
  **lower sums only**, use the weight
  $t^{I_3}c_2^{I_2}(c_9+(1-c_9)[I_3=0])$.
  It agrees with the exact weight unless both bits are occupied.
  Then it is smaller by a factor $c_9\le1$. This is safe since
  every saving is nonnegative. Auxiliary index 11 gives the
  restricted part $I_3=0$. Both auxiliaries keep the same seam
  vacancies, alternative tests and restart restrictions as their
  primary indices. Take products of these decompositions when
  both ends have a split weight. Add back the weighted auxiliary
  sums to the corresponding primary entries.
* For index 7 the additional $I_0$ test is made at the first marked
  pair on the left and by filtering the last marked pair on the
  right. Products at this cut match compatible prefix and suffix
  states. Within each weighted term every scan fixes the two
  runs, masks, lengths, starting and ending columns uniquely.
* The spans are 50, 54 and 60, respectively. The last two passes
  also separate the outer distance-one bit into two disjoint
  choices. Optional terms use the same tests and gap factors
  as the main saving, with the choice made before summing over
  the observations needed.
* These are lower sums. Vectors have unit $2^{-36}$. Each site,
  edge and savings multiplier is rounded down in units of
  $2^{-24}$, as is the product forming each transition factor.
  Those intermediate factors use at most six prices below two
  and the final transition coefficient is checked at most $2^{24}$.
  To multiply an entry by a fixed-point coefficient split at 24
  bits as in the upper computation, dropping the ceiling offset.
  Vector entries before a transfer are below $2^{47}$. For the
  forward scatter, the vector has fewer than $2^{21}$ entries.
  The program checks that the sum of the entries shifted right
  sixteen bits plus the vector length is below $2^{44}$. The
  shifted sum fits since each summand is below $2^{31}$. Thus
  the total is below $2^{60}$ before at most four alternatives
  per entry, even if all scatter to one slot. The backward
  update has at most four terms per entry. Vector additions
  take inputs below $2^{52}$ with a coefficient at most
  $2\cdot2^{24}$. Both split products and the result fit signed
  64 bits. Nonnegativity makes rounding down safe at each step.
* `exact_dot` checks that both inputs consist of nonnegative
  signed 64-bit entries and have length below $2^{20}$. Split
  each entry into three digits of 21 bits. Each of the nine
  digit products summed over the vector is below $2^{62}$.
  Shift and add using Python integers. Divide by $2^{72}$
  using rational arithmetic.

## Geometry of the finite computation

Scan a strip by columns from left to right, bottom to top, keeping
the last site read on each row. When advancing a site, the previously
read neighbours that can touch it are the old site to its left and the
new one below. Keep the partition of occupied frontier sites by paths
in the scanned region. Occupation joins both neighbour classes, one,
or a new singleton as appropriate. A vacancy erases a representative.
When a class loses its last representative, no future site can connect
to it. Reject if another class remains, otherwise accept and stop, with
all remaining sites implicitly vacant. A nonempty first column is
required. Starting at the leftmost column of a connected set, this
rule accepts exactly its scan, with trailing vacancies as necessary.
The other direction follows because no component can have vanished
before acceptance.

The bottom two sites are processed together. Any nonempty pair is
connected and the old pair meets the new one precisely when their
occupancy masks overlap. If they do not meet, forget the entire old
pair before introducing the new one, rejecting closure when the new
pair is nonempty. The last two sites at the top are also grouped,
using the two successive site rules, so acceptance at the first
requires the second vacant. Every other step is just one site.

The packed word has one four-bit label per row, with zero for
vacancies. A component uses its minimum frontier row with 0 replaced
by 1. The bottom two rows are always aligned at stored layers, so this
identifies no distinct classes. At an interior occupied update, a
nonempty left neighbour's label is at most the current row. A
nonempty neighbour below has label strictly below the current row.
Either label can be smaller when the components differ. Taking
the minimum of present labels and changing all equal fields is the
union operation. After erasure take the least remaining row in the
class and relabel. The vectorized `_update` used by all three column scans folds all four disagreement bits onto the low bit of the field
to test equality. Unsigned subtraction
modulo $2^{64}$ isolates that flag in the same way. The residues
of $16^i$ modulo 67 for $0\le i<16$ are checked to be nonzero and
distinct. They identify the row of a nonempty match mask. A zero
mask uses a separate closure rule. The special words $2^{64}-1$
and $2^{64}-2$ cannot be regular frontiers because their low
fields exceed one. They become signed indices $-2,-1$ before
the grouping step.

For the initial column boundary the code proposes all noncrossing
partitions of occupied vertical runs, plus the empty word. It starts a
new block or returns to an exposed block, hiding intervening blocks.
The correctness check does not depend on a counting formula or even
completeness of this proposal in isolation. It contains the empty
state, and all nonterminal images at every step are looked up by
full-word equality, including the return to the proposed boundary.
Intermediate lists consist of distinct sorted images. Thus induction
covers all scans from the initial state.

For speed, `groups` sorts each layer by the two seam occupancy bits
and then by local bits. For a single cell these are the occupied
neighbours below and to the left. At the bottom pair only the previous
adjacent interior bit is needed, and at the top pair also the bit on
the row below the pair. The seam status determines which histories
can occur. Each admissible history pair gets a separate vector of geometric
ranks, plus acceptance and rejection slots. For a given local class
and choice, the destination ranks are shared by every history pair.
Each destination seam status and rank range is checked. In particular
the large interior layers do not replicate the index arrays for every
history. Extra unreachable states cause no loss of coverage.

## Scan weights and ordinary sums

An occupied interior cell pays its site price, its horizontal price
if the old cell was occupied, and the vertical price for an occupied
neighbour below. For a seam pair, choice $o$ has seam bit $o\bmod2$
and adjacent bit $\lfloor o/2\rfloor$. The common factor includes the
interior site and horizontal edge, and $t$ if both bits are set.
The upper pair additionally accounts for the bond to the row below.
These rules include precisely the site and edge payments within a
piece other than the seam run prices. In the code the leading ones
in the arrays for site and edge prices represent neutral factors. The interior
lists are completed by reflection, with the middle vertical edge
price used once.

At either seam, history 0 is initial or at least three vacancies,
1 and 2 count vacancies after a run, and 3 and 4 are occupied.
A vacancy changes 3 or 4 to 1, then 1 to 2, then 2 to 0. At the third
vacancy read $I_2,I_3$ from the old and new adjacent bits and charge
the squared wide price. This works also for a scan that stops before
that vacancy. In that case $I_3$ is absent and a nonzero $I_2$ would
still be on the frontier at closure. Thus any omitted price is one.

At an ordinary run start take $f=a$ after history 0, or
$f=a p_r p_{4+2r}$ following gap $r=1,2$. Write $C=1$ for history
0 and $C=d^2$ otherwise. Split the start into two positive alternatives
with the same geometry,
$$
3:\ f(C-g/e),\qquad 4:\ fg/e .
$$
History 3 must stop that run, while 4 continues at cost $e$ per cell.
All subsequent vacancies have the same behaviour from either. Hence
a singleton receives $fC$ in total, and for $l\ge2$ the surviving
alternative gives $fg e^{l-2}$. This realizes the reflected singleton
rule with just two active histories. The finite sums count weighted
alternatives, whose combined weight for a set is exactly the specified
modified weight.

Two nonnegative supersolutions bound ordinary scans. At the start of
a column, $F$ dominates its forward image through a column of surviving
transitions plus one at the empty initial state. Just after a bottom
pair, $G$ dominates the backward sum through the rest of that column
and the next bottom pair, with value $G$ on survival, one on acceptance
and zero on rejection. Iterating the respective affine maps from zero
bounds every finite prefix sum and terminating suffix sum by $F$ and
$G$. Taking limits is valid by nonnegativity. In particular, one
initial bottom pair followed by $G$ bounds the entire modified
unmarked sum.

The maps actually checked use integer ceilings. Denote either by
$\widehat T$. It dominates the corresponding exact map and is
monotone because its coefficients are nonnegative, all rounding
is upwards and its source and boundary values are fixed. Once
$\widehat T x\le x$ holds, applying the same map gives
$\widehat T^2 x\le\widehat T x$. Thus the checking image and
each of the six further iterates used by `dominate` are still
supersolutions. The perturbations used to find $x$ are absent
from all seven applications.

## Inserting a mark and bounding the infinite tail

Work at the layer just after a bottom pair. During the mark use history
3 as a fixed flag with special transitions. Suppress all ordinary charges
for the mark itself, retaining all site and edge factors. An ordinary
run separated from the mark by short gap $r$ pays $p_r$ on that
gap before any index 3 adjustment, plus the reflected singleton factor
if applicable.

* The start vector $S_i$ includes the first marked pair, starting from
  $F$ with an inactive bottom. Index 0 adds all three gap possibilities,
  3 excludes gap one and pays $p_7$ instead of $p_2$ on gap two.
  Index 4 excludes gap two and 5 requires wide. To require
  a vacancy pattern before the mark, propagate $F$ through the
  corresponding vacant-bottom columns and add the initial unit after
  each to include shorter prefixes. For 1 and 7 use two such columns,
  with the first adjacent bit absent for 1 or both absent for 7.
  For 7 also force the marked pair's adjacent bit absent. For 6 pass three vacant-bottom columns, paying $t$ for
  $I_2$ and testing the disjunction at the next pair using both
  adjacent bits. For 2, 8 and 9 begin with the bottom inactive
  four steps back and pass three vacant-bottom columns. For 2
  and 9 require $I_3=0$. For 9 also require $I_1=I_0=0$.
  For 8 pay $t^{I_3}$ and then $c_2$ if $I_2=1$, otherwise
  $c_9$ if the previous bit $I_3$ was one. In all these cases
  require wide when starting the mark. Earlier columns outside
  the scan are vacant.
  In these constrained passes a missing history has zero mass.
  Starting with the allowed histories, retain all moves from present
  keys and allocate every resulting target. Other keys remain zero
  since the forward update is linear. The empty history is always
  included for the initial unit.
* The suffix $T_{j,1}$ begins just after the last marked pair. The
  bottom must next be vacant. Explicitly check possible restarts at
  distances 2 and 3, using the short-gap tests and the ordinary start
  split with $f=a p_r$. If there is no restart, check the wide mask
  without any wide charge for the mark. For 3 a restart at distance 3 pays
  $p_7$ in place of $p_2$. For 6 the two-bit test and edge payment
  take place at distance 2. If $I_1$ was present, it prevents
  acceptance before this test. For 8 apply $c_2$ at distance
  two if $I_2=1$. If $I_3=1$ pay $t$ at distance three and
  multiply by $c_9$ there if $I_2=0$. For 2, 8 and 9 require
  the extra vacancy at distance four. For 7 enforce $I_1=I_2=0$,
  for 9 enforce $I_1=I_3=0$. In both cases filter the starting
  layer by its row-one bit to impose $I_0=0$. After the prescribed
  steps use $G$. Earlier acceptance fills
  all later positions with vacancies and costs one. The backward
  steps between pairs preserve bottom history, so only its prescribed
  slice needs updating. Restart destinations use the ordinary $G$.
* Let $M$ complete the column and append another marked bottom pair
  in the backward sum, multiplying by $b/e$. The occupied mark prevents
  any intervening acceptance. Require $T_{j,l+1}\ge M T_{j,l}$. Then
  cutting at the first marked pair yields
  $$(b/e)^{l-1}H^{\ast}(l,i,j)\le S_i\cdot T_{j,l}.$$

For lengths one through eight the suffixes are separate. At length
nine take a common vector $Y_9$ dominating all $T_{j,9}/p_j$
componentwise. Thereafter use $Y_{l+1}\ge M Y_l$. Nonnegativity and
linearity give $T_{j,l}=p_jY_l$ as valid bounds from length nine
on. Linearity holds on the marked slice since the mark cannot vanish
during a continuation. At the first $m$ for which the rounded next
vector is no larger than $Y_m$, reuse $Y_m$ indefinitely. Failure to
find such a vector is fatal.

In real units the arithmetic mean bound used above is
$$
 U_{lij}=\frac{(e/b)^{l-1}}{2}
       (S_i\cdot T_{j,l}+S_j\cdot T_{i,l}).
$$
This undoes the normalization for the $l-1$ continuations.
The code computes all 48 ordered ratios at each length through $m$.
For $l\ge m$, $U_{lij}$ using the frozen vector grows by a factor
$e/b$ per step and $X(l,i,j)$ grows by $e$. Hence the ratio after
multiplication by $\beta^l$ changes by the factor $\beta/b\le1$. No reflection correction
is subtracted beyond length eight. The stopping length here is 12.
This proves that the finite maximum
covers all lengths.

## Integer arithmetic in the strip calculation

The proposal for each ordinary vector uses 19 integer iterations.
The last four are combined with fixed signed coefficients of
denominator $10^8$. These parameters only select candidate vectors.
The code requires nonnegativity and checks one whole unperturbed
column against each proposal, including the source or terminal term.
Failure in any coordinate rejects the certificate. During backward iterations and the final
backward check the code releases temporary input arrays after
their last use, counted from the transition list. The proposed
vector itself is preserved.

Before perturbing, entries are checked below $2^{51}$. The added
term is $\lceil 7x/200000\rceil$ plus 10556 or 688, with an
additional forward unit at the empty initial state. These operations
fit in signed 64 bits. The proposal entries used for extrapolation
are below $2^{52}$. For a signed numerator $k$ with
$|k|<81\cdot10^8$ the code splits each entry at $10^8$ and computes
$$
 \lfloor x/10^8\rfloor k+
 \lfloor (x\bmod 10^8)k/10^8\rfloor.
$$
The low product has magnitude below $81\cdot10^{16}$. The high
product has magnitude below $81\cdot2^{52}$. Even the sum of
four rounded terms fits in signed 64 bits.

* The units for $F,S$ are $2^{-45}$ and for $G,T$ are $2^{-34}$.
  For $L=2^{24}$, each price $r$ becomes $k=\lceil Lr\rceil$,
  checked between zero and $2L$. For a discounted left prefix we round up
  again after multiplying the rounded coefficient by the extra factor. Nonnegative inputs and coefficients make
  these replacements safe. A vector entry $x$ becomes
  $\lceil xk/L\rceil$. The fast path uses unsigned multiplication if
  $k\max x<2^{64}-L$, tested with unbounded integers. The ceiling
  offset fits as well, and after the right shift the result is below
  $2^{59}$ and can be read as signed. Otherwise split off the low
  24 bits. The high quotient times $k$ is below $2^{60}$, the low
  numerator including offset below $2^{50}$. The result is at most
  $2x$ even after rounding.
* The `safe` function checks signed 64-bit entries by taking the
  unsigned maximum, required to be below $2^{58}$. This excludes
  negative values too. For forward scatter it also checks
  $2^{24}\sum_x(1+\lfloor x/2^{24}\rfloor)<2^{59}$, an upper
  bound on total mass. Each shifted sum fits since the list length
  is below $2^{27}$ and each shifted entry below $2^{34}$. The
  outer sum uses Python integers. The backward boundary slots
  receive the unit and zero. With at most six alternatives per
  source and scaled prices at most two, backward sums are below
  $12\cdot2^{58}$, and forward scatter even to a single discarded
  slot is below $12\cdot2^{59}$. There is room for the source unit.
  Each start group uses at most two alternatives per input, leaving
  room for the sum of three groups. The final slack subtraction
  uses two nonnegative signed integers.
* During proposal iterations, further monotone iterations and marked continuations the program
  can carry a bound through consecutive layers. It starts with the
  same check and repeats it if the carried bound reaches $2^{59}$
  forward or $2^{58}$ backward. Thus a forward entry when using
  a carried total can itself be as large as that total, still
  below $2^{59}$. For each source history the rank intervals
  are identical or disjoint, by construction from the group
  boundaries. Sum the integer coefficients per history and interval
  and let $b_*$ be the maximum sum divided by $2^{24}$. Given a
  total bound $A$ and input length $r$, the next total is at most
  $\lfloor A b_*\rfloor+6r$, since each source can incur at most
  six ceiling errors. Backward an entry bound $A$ gives the new
  maximum bound $\lfloor\max(A,\text{unit}) b_*\rfloor+6$.
  These calculations use Python integers and check the result
  below $2^{63}$. They include all additions before discarded
  slots are cleared. For backward products the gathered array
  is a temporary copy and can be overwritten.
* Geometry group ranks are below $2^{26}$ with two extra slots, so
  signed 32-bit destinations suffice. All unsigned geometry operations
  describe fields or flags, independent of the price arithmetic.
  To normalize the suffixes at length nine, divide by $p_j$
  with the same upward rule. For index 7 use $1/(2p_7)$, then
  double in integers. All inputs to normalization are checked below
  $2^{58}$, so even this result is below $2^{60}$, with a separate
  range check before further propagation.
* To store the ten start vectors, check each entry against $2^{48}$
  before saving the low 32 bits. Within each block of $2^{14}$ entries
  also store the index and full value of every entry at least $2^{32}$.
  The high 16 bits of these exceptions are used separately.
* For each dot product split the suffix into 16-bit digits, using
  three or four digits according to the checked maximum below $2^{59}$.
  Multiply each digit by the dense low 32 bits of the start array,
  and separately by the sparse high digits at their recorded positions.
  Each block has at most $2^{14}$ entries. Each digit sum is below
  $2^{14+32+16}=2^{62}$. Shift and add in Python integers, offsetting
  the high terms by another 32 bits. Division by $2^{45+34}$ and
  all remaining comparisons use Python integers and exact fractions.

## Final tests and reproducibility

With $p/q=803/500$ and $U=4.15667$, the strict scalar tests are
$$
 U^{2q}s^{2(p+q)}>t_0^p,\qquad
 U^{4Dq}J^{4q}>K^p,\qquad 0<K<1.
$$
Thus each class has limsup growth below $U$. Their sum has limsup
growth bounded by the maximum of the two rates.

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6. The program
needs no input files and exits without a claim if assertions are
disabled. It writes diagnostics to stderr and the following to stdout.

```json
{"interval": ["4.00253", "415667/100000"]}
```

The upper fraction is $4.15667$. The two ordinary checks give minimum
integer slacks 8425 and 407 respectively. The tail closes at length
12. There are 48 ordered endpoint pairs per length and 576 rational
inequalities in all. The worst required $Q$ is at length two, pair
$(1,0)$, at most $1.1327876696$ after rounding upwards.

For an independent diagnostic, start with one cell, add each
possible edge neighbour and normalize the least cell to zero.
Deleting a spanning-tree leaf proves this generates all fixed
animals. For area at most ten a row stride of 32 is enough since
coordinate differences are at most nine in each direction.
The counts through area ten are
$1,2,6,19,63,216,760,2725,9910,36446$.
The checker recovers all 50,148 sets by the FIFO queries, compares
the weight exponents and tests two larger examples with a fully
surrounded query. It also compares the unweighted strip polynomials
in area and perimeter with direct enumeration for widths four to
eight, accounting for each possible vertical placement.

I also checked the new restrictions separately during development.
With seam endpoints at columns 1 and 4, both lengths in $\{1,2\}$
and every occupancy of the next three six-site rows, I flood-filled
the earlier component first and then the later one among remaining
sites. Of $1,048,576$ cases, 18,120 triggered type 9 and 159,086
triggered type 7. All had the required adjacent-row vacancies.
For four rows and span one I enumerated the two excluded leaf
families directly by interior masks and flood fill. In order
$(k,m)=(1,1),(1,2),(2,1),(2,2)$ I found $827,6987,4428,36130$
hits for $E$ and $3250,27773,17637,144458$ for $V$.
Each lower sum used for $E$ or $\min(E,V)$ was within
$2.1\cdot10^{-7}$ of its exact counterpart in these tests.
These finite checks are diagnostics. They play no role in the proof.
