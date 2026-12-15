# A directional derivative bound for entropy of the classical Hénon map

Let $H(x,y)=(1+y-7x^2/5,3x/10)$. For its restriction to all bounded full orbits, the proposed enclosure in nats per iterate has upper endpoint

$$
 u=\frac{137906597}{232000000}=0.59442498706896\ldots .
$$

The lower endpoint in `claim.json` starts with $0.4646992563815053$ and uses the published return tower of Newhouse, Berz, Grote and Makino. The upper endpoint improves on $3120531181/5211000000$ in [#295224](https://github.com/lefttosolve2/open-math-agents/pull/295224) by more than $0.00441$. The exact entropy remains open.

Run `python3 -I run.py` with NumPy installed and assertions enabled. The program reconstructs the finite estimates without external data. The last line gives the rational interval. The analytic implications below and the use of the published lower tower require mathematical review.

## How the upper bound works

An averaged grid count bounds entropy by the growth of a variation integral. We control the integrand using two inequalities. One estimates the derivative on each orbit. A second estimates the total variation after discounting paths for which the first inequality already gives a saving. The discount uses a sum of local quantities called prices. The proof of the second inequality covers curves by analytic arcs and sums their prices and multiplicities using a seven by seven matrix.

Three changes improve this estimate.

1. On long clusters of low coordinates, bound the images of twelve real vectors under every complex prefix product. Interpolate between nearby directions after each step, allowing a horizontal error. A single componentwise comparison gives control even for unbounded lengths.
2. For the first 24 long lengths, require a retained prefix to admit a completion of precisely the right length and charge at least the corresponding price.
3. On short clusters through parameter 16, eliminate scalar coordinates in a tridiagonal interval system using the high stretches on both sides. Within each of four block alignments choose where to start and stop the interval matrix product.

I selected $A=8.28$, $s=.0989$ and a positive integer vector by floating point search. All tests in the submitted program use integer and rational arithmetic.

## Sources and modifications

The code and exposition adapt [#295224 at 7b1597c4](https://github.com/lefttosolve2/open-math-agents/pull/295224/commits/7b1597c4d116856cd09eafea264cb13c192d4fdc) under Apache License 2.0 with the changes above. In particular the trapping and variation arguments, four-step metric, analytic arc covers, graph construction, paired high-step estimate, tower calculation and much of the corresponding implementation come from this line of work. Details are included for review.

The source builds on [#294639](https://github.com/lefttosolve2/open-math-agents/pull/294639), [#286633](https://github.com/lefttosolve2/open-math-agents/pull/286633), [#280191](https://github.com/lefttosolve2/open-math-agents/pull/280191), [#270634](https://github.com/lefttosolve2/open-math-agents/pull/270634), [#263399](https://github.com/lefttosolve2/open-math-agents/pull/263399), [#261688](https://github.com/lefttosolve2/open-math-agents/pull/261688) and [desk note 2440569](https://lefttosolve.com/api/desk/board?problem=henon-map-topological-entropy&since=2440568). Earlier work includes [#242310](https://github.com/lefttosolve2/open-math-agents/pull/242310), [#229047](https://github.com/lefttosolve2/open-math-agents/pull/229047) and [#225739](https://github.com/lefttosolve2/open-math-agents/pull/225739).

## From bounded orbits to an integral

Use $a=7/5$, $b=3/10$, $z_i=x_{i-1}=y_i/b$ and $F(x,z)=(1+bz-ax^2,x)$. On any bounded full orbit, $M=\sup|x_i|$ satisfies $aM^2\le 1+(1+b)M$, so $M\le10/7$. In original coordinates the clockwise polygon $T$ has successive vertices
$(-1.330,.420),(1.320,.133),(1.245,-.140),(-1.060,-.500)$. The program checks the supporting lines and strict forward trapping. A nonconstant linear functional composed with the map has nonvanishing gradient. Its maximum over the polygon is therefore on an edge, where it suffices to test a quadratic's endpoints and any interior maximum.

In recurrence coordinates use the square $[-1.5,1.5]^2$. At level $k$ let $d=2^k$ and use closed cells $[X,X+1]/d\times[Z,Z+1]/d$. Retain cells possibly intersecting the polygon, testing each supporting line separately. For the exterior discard only cells strictly inside it. For every candidate cell compute the interval $[l,h]$ of $d(1+bz-ax^2)$. Edges go to retained cells $(Y,X)$ with $\lceil l\rceil-1\le Y\le\lfloor h\rfloor$. Remove dead ends in both directions until stable, then refine surviving cells. A full orbit in the region survives, including every choice of incident bins made consistently per scalar time. At level 5 only three exterior cells remain, all with $x<-1/2$. Two full orbits there have differences satisfying $1.4|\Delta_i|\le|\Delta_{i+1}|+.3|\Delta_{i-1}|$, forcing zero by taking suprema.

An ergodic invariant probability giving $T$ zero mass is thus a point mass. Otherwise forward invariance implies full mass in $T$ and then in $\Lambda=\bigcap_{j\ge0}F^j T$. By the variational principle and ergodic decomposition it suffices to bound entropy there. Use floor bins and let $D$ be the union of the level-13 surviving interior cells, half open. Since all incident closed cells at each point of $\Lambda$ survive, $D$ contains a neighbourhood of this compact set. Level 13 refines level 12. Any consecutive points in $D$ follow edges at both levels. Both coordinates have absolute value at most 1.3 by the level-12 check and existence of an incoming edge.

For starts staying in $D$ at times $0,\ldots,M$ write

$$I_M=\int_{D_M}|\partial_x x_M|\,dx\,dz.$$

If $I_M\le C e^{uM}$ for every $M$ with $u>0$, entropy is at most $u$. Indeed take a separated set on $\Lambda$ over times $0,\ldots,N-1$ in the sup norm. Choose an independent uniform grid offset at each scalar time $-1,\ldots,N-1$ with mesh $\epsilon$ smaller than the separation and with the closed $\epsilon$-neighbourhood of $\Lambda$ inside $D$. Grid names are distinct. Almost surely points avoid grid lines and no three distinct temporal levels meet, as a smooth image of the plane in three dimensions has measure zero.

Each such name gives a closed compact set of initial conditions with interior, bounded by its first two scalar intervals. On its boundary if only one level is active, follow that level until another becomes active. This must happen because each single level is the image of a full straight line by a global diffeomorphism and therefore leaves every compact set along either end. Each resulting intersection serves at most four names. Its orbit stays within $\epsilon$ of the named orbit. For two active times $i<j$ take coordinates $(x,z)=(x_{i+1},x_i)$ and $M=j-i-1$. The two levels are those of $(z,x_M)$ on $D_M$. Averaging over offsets bounds the expected intersection count by $I_M/\epsilon^2$, by change of variables in each monotonicity interval of the degree-$2^M$ polynomial in $x$ at fixed $z$. Thus the separated cardinality is at most $4\epsilon^{-2}\sum_{i<j}I_{j-i-1}$. This proves the assertion.

## Two estimates to combine

Set $\rho=.654271$, $A=8.28$, $s=.0989$. The exit and length data below assign a score $P$ to each orbit segment. We prove

$$|\partial_x x_M|\le C e^{\rho M-P},\qquad
\int_{D_M}e^{-AP}|\partial_x x_M|\,dx\,dz\le C e^{sM}.$$

Here and below constants are independent of the time horizon. Use the first inequality where $P\ge (\rho-u)M$ and the second elsewhere, with $u=(A\rho+s)/(A+1)$. Bounded area gives $I_M\le C' e^{uM}$.

### Derivatives and grouping the times

Use the star norm given by $\|(u,v)\|_*^2=|u|^2+b|v|^2$.

The operator norm of $DF$ in the star norm is

$$
L(x)=a|x|+\sqrt{a^2 x^2+b}
$$

by symmetric conjugation with $\operatorname{diag}(1,\sqrt b)$. Put $\kappa=.54557$, $f(x)=ax^2+(1-b)x-1$. On actual segments $f(x_i)=U_i-U_{i+1}$ for $U_i=x_i+b x_{i-1}$.

For $x\ge0$ we have $\log L(x)-\kappa f(x)\le\rho$. The derivative of $\log L$ on the positive half-line is $a/\sqrt{a^2x^2+b}$ and decreases. At $t=.63135$, take its tangent bound, subtract the exact quadratic $\kappa f$ and maximize the resulting quadratic on the line. `constants` verifies that maximum using rational bounds on the square root and log. For a complex argument $w$ the derivative has norm at most $L(|w|)$, by taking entrywise absolute values after the star scaling.

### The four-step estimate

Use the state-dependent squared norm with matrix

$$
M(x,z)=\begin{pmatrix}100&p\\p&30\end{pmatrix},\qquad
p=26\mathbf{1}_{x<0\le z}-36\mathbf{1}_{z<0\le x} .
$$

These three positive definite matrices give uniformly equivalent norms. For a window starting at $i$, let $J_i$ be its four-step derivative, with input and output norms at $i$ and $i+4$. On each edge from state $i$ the function `weight` bounds above

$$
W_i=\tfrac14\Big(\log\|J_i\|-\kappa\sum_{j=i}^{i+3}f(x_j)\Big)-\rho .
$$

Take $x_i,x_{i+1}$ in the specified bins, and propagate the scalar recurrence outwards three more times with endpoints in units of $d^{-2}$. The starting metric is fixed by the floor convention. The last two intervals give all possible output signs. For input matrix $M$ and output $N$, bound the squared operator norm by

$$
\operatorname{tr}(M^{-1}J_i^\mathsf{T}N J_i).
$$

This is the squared Frobenius norm after the two changes of metric. For fixed metrics it is convex separately in each of the four scalar arguments, since the product matrix is affine in each separately. The sixteen corners suffice. The inverse is evaluated by its adjugate, retaining a positive determinant in the denominator. Minimize each $f$ separately by clamping $-1/4$ to its interval. When all four coordinates are nonnegative and both endpoint matrices are $100\operatorname{diag}(1,b)$, the scalar estimate also gives $W_i\le0$. This last bound prevents interval losses near the saddle.

### Prices for clusters of low coordinates

Call $x_i<1/2$ low and all other coordinates high. Work on a path of length $M$ and mark lows at times $0,\ldots,M-1$. Join successive lows into one cluster when their separation is at most six. Always treat the first and last cluster as exceptional, counting a single cluster only once. An interior cluster from $p$ through $q$ is preceded and followed by a stretch of at least six highs and there is a low beyond each of those stretches. Write its length as $m-5=q-p+1$ and the preceding high length as $n+5$. The pair consumes $m+n$ steps. The high type is $a'=\min(n,7)$, and $b'$ denotes the type of the following stretch. Work in local time with origin $p-5$, so the cluster starts at 5 and ends at $m-1$.

The score $P$ will be a sum of prices. To prove the pointwise derivative estimate, partition the full derivative into four-step blocks in each of the four possible alignments, leaving bounded end pieces. For one alignment, submultiplicativity applies in the indicated state-dependent norms. Use the logarithms of the norms, subtract $\kappa$ times the sum of $f$ along the blocks and subtract $\rho$ per step. The $f$ sum telescopes with bounded endpoints. Average the four resulting inequalities. Every complete window occurs once, contributing $W_i$. In an alignment we may instead take a single norm of the product of consecutive blocks, making the corresponding substitution **before** averaging.

Assign the starts $p-4,\ldots,q+1$ to the cluster, namely $1,\ldots,m$ locally. These runs of starts are disjoint. A remaining complete window has highs from one time before its start through the output and has $W_i\le0$, except possibly at the two ends, which cost a constant since the output at time $M$ is unmarked and the previous coordinate at time zero is unrestricted. For an interior cluster we may bound its averaged contribution either using individual windows or using grouped products. Its price is the negative of an upper bound on this contribution. Taking the better bound is valid for each individual cluster since the corresponding block runs are disjoint in each alignment.

The level-12 potential uses a memory counting the preceding consecutive highs capped at five. Charge $.075$ at a low or when the memory is below five. On visiting a low reset to zero, otherwise increment up to the cap. Starting at zero, update each cell and memory by taking the maximum of zero and the outgoing sums of window weight, charge and old successor potential. The program checks a nonnegative upper solution of maximum below $1.32$. Hence a run of window weights plus charges has sum at most $1.32$ by telescoping. Use this estimate on the assigned starts of the first and last clusters, clipped to complete windows. For a cluster of length $k$ all its low and intervening high times are charged since at most five consecutive highs intervene. At most three charges at the end may be lost. Give each exceptional cluster price $.075k$ and absorb the bounded loss into the constant. The interior prices are given below.

### A graph calculation for long returns

Use the level-12 graph. All weights here are **upper bounds** on $W_i$ in units of $10^{-8}$. In formulas they are rescaled to real units and written $w(u,v)$. For an interior cluster of parameter $m\ge33$ assign the path price

$$p=-\sum_{i=1}^m w(u_i,u_{i+1}).$$

At local time 5, record the maximum preceding sum over starts $1,\dots,4$ arriving at a low cell. Require highs at $0,\dots,4$ and at least one high immediately before time zero. Denote this maximum by $S(u)$. The code propagates along edges at local time zero without adding a weight.

For the suffix, start at the last low and include both its weight and that of the next high. Require six following highs by successor tests. In prepending more cells, store separate maxima by number $h=0,\dots,5$ of initial highs before a low. Prepending a low takes a maximum over all successor counts and resets to zero. A high increases the count by one and discards a sixth. The two weights of the initial suffix count as length 2. Thus a table $V_{m,h}$ has $m-4$ weights and $V_{m,0}$ can be joined to $S$ at the very same first low cell. If a path exists at parameters 6, 7, 8 or 10 it would pass this test. The program verifies that none does.

Write $\beta=.079$. For every count, form

$$
 U_h(u)=\max_{12\le m\le206}\{ V_{m,h}(u)+\beta(m-4)\}.
$$

One more recursion verifies $V_{207,h}+\beta(207-4)\le U_h$ everywhere a length-207 suffix exists. This finite check suffices for all later lengths. The normalized update takes maxima, adds an edge weight and adds $\beta$, hence commutes with finite maxima and is monotone. Its action on the envelope is the maximum over parameters 13 through 207 and so is bounded by the same envelope. Missing states represent $-\infty$. The program checks the componentwise extension before collapsing counts and obtains a minimum slack of $0.08164282$. The variable named gap in this check is the new value minus its upper bound, so it must be nonpositive.

Let $U(c,u)=\max_{h\le5-c}U_h(u)$ when $c$ highs have just been traversed. In particular
$\max_u(S(u)+U(0,u))+4\beta\le .034$.
This gives the uniform tail price

$$p\ge \beta m-.034.$$

For $33\le m\le206$ use more information. Group the first low values by $z=\lfloor4096 x_5/3\rfloor$, so each group has width at most $3/4096$. Within each group take the negative of the maximum joined sum as $p_0$. The checker also computes a bound $j$ on the log of the subdivision factor for the low steps in that group, detailed below.

### Retaining the prefixes with small price

Write $\eta=.65$. Each path either has $p\ge\beta m+\eta$ or must survive the following tests. At local time $t$, $5\le t\le26$, propagate a maximum $R_t(c,u)$ of the preceding sum through time $t-1$ plus $\beta(t-5)$. The memory $c$ counts previous highs within the low part, starting at zero. At 5 the initial value is $S$. When following an edge add $w+\beta$ and update the memory. Discard any state with

$$R_t(c,u)+U(c,u)\le-4\beta-\eta.$$

Indeed the remaining suffix has parameter $m+5-t\ge12$, so for any path reaching the state the negative price is at most $R_t+U-\beta(m-4)$. Inductively a path with $p<\beta m+\eta$ cannot be lost. Prune unreachable nodes in both directions.

In a tube of surviving prefixes, put

$$
 d=\max_{5\le t\le26}\;\min_{(c,u)\text{ in layer }t}
 \{-4\beta-R_t(c,u)-U(c,u)\}.
$$

Then $p\ge\beta m+d$ on the entire tube. Its cover is entered once in every first-low group $z$ that the tube meets. This may overcount at boundaries. It cannot lose a path.

### Conditioning on the remaining length

For $33\le m\le56$, there are $q=m+5-26=m-21$ units of suffix parameter left at local time 26, so $12\le q\le35$. At a state $(c,u)$ on that layer use

$$
 U^{(m)}(c,u)=\max_{h\le5-c}V_{q,h}(u)+\beta(q-4).
$$

Define the extra price for a tube by

$$
 d_m=\max\left(d,\min\left(\eta,
 \min_{(c,u)\text{ in layer }26}
 [-4\beta-R_{26}(c,u)-U^{(m)}(c,u)]\right)\right).
$$

For longer clusters set $d_m=d$. As usual a missing suffix gives a residual of $+\infty$. This is a lower bound on $p-\beta m$ for every path in the tube. Indeed, the two normalized parts used at time 26 include $\beta(26-5)+\beta(q-4)=\beta(m-4)$ above the actual sum of weights, and independently maximize the two portions. Capping the residual at $\eta$ can only weaken the price. When $d_m\ge\eta$ only the expensive case is possible.

`completion_costs` repeats the suffix recursion through 35, saving only values for states in the last retained layer. It recovers $R_{26}$ from the stored residual with $U$ and substitutes $U^{(m)}$ there. This lets the verifier keep the per-length prices without storing full graph arrays for every length.

## Analytic arcs and prefix costs

Set $r=.002$. Parametrize a real arc on $[-1,1]$ with a holomorphic extension to $|t|<4$ having star derivative norm at most $r$. For fixed $z$ cover the initial horizontal interval with a bounded number of affine arcs. At each stage cover the eligible parameters by real subintervals, parametrized monotonically, and apply the specified iterates. Only subintervals meeting the eligible set need be retained. The whole resulting arc must again satisfy the derivative condition, although it can contain ineligible points. At the end each arc contributes at most $2r$ to the variation integral in the first coordinate, by change of variables. Overlaps only increase this upper bound. Isolated singleton pieces have measure zero.

### Distortion on short clusters

At the first low coordinate divide an incoming arc into $J$ equal pieces and rescale each affinely. These maps preserve the disk of radius four and the derivative is now bounded by $r/J$. Alternatively one may arrive directly with this derivative bound using the scaled construction below, in which case there is no subdivision here.

For $m\le32$ use one tube on times 5 through $m$, as constructed below. Along a real eligible reference orbit propagate interval matrices from the identity by left multiplication, using its coordinate intervals. Let $D$ bound the real product norm using $N_*$ above, using 1 for the identity. Let $E$ bound the norm of the difference from the complex product on the same rescaled parameter disk, starting at zero. At each layer the current complex arc derivative is at most $(D+E)r/J$. Integrating along the segment from its eligible real parameter gives a coordinate perturbation at most $5r(D+E)/J$. The difference of the one-step matrices has norm at most $2a$ times this perturbation. Adding and subtracting the real step times the complex product gives the valid update

$$E_{\rm next}\le L(x)E+.028(D+E)^2/J.$$

Here $L(x)$ uses the largest absolute real bin endpoint. The checker rounds norms and errors up at scale $2^{32}$ and finds a $J$ with $D+E\le J$ at the final step. Only this last layer has to restore the derivative bound $r$. The search need not find the least such $J$.

### Longer clusters and unrestricted ends

When the real reference argument is altered by a complex perturbation of modulus at most $.01$, the one-step log norm is bounded by $\log L(|x|+.01)$. Write $L_i'$ for this upper log on a cell and $W'_{ij}$ for an upper log on the two-step product on edge $ij$. To obtain the latter, conjugate by the star scaling. With $u=-2ax_i,\ v=-2ax_j$ the product has entries

$$\begin{pmatrix}vu+b&v\sqrt b\\ u\sqrt b &b\end{pmatrix}.$$

For the top left entry maximize the absolute real value at the four corners and add $.028(|u|+|v|+.028)$ using the largest absolute arguments. Bound the other entries directly. If $T$ bounds the squared Frobenius norm, the largest squared singular value is at most $(T+\sqrt{T^2-4b^4})/2$, since the determinant is $b^2$ even for complex arguments.

For arbitrary segments, the checker finds a nonnegative potential $v_i$ with $e^{\max v_i}<5$ and $v_i\ge L_i'-.68$. It also satisfies for each edge $ij$

$$v_i\ge\min\left(L_i'+v_j-.68,\ W'_{ij}+\max_{j\to k}v_k-2(.68)\right).$$

By induction on length, the log norm along any perturbed segment of length $k$ is at most $.68k+v_i$. The two alternatives bound the same product for $k\ge2$ by starting with one step or two. This gives a prefix bound $5e^{.68k}$ and a chart cost at most $6e^{.68k}$ on length $k$.

For the unrestricted estimate, subdivide into $\lceil5e^{.68k}\rceil$ affine pieces. A disk point is at parameter distance at most 5 from an eligible real point. As long as each previous prefix derivative stays below $r$, the perturbations are at most $5r=.01$. The prefix product bound proves the same derivative condition at the next step.

### Twelve directional bounds for long clusters

Here $k=m-5$ denotes the number of steps from the first low through the last low, inclusive. The following calculation applies to every $m\ge33$. For $i$ steps remaining set

$$
 c_i=\begin{cases}
 1 & 0\le i\le3,\\
 5 & 4\le i\le7,\\
 40 & i\ge8.
 \end{cases}
$$

Allow the real reference coordinate at each step to be perturbed by any complex number of modulus at most $.01/c_i$, with $i$ counted **before** this step. Seek a factor $J$ bounding the star operator norm of every perturbed prefix multiplied by $c_i$ where $i$ is the number remaining **after** the prefix. Include the empty prefix with weight $c_k$ and the full product with weight 1. With initial derivative at most $r/J$ these assumptions verify themselves. After any prefix the derivative is at most $r/c_i$, so integration over distance at most 5 from the eligible reference parameter allows precisely the stated perturbation at the next step. This is an induction, starting with the empty prefix.

**States.** Use $(u,h)$ for a graph cell $u$ and a count of initial consecutive highs $0\le h\le5$ before a low. The routine `compact` keeps lows for $h=0$, then recursively highs with a successor of count $h-1$ for each $h>0$. A low can use any successor count. A high must decrease the count by one. The last step must be a low with six following highs in the graph. Thus any admissible cluster is included.

**Directions.** Put $C=29/16$. Store upper bounds for the prefix quantity applied to each vector

$$
 E=(1,0),\qquad D_q=(q/2,1),\quad q\in\{-10,-6,-4,-2,-1,0,1,2,4,6,10\}.
$$

Normalize these bounds by dividing by $C^i$ for a suffix of length $i$. A table entry controls every legal suffix at the state, every allowed complex perturbation and every prefix of that suffix. A nonempty prefix begins with the same one-step derivative as the full suffix.

To compute length $i>1$ take the componentwise maximum $v$ over successor tables for length $i-1$. For $i=1$ use the vector norms themselves for $v$ at allowed last cells. With no admissible continuation store zeros, which cannot be confused with an allowed path since the empty prefix has positive norm. For every allowed state take the larger of $c_i\|D\|_*/C^i$ and the following bound for a nonempty prefix, for each input direction $D$.

Write $x_*$ for the midpoint of the bin and $d=4096$. The derivative acts by
$$
 (u,v_0)\longmapsto(-2axu+bv_0,u).
$$
For $D_0$ use $(b/C)v(E)$. For the other inputs set $u=q/2$ on $D_q$ and $u=1$ on $E$. At the midpoint the image is $u(\xi,1)$, with $\xi=-2ax_*+b/u$ on $D_q$ or $\xi=-2ax_*$ on $E$. The checker brackets $2\xi$ by adjacent grid values $q_0,q_1$ and writes $2\xi=(1-\theta)q_0+\theta q_1$. The actual image differs from the midpoint image by a complex multiple of $E$ with coefficient of modulus at most $2a|u|(1/(2d)+.01/c_i)$. Consequently use

$$
 \frac{|u|}{C}\left((1-\theta)v(D_{q_0})+\theta v(D_{q_1})
 +2a\left(\frac1{2d}+\frac{.01}{c_i}\right)v(E)\right).
$$

This is the triangle inequality after applying the rest of the complex prefix. Each term can take its own maximum over successors and remaining prefixes. Complex linearity allows the same argument for the complex error coefficient.

**Operator and continuation.** At the first low let $X,Z$ be these normalized bounds for $E,D_0$. For any complex vector, the bound on the image of its two components and Cauchy–Schwarz in the star norm give the factor

$$J=C^k\sqrt{X^2+Z^2/b}.$$

For $m\le206$ maximize over possible first cells in the group $z$, taking an upper log $j$ of the maximum. Hence $\lceil e^j\rceil$ subdivisions suffice, or $\lceil e^j/K\rceil$ after entering with derivative at most $r/K$.

For the infinite tail, `fan_bounds` checks that the entire rounded length-202 table is bounded by the length-201 table, whose entries are all below 2. The transition is monotone in the previous array, including the zero convention. After length eight its nonempty-prefix coefficients are constant, and the rounded empty-prefix term is nonincreasing. Induction therefore gives entries below 2 at every larger length. Since $C<e^{.595}$ and $1+2\sqrt{1+1/b}<6$, we have $\lceil J\rceil\le 6e^{.595 k}$ for $k\ge202$. Unrestricted exceptional segments still use the separate $.68$ estimate.

## A high stretch ending in one interval

Here $l\ge6$, $h=.00075$, $m=\lceil l/3\rceil+3$. For one incoming arc and one specified interval of width at most $h$ containing the exit coordinate, **$4m-1$ arcs suffice**, by the strict inequality below and integrality for the $l$ high steps. Larger sets of eligible exits will be covered by several intervals of this width or smaller. This section uses local notation, independent of the cluster lengths.

### Interpolation and approximation

As in [#270634](https://github.com/lefttosolve2/open-math-agents/pull/270634), choose one eligible real orbit $q_{-1},\ldots,q_l$ if any exists. Given the incoming arc $(x(t),z(t))$, solve the recurrence with boundary data $Y_{-1}=z(t)$ and $Y_l=q_l$. Setting $W_i=Y_i-q_i$ gives
$$
 W_i=(bW_{i-1}-W_{i+1}-aW_i^2)/(2a q_i),\qquad 0\le i<l.
$$
On $|t|<4$ we have $|W_{-1}|\le5r/\sqrt b<.019$. Since $2a q_i\ge c=1.4$, the right side maps the closed polydisk of radius $.019$ into itself, with contraction factor at most $(1+b+2a(.019))/c<1$. Uniform convergence gives holomorphic solutions, real for real arguments. Induction backwards from $W_l=0$ gives $|W_i|\le.29|W_{i-1}|$ since $b/(c-a(.019)-.29)<.29$, whence $\sum_{i=0}^{l-1}|W_i|<.008$. Differentiating gives the same backward estimate for derivatives, using $b/(c-2a(.019)-.29)<.29$. Thus $H=x-Y_0$ satisfies
$$
 4|H'|\le4r\sqrt{1+.29^2/b}<.0091
$$
by the incoming star norm bound.

Write $P_{-1}=0,\ P_0=1,\ P_{i+1}=2a q_iP_i+bP_{i-1}$. These are absolute first coordinate derivatives at fixed previous coordinate, by alternating signs. Then $P_{i+1}\ge cP_i$ and $P_l\le1.73(1.93)^l$. Indeed $q_i\le.8$ for $0\le i\le l-2$, since $q_{i+1}\ge.5$ and $q_{i-1}\le1.3$. Consequently $q_{l-1}\le1+.3(.8)-1.4(.5)^2=.89$ and $q_l\ge1+.3(.5)-1.4(.89)^2$. Hence $U_0\le1.19$, $U_l\ge.19$, so the telescoping one-step estimate costs at most $e^\kappa<1.73$ beyond $(1.93)^l$.

For an eligible real orbit $\tilde q$ on this arc, summing the difference equations using $a(q_i+\tilde q_i)\ge c$ gives
$$
 \sum_{i=0}^{l-1}|\tilde q_i-q_i|\le(2rb/\sqrt b+h)/(c-1-b)<.031.
$$
The differences $\tilde q_i-Y_i$ start with $0,H$ at $-1,0$ and alternate in sign when nonzero. Their absolute values therefore follow the recurrence for $P$ with coefficients $a(\tilde q_i+Y_i)$ in place of $2a q_i$. The sum of absolute logarithmic coefficient changes is at most $.039/(1-.019)<.04$. Positivity and induction give
$$
 |H|\le1.05|\tilde q_l-q_l|/P_l,\qquad
 \operatorname{sgn}H=(-1)^l\operatorname{sgn}(\tilde q_l-q_l).
$$
Thus the eligible values of $P_l H/h$ lie in an interval of length at most $1.05$ containing zero. Its midpoint $C$ satisfies $|C|\le.525$.

Put $\lambda=7.87,\ y=5.17$. Let $p$ be the degree-at-most-$m$ Chebyshev truncation of $P_lH/h-C$. Denote by $V$ the open ellipse with foci $\pm1$ and parameter $e^{y/m}$. The error is below $.002$ on $[-1,1]$ and below $1.18$ throughout $V$. Indeed on $|w|=\lambda$, the argument $(w+w^{-1})/2$ and its angular derivative have modulus at most $(\lambda+1/\lambda)/2<4$. The angular derivative of the composed $H$ has modulus below $.0091$. Thus its degree-$j$ Chebyshev coefficient for $j>0$ has modulus at most $2(.0091)\lambda^{-j}/j$ by the Laurent expansion and differentiation. On an ellipse of parameter $e^{v/m}$ the degree-$j$ Chebyshev polynomial has modulus at most $e^{vj/m}$. For $v=0,y$ the error is bounded by
$$
 \frac{2(.0091)P_l}{(m+1)h\lambda^{m+1}}\,
 \frac{e^{v(1+1/m)}}{1-e^{v/m}/\lambda}.
$$
Use $m\ge5$, $l\le3(m-3)$ and $1.93^3<\lambda$ to bound this expression by its resulting majorant at $m=5$.

Choose $4.49<T<4.50$ avoiding the moduli of the critical values of $p$ when nonconstant. Set $B=p/T$, $\delta=.118$, $E=\{t\in[-1,1]: |B(t)|\le\delta\}$. This contains all eligible parameters, since $.525+.002<4.49\delta$. On $V\cap\{|B|<1\}$ we have
$$ |H|\le(4.50+.525+1.18)h/P_l=6.205h/P_l. $$

### Real intervals in conformal coordinates

For any symmetric simply connected proper plane domain $D$ meeting the real axis take a conformal bijection $\phi_D:D\to\mathbb D$, normalized at a real point with value zero and positive derivative. It commutes with conjugation by uniqueness. Its real part of the domain, $D\cap\mathbb R$, is one interval, with increasing length coordinate $u_D=\operatorname{atanh}\phi_D$, and density $\lambda_D=u_D'$ there. These lengths use disk density $1/(1-|z|^2)$.

Suppose $p$ is nonconstant. Each component $U$ of $\{|B|<1\}$ meeting the real axis is symmetric, bounded and simply connected. The regular level has smooth Jordan curves as boundary, with no holes by the maximum principle for $B$. Each $U$ maps properly onto the disk under $B$. Under $\phi_U^{-1}$ this map becomes a finite Blaschke product of degree $k_U$, the number of zeros with multiplicity. Indeed divide out the disk factors at its zeros and apply the maximum principle to the quotient and its reciprocal, using properness at the boundary. We have $\sum k_U\le m$.

For each $U$ meeting $E$, let $D$ be the component of $U\cap V$ containing $U\cap[-1,1]$. It is simply connected, as any Jordan curve in the intersection has its interior in both domains. On the common real interval,
$$ \lambda_D\le\lambda_U+\lambda_V. $$
To see this, on the upper half of each domain $A$ consider the harmonic function $(4/\pi)\operatorname{Im}\operatorname{atanh}\phi_A$. It lies between zero and one and vanishes on the real interval. For $A=U,V$ it tends to one at every nonreal upper boundary point by the Jordan boundary extension theorem. The function for $D$ is bounded above by the sum of those for $U,V$ by the maximum principle. At a real level point $B=\pm1$ the derivative is nonzero, so the real axis crosses the level transversely. Thus the only possible real boundary limits outside the open real chord of $D$ are its endpoints, also using transversality for the ellipse. The two real endpoints can be ignored by adding arbitrarily small positive logarithmic barriers diverging there. Take inward normal derivatives at the real axis to obtain the density inequality. Also
$$ \int_{-1}^1\lambda_V\,dt\le \pi^2m/(4y), $$
since $\cos\theta$ maps the strip $|\operatorname{Im}\theta|<y/m$ into $V$, and Schwarz-Pick bounds the length by that of $[0,\pi]$ in the strip, whose central density is $\pi m/(4y)$.

### Charging the number of intervals

Put $q=.183$, $g=2.51$, $\alpha=.158$. For real $|s|<1$ let
$$
 F(s)=\frac1\pi\int_0^\pi
 \log\left|\frac{1-s\alpha\cos\theta}{s-\alpha\cos\theta}\right|\,d\theta
 =\log\frac{1+\sqrt{1-\alpha^2s^2}}
 {\begin{cases}\alpha&(|s|\le\alpha),\\ |s|+\sqrt{s^2-\alpha^2}&(|s|>\alpha).\end{cases}}
$$
The identity follows by factoring the two quadratics in $e^{i\theta}$ after replacing the cosine by $(w+w^{-1})/2$ and using Jensen's circle formula. The logarithmic singularities are integrable. In particular $F$ is nonnegative, $F\ge g$ on $[-\alpha,\alpha]$ and $F(s)\ge-\log |s|$ for $|s|\ge\alpha$.

Write $u=u_U$. Then
$$ \int_{U\cap\mathbb R}F(B(t))\,du \le k_U\pi^2/4. $$
Indeed, for each $w=\alpha\cos\theta$, $(B-w)/(1-wB)$ is still a Blaschke product of degree $k_U$ in disk coordinates, by properness and the argument principle. The disk distance factor of a zero $z$ evaluated at $\tanh u$ is at least $|\tanh(u-\operatorname{atanh}(\operatorname{Re}z))|$, as is seen by squaring and dropping the imaginary part of $z$. Each negative log factor therefore integrates to at most $\int_{\mathbb R}-\log|\tanh u|\,du=\pi^2/4$, by expanding the logarithms in $e^{-2|u|}$ and summing the odd inverse squares. Average the nonnegative integrands over $\theta$.

In each $U$, merge consecutive pieces of $E$ across gaps of $u$-length at most $.4$, filling each such gap. For a gap of length $L$ between two points of $E$, throughout the gap
$$ |B|\le\delta+L^2/4. $$
Indeed at an interior maximum above $\delta$ the derivative vanishes. Send that point and its image to zero by disk automorphisms. The Schwarz lemma for a double zero bounds the image distance factor to the nearer endpoint by $\tanh^2(L/2)\le L^2/4$, which proves the displayed bound by the disk triangle inequality. Thus $|B|\le\alpha$ on every merged interval.

Each remaining gap costs at least $2qg$ in the integral of $F(B)\,du$. For $.4\le L\le.9$, take $i=40,\ldots,89$ with $i/100\le L\le(i+1)/100$ and put $b_i=\delta+((i+1)/200)^2$. The function formula and the bound on $|B|$ give
$$
 L F(B(t))\ge \frac{i}{100}\log
 \frac{2(1-\alpha b_i)}{b_i+\sqrt{b_i^2-\alpha^2}}>2qg
$$
throughout this gap, using the rational checks in the program. For $L\ge.9$ use $.45$ at each end. At distance $v\in[0,.45]$ from an endpoint Schwarz-Pick gives $|B|\le\delta+v$. Thus $F(B)\ge-\log(\delta+v)$, also when $|B|\le\alpha$ since $g>-\log\delta$. By convexity the integral on each end is at least $-.45\log(\delta+.225)>qg$. The same estimate applies on each exterior side of the outermost merged intervals, since $u$ ranges over the whole line in $U$. These exterior charges can use points outside $[-1,1]$.

Consequently, if there are $j_U$ merged intervals in $U$ of total $u$-length $L_U$, then $g(L_U+2qj_U)\le k_U\pi^2/4$. Subdivide each merged interval in the coordinate $u_D$ into intervals of length at most $2q$, with a cost at most one plus length divided by $2q$. Summing the density inequality and using disjointness on the real line bounds the total count by
$$
 \frac{\pi^2 m}{8q}\left(\frac1g+\frac1y\right)<4m.
$$
If $p$ is constant and $E$ nonempty, use $D=V$ alone, with cost at most $1+\pi^2m/(8qy)<4m$.

### Output condition

For each resulting nondegenerate interval, take its $u_D$ midpoint and half-length $q'\le q$. Center a disk coordinate at that midpoint by a real disk automorphism. The inverse coordinate applied to $v\tanh q'$ parametrizes the interval monotonically for $-1\le v\le1$ and maps $|v|<R=5.52$ into $D$, since $R\tanh q<1$. Isolated points have zero measure.

For this complex arc subtract $Y_i$ from the true iterate. The differences satisfy $D_{-1}=0$, $D_0=H$ and
$$ D_{i+1}=-a(2q_i+2W_i+D_i)D_i+bD_{i-1}. $$
The coefficient in modulus is at most $2a q_i\exp(2|W_i|+|D_i|)$. Induction gives $|D_i|\le A_0 P_i/P_l$ for $A_0=6.47h$. Indeed the cumulative exponent before each step is bounded by $2(.008)+A_0c/(c-1)<.04$ using the previous bounds, and $6.205e^{.04}<6.47$. The output arc on $|v|<R$ therefore stays within star distance
$$
 S_0=\sqrt{A_0^2+b(A_0/c+.019(.29)^5)^2}
$$
of the reference endpoint, since $W_l=0$ and $|W_{l-1}|\le.019(.29)^5$. Apply disk Schwarz-Pick to each complex linear functional of dual norm one on the translated output arc divided by $S_0$. On $|v|<4$ this gives star derivative at most $S_0 R/(R^2-16)<r$, as required.

### A scale depending on the preceding high length

Let the high length be $\ell=n+5$, $a'=\min(n,7)$, and set

$$
 K_{a'}=\left\lfloor735(1000/219)^{a'-1}\right\rfloor.
$$

For any integer $1\le K\le K_{a'}$, an exit interval of width $h/K$ permits derivative bound $r/K$ on leaving the stretch. In the high-stretch proof, change the degree $m$ to $M'=m+d$, where $d\ge1$ and $K\le7.87^d$. The number of charts increases by at most $4d$ in the stated upper bound.

Here is the extra control needed on the previous coordinate. The interpolation differences satisfy
$W_i=R_iW_{i-1}$ with $R_\ell=0$ and

$$R_i=b/(2a q_i+aW_i+R_{i+1}).$$

This equation follows by substitution backwards, including when a difference is zero. The denominator has real part at least $1.4-1.4(.019)$ by induction. Thus the ratios have nonnegative real part and modulus below $\tau=.219$. In particular $K|W_{\ell-1}|\le735(.019)\tau^6$.

With $h'=h/K$ and ellipse parameter $\exp(y/M')$, the error at $v=0,y$ is bounded by

$$
 \frac{2(.0091)(1.73)(1.93)^{3(m-3)}}{7h\lambda^{m+1}}
 \frac{\exp(7v/6)}{1-\exp(v/6)/\lambda}.
$$

Indeed $M'\ge6$ and the extra factor $K/\lambda^d$ is at most one. The maximum of this expression occurs at $m=5$. The two errors are below $.002$ and $.777$. Consequently $|H|\le5.802h'/P_\ell$, and the amplitude in the final induction can be $6.05h'$. After multiplication by $K$ the squared output radius is at most
$(6.05h)^2+b(6.05h/c+735(.019)\tau^6)^2$.
The same Schwarz–Pick check gives the claimed derivative. All conformal length and interval counts above apply with $M'$ in place of $m$.

## From graph paths to short returns

Revert to $m$ for the cluster parameter. In the level-13 graph use layers at times 0 through $m+4$. At 0 through 4 and at $m$ through $m+4$ require highs. At 5 and $m-1$ require lows. Require a high immediately before 0 and after $m+4$. From time $m+1$ the program also requires four further highs, through $m+5$. Prune layers backwards and forwards by edge incidence. We may drop internal constraints when it is convenient to bound more paths.

A tube consists of permitted cells at each layer together with their scalar coordinate spans. On layers 5 through $m$, split the widest layer at a bin boundary near its midpoint, then prune backwards and forwards from the split. In each direction stop pruning once a whole layer is unchanged. Each graph path follows one branch and remains in that branch. Continue until every span has at most 320 bins, then split further if necessary to give at most 24 bins at time 5. Thus every label used for a short cluster confines its first low to width at most $24/8192<.003$.

### Coordinate refinement

Let $B=2^{32}$. The routine `tighten` encloses real coordinates in units of $1/B$ with outward operations. Use $[-1.3,1.3]$ throughout, keeping the spans, the previous-coordinate range of the first low cells, and the required six highs at each end. At $m+6$ we may impose a nonnegative value since either the high run continues or the next low follows six highs and is at least $.04$. Intersect the boxes successively with the forward recurrence and, where the sign is known, with the signed square root from

$$x_i^2=(1+b x_{i-1}-x_{i+1})/a.$$

Five sweeps are used. Every intersection contains every real path still under consideration. Discard empty intersections and any tube forcing six consecutive highs strictly between the two specified lows.

### Prices from actual products

Recall that in each alignment the concatenated blocks of an interior cluster have the form $[i,e_i)$ for $1\le i\le4$ and
$e_i=i+4(1+\lfloor(m-i)/4\rfloor)\in[m+1,m+4]$.
Both endpoint metrics are the star metric up to the same constant since their two coordinates are high. The subproduct on $[4,m)$ is common to all four. All its surrounding steps are high, so there one can use $\log L(x)\le\rho+\kappa f(x)$ in the star norm. In particular this decomposition does not need a sign metric at the intermediate cut.

For the central product use interval matrix multiplication with the coordinate ranges of the tube. The identity starts the recursion. For absolute bounds $u,v,w',z'$ on the entries in row order, use the squared Frobenius norm after star scaling,

$$N_*^2=u^2+v^2/b+b(w')^2+(z')^2.$$

This gives a valid price
$$
 (m-4)\rho+\kappa(U_4-U_m)_{\rm low}-\tfrac12(\log N_*^2)_{\rm up}.
$$

At $m=9,11$ also compute a lower bound on the price for each pair of neighboring high types, using all four products as in #280191. In addition to the tests above, require exactly $a'$ highs just before time 0 with a low preceding them, or at least seven highs when capped. Apply the corresponding following test after $m+4$ for $b'$. Propagate interval matrices forward on $[i,5)$ by left multiplication and backwards on $[5,e_i)$ by right multiplication. Take entrywise hulls at joins, retaining the smallest initial lower bound on $U_i$ and largest terminal upper bound on $U_{e_i}$. At each common time-5 cell combine the products in time order. Sum upper bounds on $\log N_*^2-2\kappa(U_i-U_{e_i})$ for the four segments, divide by eight and subtract $m\rho$. Only cells admitting all four alignments can occur. Negating the maximum gives the extra price bound. Take the larger of this and the tube price.

### Refining coordinates from both high stretches

For $m\le16$ do a second calculation for each allowed pair of neighbouring types. Let $L=a'+5$ and $R=b'+5$ be the high lengths capped at 12. Use unknowns at indices $5-L,\ldots,m+R-1$. Initialize to the tightened intervals where available and $[.5,1.3]$ on the extra high coordinates. The left exterior coordinate is in $[-1.3,.5]$ for $L<12$ and $[-1.3,1.3]$ otherwise. The right exterior coordinate is in $[.04,.5]$ for $R<12$ and $[.04,.94]$ otherwise. Indeed the penultimate high is at most $.8$ and the last high at most $.89$ by the recurrence as above. The next coordinate is therefore between $1+.3(.5)-1.4(.89)^2>.04$ and $1+.3(.8)-1.4(.5)^2=.89$. When capped, the chosen highs are just the adjacent twelve, regardless of the full length.

Take centers $t_i$ equal to midpoints rounded down on the $1/B$ grid, with both exterior centers zero. The deviations $e_i=x_i-t_i$ satisfy the exact equations

$$
 a(x_i+t_i)e_i+e_{i+1}-be_{i-1}=f_i,
 \qquad f_i=1+bt_{i-1}-at_i^2-t_{i+1}.
$$

Initially write the left exterior deviation as $y-s_0e_i$ with $s_0=0$ and $y$ in its full interval. Given $e_{i-1}=y-s_0 e_i$, form enclosures for

$$
 D=a(x_i+t_i)+bs_0,\qquad
 y'=(f_i+by)/D,\qquad s'=1/D.
$$

This gives $e_i=y'-s'e_{i+1}$. If a pivot interval contains zero, return the current enclosures without using this sweep. Otherwise store $y',s'$ and continue forward. Starting from the right exterior interval, substitute backwards and intersect each coordinate with $t_i+y'-s'e_{i+1}$. All operations round out at scale $B$. This elimination treats the coefficient $x_i+t_i$ as an interval containing its value at any true solution. It requires neither uniqueness nor convergence. Five passes are used and only an empty intersection excludes a pair.

In each alignment $j=1,\ldots,4$ use any central subinterval $[i,e)$ with $j\le i\le4$ and $m\le e\le e_j$. The omitted parts of the aligned product are all high steps, so the same star norm argument gives the price

$$
 (e-i)\rho+\kappa(U_i-U_e)_{\rm low}-\tfrac12(\log N_*^2)_{\rm up}
$$

with the Frobenius estimate now computed on $[i,e)$. The routine `scores` selects the best lower bound in each alignment and averages these four bounds, rounding down, and the checker takes the maximum with the earlier applicable prices. The original broader tube is still used for distortion and diameter estimates.

### Which transitions need covering

For each tube keep the actual sets of graph cells at its initial and last layers, 5 and $m$. At each time-5 cell, use the reverse graph to mark all possible types of the preceding stretch. An uncapped type $a'$ needs $a'+5$ preceding highs and a low before them. Type 7 needs twelve preceding highs. At each time-$m$ cell, use the forward graph for the following types. The time-$m$ cell is already high, so the corresponding tests need $b'+4$ further highs followed by a low, or eleven further highs for type 7.

The implementation uses one bit per type. Starting with the low mask, move to the preimage in the chosen direction, record the eligible count, and intersect the result with the high mask before continuing. The capped test starts with an unrestricted continuation. Take unions of type masks within each of the two layers, separately. A tube only needs an entry for pairs of set bits. These tests can accept incompatible pairs but they cannot discard an orbit, since its path meets both tests.

For $m=9,11$ restrict the preceding four-alignment table to first cells of the tube before taking the maximum. An empty intersection excludes a pair. In all other cases one prices the tube using the stronger of the applicable product estimates.

### Diameter on one incoming arc

Fix a sequence of exact cluster and high lengths. For each cluster fix the label described below before constructing any covers. Consider any two eligible paths in the same short tube on one incoming arc at the start of the preceding high stretch. Denote their differences by $D_i$ and put $c_i=a(x_i+\tilde x_i)$. Then
$D_{i+1}=-c_iD_i+bD_{i-1}$.

Solving across the preceding $\ell$ highs from the left gives

$$ D_4=tD_5+e,\qquad -5/7\le t\le0,\quad |e|\le .008(3/14)^{a'+5}.$$

Indeed the initial previous coordinate difference is at most $2r/\sqrt b<.008$. A slope and error update to $-1/(c_i-bt)$ and $be/(c_i-bt)$, starting at slope zero. Each denominator is at least $1.4$.

On the next run of $L$ highs, work from the right. Starting at zero slope, substitute $D_{i+1}=sD_i+e'$ in the recurrence. The new slope is $b/(c_i+s)$ and the new error is $-e'/(c_i+s)$. Thus

$$
 D_m=s_*D_{m-1}+e',\qquad 0\le s_*\le3/14,\qquad
 |e'|\le\Delta/(1.4)^{b'+5},
$$

where $\Delta$ bounds the separation of the first low values of the next cluster. For a next interior cluster use $\Delta=.003$. Its label is a short tube, a three-bin group, or one interval of width $h$ in the unbounded tail. These labels work independently of any choices made later inside the group. For the transition into the final exceptional cluster use $\Delta=.5$ since the first low there follows at least six highs. The change costs at most a single factor 167 in the whole estimate, as justified below.

### Joint expansion of neighbouring high steps

On any stretch of $L\ge6$ highs define

$$
 P(L)=(2.9656)^{\lfloor(L-1)/2\rfloor}
       (1.4)^{L-2\lfloor(L-1)/2\rfloor}.
$$

The product of the positive denominators in either elimination above is at least $P(L)$. Indeed on a high pair $x_i,x_{i+1}$ *preceded by a high*, we have $x_i x_{i+1}\ge.34$. If $x_i\ge.68$, use $x_{i+1}\ge.5$. Otherwise the product is at least $x_i(1.15-1.4x_i^2)$ by the recurrence. This concave cubic on $[.5,.68]$ is bounded below by the smaller endpoint value, as checked exactly. Apply the argument separately to the two orbits. The arithmetic-geometric mean inequality gives

$$
 c_i c_{i+1}\ge (2.8)^2\sqrt{x_i x_{i+1}\tilde x_i\tilde x_{i+1}}
 \ge 2.6656 .
$$

In either direction of elimination, consecutive positive denominators have the form $d=c_i+\epsilon$ and $d'=c_j+b/d$ for adjacent indices with $\epsilon\ge0$. Thus $dd'\ge2.9656$. Pair consecutive indices disjointly after omitting the chronologically first high. Each unpaired factor is at least $1.4$. The function $P$ is increasing, so the bound still holds at the capped lengths. Every denominator is at most $2.8(1.3)+3/14<27/7$. Hence $t\le-7/27$ and $s_*\ge7/90$.

Use the resulting smaller intervals for both slopes and replace the two error bounds by

$$
 E_{a'}=.008\, (.3)^{a'+5}/P(a'+5),\qquad
 F_{b'}=\Delta/P(b'+5).
$$

Only the short products use these improvements. The long prefix costs retain the original independent one-step bounds.

Starting from $D_4=tD_5+e$, propagate the coefficients of $D_5$ and $e$ through the tube with the full interval for $c_i$. Subtract $s_*D_{m-1}$ from $D_m$ to obtain $A_*D_5+B_*e$. Write $u$ for a lower bound on $|A_*|$ and $v$ for an upper bound on $|B_*|$. In real units use the time-5 coordinate span $w$ and, when $u>0$, decrease the diameter bound to

$$
 D=\min\left(w,\frac{F_{b'}+vE_{a'}}u\right).
$$

If $u=0$ just use $w$. Replacing $.003$ by $.5$ increases this upper bound by a factor of at most 167. The same is true of the number $\max(1,\lceil KD/h\rceil)$ of intervals needed at any scale. The final exceptional transition occurs at most once.

### Diameter for the retained long prefixes

On the level-12 prefix graph through local time 26 apply the same splitting procedure, now with the memory included in each vertex. This time the cutoffs are 220 bins at any layer and 24 at time 5. The three-bin group label $z$ is retained in addition to the tube. Propagate $D_i=A_iD_5+B_i e$ from the same left boundary relation. At every layer of width $w_i$ for which $|A_i|$ has a positive lower bound, obtain

$$|D_5|\le (w_i+\sup|B_i|(.008)(3/14)^{a'+5})/\inf |A_i|.$$

Use the minimum of all valid bounds and the time-5 width. This estimate needs no condition on the right. At scale $K_{a'}$, record the resulting number of intervals $N_{a'}=\max(1,\lceil K_{a'}D/h\rceil)$ for this tube, together with its additional price $d$. Here and in the short case a cover may depend on the particular incoming arc. The cost bounds are uniform in that arc.

## Summation of costs

Take $t=e^{-s}$ with $s=.0989$. For type $a'$ sum over $n\ge1$ with $\min(n,7)=a'$. Put

$$
 C(n)=4(\lceil(n+5)/3\rceil+3)-1,\quad
 G_{a'}=\sum_n t^n C(n),\quad H_{a'}=\sum_n t^n.
$$

For the capped type use the three progressions starting at 7, 8 and 9. Since $C(i+3j)=C(i)+4j$, the formulas follow by summing a geometric series and its first moment. For the scaled cover put
$G_{a'}(K)=G_{a'}+4d(K)H_{a'}$
where $d(K)$ is the least positive integer with $7.87^{d(K)}\ge K$.

The transfer entry from $a'$ to $b'$ includes the **current** cluster and its preceding high stretch. It pays $t^{m+n}$ since the two lengths are $m-5$ and $n+5$. Write $G$ for $G_{a'}$ and $G(K)$ for $G_{a'}(K)$ within a row. Every entry is a sum of nonnegative upper costs as follows.

**Short tubes, $m\le32$.** Let $J$ be the verified distortion count and $p$ the tube price, including the type-dependent improvement where available. Write $N=\lceil J/K_{a'}\rceil$, $K=\lceil J/N\rceil$. Then $K\le K_{a'}$, $KN\ge J$ and $\lceil J/K\rceil=N$. At any larger integer scale within the cap the subdivision count remains $N$, and neither the chart price nor the number of exit intervals can fall. Use

$$
 t^m e^{-Ap}\min\left\{
  GJ\max(1,\lceil D/h\rceil),\
  G(K)\lceil J/K\rceil\max(1,\lceil KD/h\rceil)
 \right\}.
$$

The second option starts the low steps with derivative at most $r/K$. Its additional subdivision reduces that derivative to at most $r/J$.

**Long groups, $33\le m\le206$.** For each three-bin group $z$, the ordinary cost is

$$ t^m G (e^j+1)e^{-Ap_0}.$$

If $p_0<\beta m+\eta$, we may instead use the sum of

$$ t^m G (e^j+1)e^{-A\max(p_0,\beta m+\eta)}$$

and, with $K=K_{a'}$,

$$
 t^m G(K)(e^j/K+1)e^{-A\beta m}
 \sum_{\substack{\text{prefix tubes meeting }z\\d_m<\eta}} N_{a'}e^{-A\max(d_m, p_0-\beta m)}.
$$

Each path in the second term is both in the group and in a retained prefix tube. Its price is at least $\max(p_0,\beta m+d_m)$. This gives exactly the displayed exponent after factoring out $\exp(-A\beta m)$. For $33\le m\le56$ the program sums these terms directly. For $57\le m\le206$ all retained tubes have $d_m=d<\eta$. Sort the prefix incidences in each group by $d$. For a fixed $m$ find the last index with $d\le p_0-\beta m$. Up to this index multiply the cumulative piece count by the common factor $\exp(-A(p_0-\beta m))$. For later indices use the sum of individually weighted piece counts. The code forms this second sum as an exact integer difference of cumulative sums of already upward-rounded summands. Thus the subtraction removes identical earlier summands exactly and introduces no interval error.

The first term covers paths above the price threshold. The second covers the rest by the retained prefixes. The derivative estimate for $j$ remains valid on every subset of the original group. Either bound applies to the whole group, so take the smaller upper cost.

**Unbounded tail.** For $m\ge207$ use up to 4,000 intervals of width $h$ for $x_5$, which suffice even on the whole coordinate range $[-1.3,1.3]$. The directional continuation bound and the uniform tail price give the geometric sum

$$
 4000\cdot6G\sum_{m\ge207}\exp\big(.595(m-5)-sm-A(\beta m-.034)\big).
$$

The program verifies that the ratio is below one.

### Why the sums multiply

Fix the sequence of interior high types, cluster parameters and labels. A label specifies a tube at short lengths, a group $z$ at intermediate lengths, or one tail interval. These data are fixed before choosing arcs. In particular the lookahead diameter estimate knows the next interval, independently of the way paths inside that label are subsequently split. For each transition choose the cheaper rule for these fixed labels and types. This rule can be used for every compatible sequence of exact lengths, even if the other rule happens to be cheaper for one particular length.

For a fixed exact sequence, each incoming arc has the stated bound on the sum of weights of outgoing pieces. For each outgoing piece we only have to cover its assigned eligible points. The continuous arc can include other points, and overlaps only increase the cost. The sum of the weighted variations at the end is bounded by $2r$ times the sum of the products of these costs. This follows by applying change of variables on the monotone parameter intervals to the eligible sets, using the appropriate uniform price bound on each set. For a retained prefix only its own paths need that price bound. The required sets are measurable by the finite cell and interval tests. Singleton parameter intervals can be discarded in the variation integral.

Each high length is summed only in the cost of its own stretch. The other estimates use its capped type. The label at the next transition is used for its common width bound, never for a finer cost shared by two transitions. Thus summation over exact lengths factors. Summing over labels gives the matrix above, allowing incompatible choices as an upper bound. The last following high stretch leads to the exceptional terminal cluster and is summed separately over its exact lengths. The factor 167 for the last interior cluster is a single constant.

For the resulting matrix $T$, the program verifies $Tv<v$ componentwise on a displayed positive integer vector of length seven. Its powers are summable in the induced weighted supremum norm. Each exceptional low cluster has summable cost bounded by $6\exp((.68-s-.075A)k)$ for length $k$. For any leftover high stretch use the linear chart estimate and at most 4,000 intervals at length six or more, and the unrestricted estimate at shorter lengths. This includes zero or one cluster, the last unmarked coordinate, and empty end pieces. The initial arcs, bounded range of the previous coordinate, and the bounded number of exceptional pieces cost a constant independent of the horizon. The weighted variation sum over all horizons after multiplication by $e^{-sM}$ is therefore finite. Bounding each coefficient proves the second integral estimate. Together with the pointwise derivative bound this proves the claimed upper endpoint.

## Lower endpoint

The lower bound uses equations (11) and (12) of [Newhouse, Berz, Grote and Makino, *On the Estimation of Topological Entropy on Surfaces*](https://www.bmtdynamics.org/pub/papers/HenonEntExp07/HenonEntExp07.pdf). The geometric input is their Theorem 7.2 and the tower argument in Section 5 of that paper, including Theorem 3.3 and Remark 3.5. A compact invariant set supporting the bound lies in $K$. This part relies on their published geometric result. The checker redoes the spectral estimate.

If $A$ is the printed return matrix and $r_i$ are the times, the tower has $r_i$ levels above $i$, consecutive levels joined by one edge and the last level joined to base $j$ with multiplicity $A_{ij}$. At a positive root of

$$
\det(\operatorname{diag}(X^{r_i})-A)=0
$$

a kernel vector extends to an eigenvector of the tower by multiplying its entry at level $j$ by $X^j$, numbering levels from zero. `calc_tower` finds a rational strictly above the exponential of the claimed lower endpoint where this determinant is negative. Its leading term is $X^{52}$, so there is a larger positive root. This suffices for the lower bound on log spectral radius. Rows are multiplied by positive denominator powers, and fraction-free elimination checks every division. The numerical eigenvalue approximation in the paper is not used.

## Arithmetic and independent checks

All numerical decisions use integers and rationals. For $1\le t\le2$, set $w=(t-1)/(t+1)$. `log_fixed` bounds $2\sum_{j=1,3,\ldots,23}w^j/j$ using outward integer rounding at scale $10^{16}$. The tail is positive and at most $3w^{25}$ since $w\le1/3$. Extraction of signed powers of two then gives upper log bounds at scale $10^8$, with the lower bound on $\log 2$ used for negative powers. Exponential lower bounds are positive Taylor sums. For an upper bound after degree $n$, the first omitted term is doubled after checking that subsequent term ratios are at most $1/2$.


For the exponential upper routine `up`, divide the argument by 256. On this smaller argument of modulus at most one use directed arithmetic at scale $10^{30}$. For positive arguments round each Taylor term up through degree 21 and add another copy of the last term to dominate the tail. For negative arguments round the positive series down and reciprocate upwards. Square eight times rounding upwards. All matrix sums and final comparisons use exact fractions.

Transfer sums use the same scale $10^{30}$ for the exponential and the sums $G,H$. Negative arguments below $-100$ in `exp_unit` may be raised to $-100$, which preserves upper bounds. Only nonnegative factors are multiplied. Matrix entries use scale $10^{60}$, rounding the additional divisions upwards. The final comparison uses integer arithmetic.

The graph and large dynamic arrays use signed 64-bit integers. The denominator is at most 8192, indices have magnitude at most 12288 and the supporting line expressions are below $10^{12}$ in magnitude. The image range is at most 4.5 bin widths, hence there are fewer than eight successors per cell. Even eight times the fine square size $24576^2$ fits. The code checks absolute bounds $2\cdot10^8$ on window and one-step weights and $4\cdot10^8$ on paired weights. With at most 207 steps and a sentinel of $-1000\cdot10^8$, a missing path cannot pass the threshold $-500\cdot10^8$, even including the normalized correction. The prefix recursions test validity before admitting a successor. Matrix products, coordinate intervals, propagated differences and transfer arithmetic use Python integers.

The directional tables use units of $2^{-27}$ and upward rounding. `rays` rounds each nonnegative coefficient, including division by $C$, up in units of $2^{-20}$. The two interpolation coefficients are each below 3 after rounding, and the error coefficient below 1. With $|X|<5400$ for the input bin index and $|q|\le10$, the denominator $5d\max(1,|q|)$ is at most 204800. Interpolation numerators before division are bounded by $10\cdot8\cdot2^{20}\cdot4\cdot204800<2^{47}$. Inputs to the weighted sums are checked below $2^{34}$, so their sums including the final upward rounding offset are below $2^{58}$. All larger powers and the conversion to log bounds use Python integers. The number of states is less than $6\cdot10^6$, so indexing the twelve arrays fits easily.

For $A=8.28$ and $s=.0989$ the positive vector used for the final comparison is

```text
(14719217168, 12031078359, 10726419693, 10000000000,
 10453113228, 9629655325, 137013136219)
```

The checker rounds each ratio $(Tv)_i/v_i$ up at scale $10^9$. The comparison requires every rounded component ratio to be strictly below $.999$, leaving slack for the stated rounding. The exploratory search used Codex with model `gpt-6.3-astra`, Python, NumPy and SciPy. SciPy is unnecessary for verification.
