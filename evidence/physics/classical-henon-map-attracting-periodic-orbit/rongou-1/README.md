# How close is a short Hénon sink to the classical parameters?

For $H(x,y)=(1+y-ax^2,bx)$ at $h=(7/5,3/10)$, every periodic orbit of period $p\le117$ anywhere in the plane is a saddle. This includes every orbit in the specified quadrilateral $Q$. In particular the requested interval is

$$0\le \theta\le 1/118.$$

The computation leaves longer periods open. It also quantifies the effect of changing the parameters. If $\|(a,b)-h\|_2\le 1.08803688079007097418\cdot10^{-26}$, every such orbit still has a multiplier of modulus **greater** than $(1001/1000)^p$. Yet at a distance **less** than $1.08803688079007097419\cdot10^{-26}$ there is a period-117 sink in $Q$.

## Eight drops in the distance to a sink

Let $D_n$ be the infimum of the Euclidean parameter distances from $h$ for which there is an attracting cycle in $Q$ of least period at most $n$. Use the same fixed $Q$ throughout. The program shows $D_{100}\ge 6.334\cdot10^{-22}$. Each row below gives

$$N/10^d \le D_n < (N+1)/10^d.$$

On each listed range $D_n$ is constant, and it decreases strictly at the first period of each row.

| Period limit $n$ | $N$ | $d$ |
| --- | ---: | ---: |
| 101 | 41023985939871947 | 38 |
| 102–104 | 2144969271039052617 | 40 |
| 105 | 1932821332732817105 | 40 |
| 106–107 | 813391629702532889 | 40 |
| 108 | 536831314656846412 | 40 |
| 109 | 280634289147014770 | 40 |
| 110–116 | 7534874114128191 | 40 |
| 117 | 108803688079007097418 | 46 |

For each individual period $p$, `radius_num(p)` divided by $10^{46}$ is the radius $\rho$ of a closed disk on which the program excludes all cycles in the stated range of multiplier moduli. It uses $6.334\cdot10^{-22}$ through period 100, the lower endpoint of a row at its first period, and the **upper** endpoint at the remaining periods of that row. A separate existence test certifies a sink at the first period of each row strictly inside its upper radius. Thus the intervening periods cannot reduce the infimum at all. The successive intervals are strictly separated. This reasoning does not require the infimum to be attained.

## Sources and changes

I used Codex with gpt-6.3-astra. The program adapts Apache-2.0 code from [xymoxy #294657](https://github.com/lefttosolve2/open-math-agents/pull/294657) (`4421efae6`, period 110), [7fff-zip #292606](https://github.com/lefttosolve2/open-math-agents/pull/292606) (`de177d7f0`), [detochenko #274138](https://github.com/lefttosolve2/open-math-agents/pull/274138) (`fde5cdbe2`) and [jaykobdetar #262446](https://github.com/lefttosolve2/open-math-agents/pull/262446) (`580e1dd03`). I build on their local sweep bounds, adaptive covers, buffering, marked adjoint solve and one-sided quadratic tests. The marked tangent comes from [laurilehtinen #242178](https://github.com/lefttosolve2/open-math-agents/pull/242178). See also [wtho704 #244384](https://github.com/lefttosolve2/open-math-agents/pull/244384).

The new parts include a growth-rate criterion uniform in two parameters, contraction of the two free endpoints using a single adjoint, a residual evaluation with two exact grids, the support of a Euclidean disk throughout the proof, a return-trace contraction for the last thin boxes, separate rational witnesses and a reduction from the full plane. [Galias and Tucker](https://doi.org/10.1063/1.4913945) found a nearby period-115 sink. [Graham's preprint](https://hexagonmath.org/pdf/2612.01625v1) considers the full plane through period 70. The computation below starts from the coordinate bound in this problem and uses no previously certified exclusions.

## A marked phase valid throughout the disk

Write $a=7/5+\alpha$, $b=3/10+\beta$, with $\alpha^2+\beta^2\le\rho^2$. Any cycle in $Q$ satisfies $|x_i|\le1.33$, $y_i=b x_{i-1}$ and

$$F_i(x)=10+3x_{i-1}-14x_i^2-10x_{i+1}
=10(\alpha x_i^2-\beta x_{i-1}).$$

It suffices to work in this larger coordinate box. No trapping assumption at a perturbed parameter is needed.

Suppose the maximum modulus of a return multiplier is at most $s^p$, $s=1001/1000$. Choose such a largest multiplier $\lambda$ and set $r=|\lambda|^{1/p}$. The determinant gives $\sqrt b\le r\le s$. Transport a corresponding eigenvector both ways by the derivative. Its first component $v_i$ has $v_{i+p}=\lambda v_i$ and cannot vanish identically since the second component is $b v_{i-1}$. Mark a maximum of the periodic sequence $|v_i|r^{-i}$ as index 0. Then $u_i=\operatorname{Re}(v_i/v_0)$ satisfies

$$u_0=1,\qquad |u_i|\le r^i,\qquad u_{i+1}=b u_{i-1}-2a x_i u_i.$$

This works for complex multipliers too. Put $k=11/6$ and $t_i=k^i u_i$ in the past, $t_i=s^{-i}u_i$ for $i\ge0$. Since $k\sqrt b>1$, we have $|t_i|\le1$ throughout. At the mark,

$$2a x_0=b k t_{-1}-s t_1,\qquad |x_0|\le (b k+s)/(2a)<0.555.$$

Exhausting this marked cover proves the multiplier bound. The other multiplier then has modulus less than one by the determinant.

## Why the same exclusion covers the entire plane

The mark argument itself needs no bound on the coordinates. `full_plane` verifies two elementary facts uniformly over the largest disk. First $H(Q)$ lies in the interior of $Q$. Second any periodic orbit with a site $|x_0|\le0.555$ has its **next** point in the interior of $Q$. Hence the whole periodic orbit is in $Q$. The resulting extension also applies to every distance in the table if the restriction to $Q$ is dropped.

Here are the details. Use $M=1.43$, $a_-=1.3999$, $b_+=0.3001$. If $m=\max|x_i|$ on a cycle then $a_-m^2\le 1+(1+b_+)m$. The reverse strict inequality holds at $M$ and the difference increases thereafter, so $m<M$. Write $x=x_0$, $w=x_{-1}$. Either $-M\le w\le 0.93$, or $w>0.93$ and

$$a_- x_{-2}^2\le 1+b_+M-w<M-0.93,\qquad |x_{-2}|<0.598.$$

In the latter case $a_-w^2\le1+b_+\cdot0.598-x<1.18-x$. Taking $q=0.945$ and using $(w-q)^2\ge0$ gives the affine bound
$$w\le \big(q^2+(1.18-x)/a_-\big)/(2q).$$

For each oriented edge from $(s,t)$ to $(u,v)$ in units of $1/1000$ test the sign of
$$(u-s)(1000Y-t)-(v-t)(1000X-s)$$
at the image $(X,Y)$. Negative means strictly inside that half-plane. At the classical parameters this expression for $H(x,y)$ is affine in $y$ and quadratic along any graph $y=y(x)$ with $y(x)$ affine. For invariance it suffices to test the four edges of $Q$, since the top and bottom of each vertical segment are on its boundary. For entrance use $x\in[-0.555,0.555]$ and $y=0.3w$, testing the lower line $w=-M$ and both possible upper lines. The maximum of each polynomial is checked exactly at the two ends and any interior concave vertex. All maxima are below $-1$.

For invariance, changing the parameters perturbs $X$ by $-\alpha x^2$ and $Y$ by $\beta x$. For entrance it also changes the input $y$ by $\beta w$, contributing that amount to $X$. In either case the error in the edge expression is at most $3000\cdot1000\cdot(M^2+2M)\cdot10^{-20}<1$ since the edge differences are below 3000 and the largest disk radius is below $10^{-20}$. Thus the strict signs persist.


For a reproducibility check, the following are the ceilings of the eight maxima at the classical pair. The columns follow the directed edges in the order of the vertices in the problem, starting with the edge from $(-1.33,0.42)$ to $(1.32,0.133)$. Each entry uses the scaled edge expression above.

| Maximized over | Edge 1 | Edge 2 | Edge 3 | Edge 4 |
| --- | ---: | ---: | ---: | ---: |
| Four source edges of $Q$ | -1992 | -275 | -46865 | -5812 |
| Three entrance graphs | -46756 | -291 | -60510 | -1193828 |

For example the most restrictive edge for invariance has exact maximum $-2461260408/8946665$. This leaves more than 275 units of slack before perturbation. The replay only requires one unit on each graph.


## Building and closing the cover

Each column is an interval box of successive $x$ values. `grow` starts with three sites including the restricted mark. Each extension adds a free coordinate at one end. Either choice preserves coverage since a cycle extends in both directions. A split makes two closed children sharing the cut. Up to length 34 each new site splits at zero, then `trim` runs a short sweep at the new end. The widths and choices of which coordinate to subdivide or extend only affect efficiency. Starting at length 59, `prune_open` contracts the endpoints as described below. All open windows use the largest disk.

At length 109 the same cover serves every $p=1,\ldots,117$. `matches` can discard a column if two intervals $p$ sites apart are disjoint. `folded` intersects **all** copies of each residue modulo $p$ and assigns the global interval to any missing site. Rotate the mark with the coordinates. `around` repeats ends across the seam, contracts the extended box and intersects copies again. Only orbit coordinates are identified. Tangent bounds apply on the lifted sequence about the chosen occurrence of the mark, including for $p=1,2$.

`remove_periodic` interleaves these steps with closed splits and cyclic projections. It saves narrow boxes and all remaining candidates for `last`, which uses further subdivisions, local tests, integer projections and, when needed, the trace. Early transfers between lists and chunk boundaries retain all columns. A surviving box after the last round raises an exception. No small-width or iteration cutoff constitutes an exclusion.

## Local enclosures and their error budgets

Assume IEEE binary64, round to nearest with gradual underflow and correctly rounded square root. Use $u=1.12\cdot10^{-16}$ and $\gamma_j=ju/(1-ju)$ for $j$ roundings measured against absolute term sums. This $u$ also bounds the relative difference between the stored constants for $a,b,2a,a/2,bk$ and their respective exact values **anywhere** in the largest disk. Indeed the conversion error is at most $2^{-53}$ and the extra relative displacement is at most $6.334\cdot10^{-22}/(0.3-6.334\cdot10^{-22})$. `RATE` is the rounded $s$. Invalid operations, overflow and division by zero raise. For the bounded local formulas an absolute $10^{-300}$ per elementary operation suffices for underflow within the indicated margins. The homogeneous tangent update has its own floor.

The initial endpoints cover $[-1.33,1.33]$ as checked by integer comparison. For any live interval a midpoint $m$ and half width formed by halving a sum and difference cost at most $1.5\cdot10^{-16}$ each in absolute error. Adding $5\cdot10^{-16}$ to the half width absorbs both and its own rounding to give a covering radius $d<1.331$. Clipping a failed intersection is only for arithmetic on already dead columns.

### Square roots and affine sweeps

`relax` intersects $x_i$ with the positive and/or negative roots of $a x_i^2=1+b x_{i-1}-x_{i+1}$, using the hull when the sign is free. The updated square bounds the next coordinate in the sweep. The root numerator has absolute term sum below 2.74, so five errors cost less than $2\cdot10^{-15}$. The $10^{-14}$ numerator pad also covers padding, division and rounding the root (compare after squaring, at most seven further errors against 2.75). A negative padded upper bound excludes the box. Recomputing $a x_i^2$ costs under $10^{-15}$. Propagating the resulting limits including a possible divide by $b$ costs under $6\cdot10^{-15}$ in numerator units (at most ten errors against 4.82), within the same pad.

`arc` writes three sites in sweep order as $y,x,z$ with $\sigma z=1+\eta y-a x^2$. Forward $(\sigma,\eta)=(1,b)$ and backward $(\sigma,\eta)=(-b,-1)$. Carry a relation $y=M+q(x-m)\pm e$, initially the preceding interval with zero slope. The square remainder lies in $[-ad^2,0]$, giving $\sigma z=A+B(x-m)\pm E$ with

$$A=1-a m^2+\eta M-ad^2/2,\qquad B=\eta q-2a m,\qquad E=|\eta|e+ad^2/2.$$

Intersect $z$ with the implied range. For its new midpoint and radius $m',d'$, invert with $M'=m+(\sigma m'-A)/B$, $q'=\sigma/B$ and $e'=E/|B|$. This supplies the relation for the next step and restricts $x$ to $M'\pm(|q'|d'+e')$. Skipping inversion resets the triple to $(m,0,d)$.

* The inverse thresholds give $|q|\le8.01$, the offset guard gives $|M|<2.75$, and accepting only for stored $E<\mathrm{fl}(|B|d)$ or resetting keeps $e<1.34$. Charge six errors against $1+1.401(1.331)^2+2.75+0.701(1.331)^2$ for $A$, three against $8.01+2.801(1.331)$ for $B$, and six against $1.34+0.701(1.331)^2$ for $E$, including pad arithmetic. These cost less than $5.1,4.1,1.9$ times $10^{-15}$ respectively. Increasing $E$ by $(8+6d)10^{-15}$ permits using stored $A,B$ throughout.
* The radius $|B|d+E$ gets a factor $1+1.2\cdot10^{-15}$ and an extra $2\cdot10^{-15}$. This covers rounding the product, sum, inflation and last addition with at least $1.9\cdot10^{-15}$ left. The endpoint operation and possible division cost less than $10^{-15}$ in numerator units for magnitudes up to 2. Larger magnitudes stay separated from the admissible $|\sigma z|\le1.331$.
* In the inverse, forming $\sigma m'$ costs below $3.1\cdot10^{-16}$. The displacement added to $m$ on a retained inverse has magnitude below 4.1. Subtraction, reciprocal, multiplication and final addition therefore cost in total less than $1.9\cdot10^{-15}+4\cdot10^{-16}/|B|$ including the first error. The slope error times $d'$ is below $5\cdot10^{-16}/|B|$. The code uses $(E+2\cdot10^{-15})|\mathrm{fl}(1/B)|+6\cdot10^{-15}$, losing under $7\cdot10^{-16}$ since $E/|B|<1.332$. Its spare radius covers both costs. Finally $5\cdot10^{-15}$ covers three errors against $8.01(1.331)+1.34$ and the endpoint addition for $x$ in the relevant range.

### Tangent intervals

`strip` sweeps from either end towards the mark. In sweep order the recurrence is $t_{\rm new}=g t_{\rm prev}+2c x t_{\rm cur}$ where $(g,c)=(bk^2,-ak)$ from the past or $(s^2/b,as/b)$ from the future. Maintain $|A t_{\rm prev}-J t_{\rm cur}|\le E$. Multiply the recurrence by $A$ and use $x\in[l,h]$ and $|t_{\rm cur}|\le1$ to get the next triple

$$(gJ+cA(l+h),\ A,\ gE+|cA|(h-l)).$$

Resetting to $(1,0,1)$ is always safe. At the mark $t_{\rm cur}=1$, intersect $[-1,1]$ with $J/A\pm E/|A|$ for the adjacent tangent, using the full interval if $|A|<10^{-80}$. `mark` then applies the marked equation.

Allow five roundings for $g$ and four for $c$. An error in the new first coefficient can go into $E$ since the tangent is bounded by one. Charge $\gamma_7 3.341|J|$ and $\gamma_{10}3.341 E$ for the $g$ terms. By $|l+h|+h-l=2\max(|l|,|h|)$ the two $c$ terms together cost at most $\gamma_{10}2(1.331)(4.672)|A|<1.4\cdot10^{-14}|A|$. The pad $1.5\cdot10^{-14}(|A|+|J|+E)$ covers these and its own rounding. The fresh $10^{-190}$ covers underflow. The final division and endpoint errors are covered by $2\cdot10^{-15}(1+|J/A|+E/|A|)$ and the marked equation uses $10^{-14}$ with both live inputs in $[-1,1]$.

## Using the same parameter at every site

Write $x=c+v$, $|v_i|\le R_i$. Take any weights $w_i$, requiring zero endpoint weights on an open window. Use cyclic subscripts, so in the open case both equations that would reach across the ends have zero weight. Set

$$S=\sum_i w_i F_i(c),\qquad Y_i=3w_{i+1}-10w_{i-1}-28w_i c_i.$$

The exact expansion is

$$S=\sum_i(-Y_i v_i+14w_i v_i^2)+10\left(\alpha\sum_i w_i x_i^2-\beta\sum_i w_i x_{i-1}\right).$$

`fit` tries to annihilate most of $Y$ via tridiagonal elimination with marked weight one. Any finite output satisfying the support restrictions works. For the last term use Cauchy–Schwarz on the **two sums**, giving an absolute bound $T=10\rho\sqrt{U^2+V^2}$ with

$$U=\left|\sum_i w_i c_i^2\right|+\sum_i |w_i|R_i(2|c_i|+R_i),\qquad
V=\left|\sum_i w_i c_{i-1}\right|+\sum_i |w_i|R_{i-1}.$$

In binary64 use $2.67 R_i$ in $U$ since the true $|x_i+c_i|<2.67$. For sign $\epsilon=\pm1$ the cyclic test requires

$$\epsilon S\le T+\sum_i |Y_i|R_i+14\sum_i\max(\epsilon w_i,0)R_i^2.$$

For the open test put the two endpoint linear terms on the left. Use the same bounds for both signs, omitting those two linear costs. To constrain endpoint $i$ retain its computed coefficient $z_i$ on the left, giving bounds on $S+z_i v_i$. Pay $|z_j|R_j$ for the opposite endpoint and include both coefficient errors in the common linear cost. Divide in the correct order for the sign of $z_i$ and intersect. Both endpoints use the original box. A tiny coefficient can simply skip the restriction.

### Residual arithmetic

All weights used here have magnitude below $10^{50}$. Regard the computed binary centers as exact. The challenge is to retain a small $F_i(c)$ when the terms cancel. Round $c$ to the nearest multiples $h,m$ of $2^{-23},2^{-46}$ respectively. The differences $d=m-h$, $r=c-m$ and $c-h$ are exact by Sterbenz's lemma (or subtraction of zero). The nested grids, including ties, give $|d|\le2^{-24}$, $|r|\le2^{-47}$. Evaluate the three parts

$$
\begin{aligned}
 f_0&=10+3h_{i-1}-10h_{i+1}-14h_i^2,\\
 f_1&=3d_{i-1}-10d_{i+1}-28h_i d_i,\\
 f_2&=3r_{i-1}-10r_{i+1}-28h_i r_i-14(c_i-h_i)^2.
\end{aligned}
$$

* The sums $f_0,f_1$ are each evaluated exactly. In $f_0$ the partial sums and products are multiples of $2^{-46}$ of magnitude below 53. In $f_1$ the partial sums and completed terms are multiples of $2^{-69}$ below $3.1\cdot10^{-6}$ in magnitude, and $28h_i$ itself is exact. All fit 53 significant bits.
* For $f_2$ the absolute term sum is below $4.2\cdot10^{-13}$. Even eight roundings cost under $5\cdot10^{-28}$ plus underflow. The first rounding of $f_0+f_1$ now costs at most $u(|F_i(c)|+4.2\cdot10^{-13})$ apart from underflow. After adding $f_2$ and multiplying by $w_i$ the absolute error is bounded by $\gamma_5 |w_i F_i(c)|+10^{-27}|w_i|$ plus underflow.
* There are at most 150 rows. Summation in any order, substitution of computed terms and rounding the error estimate are covered by `weighted_residual`'s $4\cdot10^{-14}\sum_i(|\widehat{\mathrm{term}}_i|+10^{-12}|w_i|)+10^{-100}$. This uses fewer than 160 successive errors on a term. Any cyclic rejection pays the full error in $S$, so the selected direction is sound.

For $Y_i$ four errors against the absolute terms with $|c_i|<1.331$ cost less than $10^{-13}(|w_{i-1}|+|w_i|+|w_{i+1}|)$. For `variation` even if the signed sums cancel, each error is below $\gamma_{160}1.8\sum|w_i|$. The extra $10^{-12}\sum|w_i|$ in each component absorbs this and errors in the radius sums and addition (absolute term sums below $5.5\sum|w_i|$). The factor $1+10^{-12}$ covers squaring, adding, square root, the rounded radius multiplier and final products.

The nonnegative costs and last comparisons in `projection` have a further factor $1+10^{-12}$, with fewer than 200 roundings per path. For `prune_open` the corresponding additive pad is $10^{-12}$ times the sum of $|\widehat S|$, both directional costs and the opposite endpoint plus errors. This covers the same accumulation costs and rounding the signed bounds before division. Floors of $10^{-100}$ dominate underflow even allowing weight multiplication. For $|z_i|>10^{-50}$ the final division, center addition and endpoint pad cost less than $5\cdot10^{-15}$ for displacement at most 2.7. Larger displacements remain beyond the coordinate range.

### Integer projection

`exact` scales endpoints by $2^{61}$, truncates toward zero and expands each side by one unit. Their sum and difference give center $C_i$ and radius $r_i$ in units of $1/K$, $K=2^{62}$. The range checks ensure both fit signed 64-bit integers. Weights are rescaled and truncated to integers of magnitude below $2^{62}$. Products and sums from here use Python integers.

Put $Z_i=(3w_{i+1}-10w_{i-1})K-28w_i C_i$. Collecting terms gives

$$P=K^2 S=\sum_i(10w_iK^2+C_i(Z_i+14w_iC_i)).$$

Subtract $\sum_i(|Z_i|r_i+14\max(\operatorname{sign}(P)w_i,0)r_i^2)$ from $|P|$. Reject only if the difference is positive and its square exceeds $(10\rho)^2((K^2U)^2+(K^2V)^2)$, clearing denominators. The $P=0$ case always survives.

## Resolving the closest approaches

`sharp_check` starts from exact binary endpoint ratios rounded out to the grid $1/K$ with $K=10^{48}$. Now $x=(C+\xi)/K$, $|\xi|\le r$. It first retries the preceding projection with new integer weights from fixed-point elimination. For very thin boxes one more equation can be far more informative than an additional split.

In coordinates $(x_i,x_{i-1})$ the one-step derivative is
$\left(\begin{smallmatrix}-2ax_i&b\\1&0\end{smallmatrix}\right)$, conjugate to the usual derivative by a constant coordinate change. The assumed multiplier bound implies $|\operatorname{tr} DH^p|\le2s^p<3$. Scale each step by $10K$. Its central matrix and only linear perturbation in $\xi$ are

$$A_i=\begin{pmatrix}-28C_i&3K\\10K&0\end{pmatrix},\qquad -28\xi_i e_1 e_1^T.$$

For $z=\lceil K\rho\rceil$, the remaining perturbation has entrywise absolute bound $\left(\begin{smallmatrix}27z&10z\\0&0\end{smallmatrix}\right)$ by $|x_i|\le1.34$. Store triples of central matrix, entrywise linear bound and remainder bound. Combining later steps $(A,P,V)$ with earlier steps $(B,Q,W)$ gives

$$(AB,\ |A|Q+P|B|,\ |A|W+V|B|+(P+V)(Q+W)).$$

This follows by distributing the two products. It permits exact cancellation in central products. Let $t$ be the trace of the final central matrix and $L$ the final remainder bound. By cyclicity the coefficient $u_i$ of $\xi_i$ in the trace is $-28$ times entry $(1,1)$ of $(A_{i-1}\cdots A_0)(A_{p-1}\cdots A_{i+1})$. Thus

$$|t+u\cdot\xi|\le3(10K)^p+\operatorname{tr} L.$$

Scale this inequality by $K/\max(1,\max_i|u_i|)$ and floor its constant and coefficients. Add $1+\sum r_i$ to the rounded-up right side for these changes.

The delay equations give $|B+A\xi|\le E$ with $B_i=K^2 F_i(C/K)$, $A=K F'(C/K)$ and $E_i=14r_i^2+\lceil32\rho K^2\rceil$, since $10(1.34^2+1.34)<32$. Replace the marked row by the trace inequality. For **any** integer matrix $M$,

$$|K^2\xi+MB|\le |M|E+|K^2 I-MA|r.$$

The floating inverse only suggests $M$. The bound is evaluated in integers and division by $K^2$ rounds out. Recenter and repeat, retaining every box unless an intersection is empty or the scalar projection proves exclusion. This use of the trace avoids having to invert a nearly singular periodic system accurately.

## Verifying existence at nearby parameters

The four integers in each `WITNESSES` entry give $a,b,x_0,y_0$ with denominator $10^{140}$. I located candidates by inspecting survivors on larger disks, then refining periodic equations and a small return trace along directions suggested by the projected parameter terms. Optimality of this search plays no role. `nearby` checks both squared distance inequalities exactly and does the following independent proof for each row.

Use integer endpoints in units $1/K$, now $K=10^{165}$. Products take the extrema of the four endpoint products and divide by $K$ with floor and ceiling. Start from a square of radius $R/K=10^{-107}$, $R=10^{58}$. Propagate the whole square for $p$ steps with the chain rule, and propagate its center separately. Every phase before the return lies strictly inside each oriented edge of $Q$, tested on all corners. Every intermediate $x$ interval misses the initial one, so any fixed point of the return has least period $p$.

Write $G=H^p-I$. Let $A$ be the integer midpoint matrix for $K DG$, $W=\operatorname{adj} A$, $\delta=\det A\ne0$ and $P=KW/\delta$. The last inequalities are the rowwise Krawczyk test for $z\mapsto z-PG(z)$. With $g$ enclosing $K G$ at the center and $J$ enclosing $K DG$ on the square they check

$$K|(Wg)_i|+R\sum_j|(\delta I-WJ)_{ij}|<|\delta| R.$$

Here absolute values use interval maxima. The map is a contraction into the square and its fixed point solves $G=0$. The enclosed return derivative has absolute trace below $1/2$ and absolute determinant $b^p<1/2$. A multiplier of modulus at least one would violate the characteristic equation by the triangle inequality. This proves attraction.

## Replay

Run `python3 -I run.py` with assertions enabled and NumPy, using one BLAS thread. The last line contains the exact rational interval for the classical pair. All eight existence checks and the complete exclusion must succeed before that line is printed.

My reference run produced 108,227 columns at length 109 and 1,053,902 folded columns across the 117 periods. Of these 1,488 entered the final stage. None survived. Counts can depend on heuristic decisions. As development checks I also compared the new floating bounds and the integer projection with separate integer calculations on sample boxes and verified the eight sinks by contracting two returns in delay coordinates. The replay requires no saved search data.
