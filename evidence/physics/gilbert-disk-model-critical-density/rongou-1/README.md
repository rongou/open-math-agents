# A lower bound for the Gilbert disk model in the plane

For connection distance one the critical Poisson intensity satisfies
**$0.8905 \le \lambda_c \le 3.372$**.
I prove that at $\lambda=1781/2000$ the component of the added origin
is almost surely finite. Thinning gives the lower bound. The upper endpoint
is the permitted one in the brief, quoted on page 1 of
[Kong and Yeh](https://arxiv.org/pdf/math/0610751#page=1).
The independent upper-bound proposal [#289243](https://github.com/lefttosolve2/open-math-agents/pull/289243)
is separate. The exact threshold remains open.

Run `python -I run.py` in the specified Python 3.12 environment with
NumPy. The program rebuilds the finite test. Floating point proposes
a table. Acceptance depends on rational bounds and integer inequalities.

## Changes and provenance

This adapts the code and parts of the proof of 7fff-zip
[#294350](https://github.com/lefttosolve2/open-math-agents/pull/294350)
at `836a5b9a82318c9d370fe6df2bd671126a71e927` under Apache-2.0.
That proof reached 0.88465. It builds on TataSatyaPratheek (#292853),
Qwert-ly (#286568), detochenko (#284633), Ajaypal260 (#283349) and
earlier work including mrcoven94 (#278732). I retain the terminal
chord comparison, the polar area bounds and the two modular transforms.

The changes by rongou are a joint accounting of two kinds of forbidden
points, a bound that charges the terminal correction according to the
last step length, an angular area bound for partial sectors and a
512-bin state angle with smaller storage. The first two changes are in
Sections 1 and 2. The finite test in Sections 3 and 4 verifies all
41,943,040 states, including states that may be unreachable.

## 1. Accounting for forbidden points

Write $D_A$ for the unit disk about $A$ and $|U|$ for area. Put
$$
 c=1/14,\qquad e(x)=\int_0^1 \exp(-ux)\,du,\qquad
 h_c(x)=e(x)-\exp(-x)-c(1-\exp(-x)).
$$
Give every Poisson point an independent uniform mark on $[0,1]$.
If the origin is in an infinite component then for each $n$ there is
a vertex at graph distance $n$, since the graph is locally finite.
Among shortest paths to such a vertex take one minimizing the sum
of its marks. There are finitely many choices in the disk of radius
$n$. This path $x_0=0,\ldots,x_n$ is chordless, so every pair of
nonconsecutive vertices is more than one unit apart.

Use $D_i=D_{x_i}$. For all valid indices let
$$
 U_j=(D_j\cap D_{j+2})\setminus\bigcup_{i<j} D_i,\qquad
 S_j=D_j\cap D_{j+3},
$$
$$
 Q_j=\big((D_j\cap D_{j+2})\setminus D_{j-1}\big)
       \cap\bigcup_{i<j-1} D_i ,
$$
where $D_{-1}$ and an empty union are empty. The $U_j$ are disjoint
by their first hit. An additional point in $U_j$ with mark below the
mark of $x_{j+1}$ would improve the path. A point in
$E_*=\bigcup_j(S_j\cup Q_j)$ saves at least one edge regardless of
mark, since it touches vertices separated by at least three steps.
For a prescribed path inserted into an independent process the
probability of these necessary conditions, averaged over path marks, is
$$
 \exp(-\lambda |E_*|)\prod_j e(\lambda |U_j\setminus E_*|).
$$
The factors use disjoint regions and distinct marks.

### Why the same charge can be used for both families

At a location list the indices of the disks containing it. Among the
hits at most five can be pairwise nonconsecutive. Their centers lie
in one unit disk and have mutual distances greater than one. Two
directions separated by at most $\pi/3$ would give distance at most
one by the cosine rule, maximizing over both radii at the corners of
$[0,1]^2$. A center at the location already rules out a second center
in such a subset. In particular there are at most ten hits by parity.

Write $u$ for membership in the union of the $U_j$, and $m,q$ for the
numbers of memberships in $S_j,Q_j$. I claim that
$$
  7u+m+q\le14.
$$
Assign each $S_j$ to its hit $j+3$ and each $Q_j$ to its hit $j+2$.
These assignments are injective even across families. A hit assigned
by the first family has a hit three steps earlier, whereas one assigned
by the second does not. Neither can use the first hit, say $f$.
If $u=0$ this suffices. If $u=1$, the hit $f+2$ is present and unavailable
to either assignment. This gives $m+q\le7$ for at most nine hits.
With ten hits all consecutive runs have even length, since choosing
alternate hits starting at the beginning of each run would otherwise
give at least six pairwise nonconsecutive hits. Thus $f+1$ is present
and is another unavailable hit, proving the claim.

Since $e(x+y)\ge e(x)e(y)\ge e(x)\exp(-y/2)$ by positive covariance
of decreasing functions and Jensen's inequality, restoring the part
of $U_j$ inside $E_*$ costs at most half its intensity in the exponent.
The claim pays for this and charges $c$ to each $S_j$ and $Q_j$.
The probability above is therefore bounded by
$$
 \prod_j e(\lambda |U_j|)\,
 \prod_j \exp(-c\lambda |Q_j|)\,
 \prod_j g(x_j,x_{j+3}),\qquad
 g(Z,C)=\exp(-c\lambda |D_Z\cap D_C|). \tag{1}
$$

Integrating (1) over ordered chordless paths in measure
$\prod_{i=1}^n\lambda\,dx_i$ bounds the expected number of such
witnesses and hence the probability of reaching distance $n$.
Indeed, condition on the point count in a disk of radius $n+2$
containing all relevant regions. For $m\ge n$ uniform independent
points the $m!/(m-n)!$ choices of inserted ordered points cancel
the corresponding part of the factorial in the Poisson mass function.
Summing over $m$ gives the stated measure times an independent
Poisson process for all other points.

## 2. A length-dependent terminal correction

For $Z,A,B$ write $a=|Z-A|$, $b=|A-B|$ and let $\alpha$ be the
unsigned turn from $A-Z$ to $B-A$. Zero lengths have measure zero.
Use a positive step function $v(Z,A,B)=v(a,\alpha,b)$ and positive
$w(b)$ with $2w(b)\le v(Z,A,B)\le V(b)\le D$, where $D=12000$.
The nondecreasing cap is
$$
 V(s)=\sum_{i=0}^{N-1} d_i{\bf1}_{s>i/N},\qquad
 d_i\ge0,\quad \sum_i d_i=D.
$$
Use right-closed length bins for $s>0$ and a consistent convention
elsewhere, ignoring null sets.

For $C\in D_B\setminus D_A$ put $s=|C-B|$, $r=|C-A|$,
$L_0=(D_A\cap D_C)\setminus D_Z$ and $x=\lambda |L_0|$.
Write $\ell(r)=|D_A\cap D_C|$ and
$$
 Y_i(r)=\lambda|\{B'\in D_A\cap D_C: |B'-C|>i/N\}|,\qquad
 H(r)=\sum_i d_i\sup_{0\le z\le Y_i(r)}h_c(z).
$$
Here $H\ge0$ since $h_c(0)=0$. We seek one common $\rho<1$ with
$$
 \lambda\int_{D_B\setminus D_A}
 \begin{cases}
 w(s)& C\in D_Z,\\
 g(Z,C)e(x)v(A,B,C)& C\notin D_Z
 \end{cases}
 \,dC \le \rho v(Z,A,B), \tag{2}
$$
$$
 \lambda\int_{D_B\setminus D_A} H(r)\,dC\le \rho w(b). \tag{3}
$$
If $C\notin D_Z$, $g(Z,C)e(x)>1/2$. In fact
$\ell(1)=2\pi/3-\sqrt3/2$, $\lambda\ell(1)<11/10$ and the alternating
series give $e(1.1)\ge1-1.1/2+1.1^2/6-1.1^3/24$ and
$\exp(-1.1/14)\ge1-1.1/14$. The product exceeds $1/2$.

### A bound for the loss from old disks

Given $0\le t\le x$, define
$$
 F(t,x)=e(t)\exp(-c(x-t))-e(x),\qquad
 J(z)=\exp(cz)e(z)=\int_0^1 \exp((c-u)z)\,du .
$$
For $0\le l\le\min(t,Y)$ we have
$$
 l[F(t,x)]_+\le (x-t)\sup_{0\le z\le Y} h_c(z). \tag{4}
$$
Indeed $J$ is convex, so
$F(t,x)\le (x-t)\exp(-cx)(-J'(t))$. Its positive part is bounded
using $\exp(-cl)[-J'(l)]_+$ in place of the last two factors, by
monotonicity of $J'$ and $c\ge0$. Multiplying by $l$ gives (4) since
$-l\exp(-cl)J'(l)=h_c(l)$. This avoids charging every step at the
maximum possible $v$.

### Contraction of the path integrals

For $n\ge2$ form an integral $I_n$ with chordless prefix through
$x_{n-1}$ carrying all factors (1) for that prefix. The last vertex
must be a neighbor of its predecessor and outside the disk of its
second predecessor. If the whole path is chordless include the newly
completed factors of (1) and multiply by $v$ of the final triple.
If the last vertex has an older chord, use only $w$ of the last
length in place of these new factors and $v$. The integral of (1)
over all chordless paths is at most $I_n/\min v$.

Fix the prefix through $x_{n-1}=A$ with preceding vertex $Z$.
Let $O$ be the union of disks strictly before $Z$. In $I_{n+1}$,
$B=x_n$ lies in $D_A\setminus(D_Z\cup O)$ with its new factors
$f(B)\le1$. The last vertex $C$ is in $D_B\setminus D_A$.
For $C\in D_Z$ the terminal weight is exactly $w(s)$.
For $C\notin D_Z$ with no older chord it is
$$
 g(Z,C)e(t)\exp(-c(x-t))v(A,B,C),\qquad t=\lambda|L_0\setminus O|.
$$
Indeed the new $U$ has intensity $t$ and the new $Q$ has intensity
$x-t$. If instead $C$ has a chord to $O$, its weight $w(s)$ is at
most $g(Z,C)e(x)v(A,B,C)$ by the half bound above.

Using $e(x)$ for the regular term, (2) pays for the resulting integral
from the chordless part of $I_n$ with multiplier $\rho$, retaining
$f(B)$. Bound the positive excess by dropping $f$ and $g$ and fix
$C$ outside $D_A\cup D_Z$. The integration variable $B$ ranges in
$L_0\setminus O$, of intensity $t$. Its part with $|B-C|>i/N$
has intensity $l_i\le\min(t,Y_i(r))$. The integrated excess is at most
$$
 [F(t,x)]_+\sum_i d_i l_i \le (x-t) H(r)
$$
by (4). But $x-t$ is exactly the intensity of $B\in L_0\cap O$.
Switch the integrations back. These $B$ are the terminal chords in
$I_n$. For each such $B$, enlarge the $C$ domain to
$D_B\setminus D_A$ and use (3). Thus this excess too is covered
with multiplier $\rho$. It follows that $I_{n+1}\le\rho I_n$.
As $I_2$ is finite and $\min v>0$, the probability of an infinite
component containing the added origin is zero.

## 3. Enclosing all continuous states

Use equal bins in the three state variables $a,\alpha,b$ on $[0,1],[0,\pi],[0,1]$, with counts $(F,L,N)=(128,512,640)$. Coordinates of $C-B$ relative to $B-A$ are length $s$ and either sign of the angle $\theta$. Use $N$ length bins and $M=1024$ angular bins per sign. At radial index $i$ starting at zero the sector area is $\pi(2i+1)/(2N^2M)$. The new state $(b,\theta,s)$ is aligned since $F\mid N$ and $L\mid M$. Endpoints shared by bins can be assigned consistently to either adjacent bin. Upper estimates include boundary points. The test includes even unreachable states.

#### Scalar tables

The code uses $S=10^9$, $T=65536$, $G=10^5$, $E=10^6$. The constants `P0` and `P1` enclose $S\pi$ (for example use Machin's identity with the first ten terms of each alternating arctangent series).

* `cosine` reflects to the first quadrant and rounds the argument down with error below $2/S$. It uses the degree 20 cosine polynomial. For each pair of factorial denominators the two floors cost at most $1+(\pi/2)/(j-1)$ units scaled by $S$. Propagating these errors costs at most $(1+\pi/2)\cosh(\pi/2)<7$ units. The remainder is bounded by $(\pi/2)^{22}/22!$. Thus 12 units cover all errors. Running minima from the left give a nonincreasing lower bound, and running maxima from the right give a nonincreasing upper bound. `arclo` rounds the cosine argument **up** to millionths and finds the last grid point whose cosine lower bound is at least that large. Zero is always a lower angle bound and arguments at most $-1$ give $\pi$. Reflection supplies upper angles.
* For $1\le d\le2$, $\ell(d)=2p-\sin(2p)$ with $p=\arccos(d/2)$, by subtracting the two triangles from their sectors. This expression is increasing in $p$. `lens` brackets $G\lambda\ell(d)$ by evaluating at the two angle bounds, including the cosine error and the floor of the linear term.
* `funcs` uses $x=i/G$ through $2$. The alternating polynomials for $e(x)$ and $\exp(-x)$ end at degrees 19 and 20. The remainders are at most $2^{20}/21!$ and $2^{21}/21!$. The nested floors at scale $10^{11}$ cost at most $\sum_{j\ge0}2^j/j!<8$ units, so 12 units suffice for each. `WEIGHT` and `VOID` are upper values at scale $E$. To upper bound $h_c$ at a node,
subtract one fourteenth of the lower bound on $1-\exp(-x)$
from the upper bound on $e(x)-\exp(-x)$, rounding outward.
`TAX` takes the running maximum and adds 12 millionth units. Between successive nodes $e$ decreases and $\exp(-x)$ decreases by at most $1/G$. This bounds the full supremum in (3), with no monotonicity assumption on $h_c$.

#### Bounding the cost of a terminal chord

At step bin $i$ with right endpoint $y=(i+1)/N$ take
$$
 V_i=\min\big(D,\,60+\lceil D(168y-90y^2+23y^3)/100\rceil\big).
$$
`profile` checks monotonicity and the final value $D$. Take successive
differences from zero to get $d_i$. The verifier checks $v\le V_i$
on every state with this last length.

In `cost_table` bound $Y_i$ on the lower radius grid $r=1+j/R$ with $R=250$.
In polar coordinates about $C$ at radius $u>0$, $D_A$ covers half-angle
$\arccos((r^2+u^2-1)/(2ru))$ after clipping the argument to $[-1,1]$.
For fixed $0<u\le1$ the cosine argument increases with $r\ge1$, so the lower
radius grid suffices. For each of $4N$ equal $u$ bins use the left
endpoint in the nonnegative numerator and the right endpoint in
the positive denominator. Subtracting `arclo` of the negative of
that ratio from $T$ gives an upper angle in units $\pi/T$.

The suffix sums start at bin $4i$ and use weight $2j+1$ for the
zero-based radial bin $j$. Multiply by $\lceil G\lambda\pi_{\rm hi}\rceil$
where $\pi_{\rm hi}=P_1/S$, divide by $T(4N)^2$ and round up. The
factor follows from integrating $2u\,du$ over the bin. This bounds
$G Y_i$ above. Take the smaller of this and the full lens upper
bound. Weight the corresponding `TAX` values by $d_i$ and round the
sum upward after multiplying by $K/(ED)$. The result bounds $KH(r)/D$.

#### Sorting the sectors

Put the positive horizontal direction along $B-A$ and take the positive turn for now. Then
$$
r^2=b^2+s^2+2bs\cos\theta,\qquad \phi=\arg(b+s\exp(i\theta)).
$$
Where $r>1$, both partial derivatives in $b,s$ of the squared radius are positive. For example $2b(b+s\cos\theta)=r^2+b^2-s^2>0$. Thus increasing either length preserves $r>1$ and increases the radius. `bins` uses upper lengths and lower angle to discard only sectors with $r\le1$ throughout. The corresponding squared upper bound assigns the sector to the first upper radius $1+(j+1)/R$ covering that bound, capped at 2, with $R=250$. The squared cuts are exact integers after scaling by $SN^2$. For (3) use the lower lengths and upper angle instead. If that corner gives a certified radius above one, monotonicity starting there gives a lower bound. Otherwise use one. Round down on the radius grid for the cost table.

#### Partial sectors at the disk boundary

Write $b_+$ for the upper length of the $b$ bin. Divide each $s$ bin
into eight equal radial parts. At the upper endpoint $u$ of each part
the admissible angular length is bounded above, in units $\pi/T$, by
$$
 \Theta(u)=T-\mathrm{arclo}(b_+^2+u^2-1,2b_+u).
$$
This follows from the condition $r>1$, using both upper lengths
and the cosine rule. Arguments of `arclo` here are multiplied by a
common denominator to make integers. The code checks that these
bounds are nondecreasing. For sector column $\nu$ put $l=T/M$.
With $j$ the zero-based index on the fine radial grid, the integer
sector weight is
$$
 W_{i\nu}=\left\lceil
 \frac{\sum_{j=8i}^{8i+7}(2j+1)
 \min(l,\max(0,\Theta((j+1)/(8N))-\nu l))}
 {64l}
 \right\rceil .
$$
Thus $\pi W_{i\nu}/(2N^2M)$ bounds the retained area for one sign
of the turn. This weight lies between zero and $2i+1$. The code
omits columns starting at or above the last upper angle. Columns
ending by the preceding row's last upper angle have full weight by
monotonicity. It stores the remaining weights explicitly and uses
them for both (2) and (3). The squared radius test may independently
discard a sector if it certifies $r\le1$ throughout.

#### Radius-dependent angle bound
 Number the radius rows $j=0,\ldots,R-1$. On the retained part of any sector in row $j$ we have

$$
r\ge r_j^-=\max(1,1+j/R-0.007).
$$

Indeed, if $j>0$, the computed squared upper radius exceeds $(1+j/R)^2$. Its excess over the exact squared radius at the upper lengths and lower angle is at most $48/S$, including the upward cosine allowance. At that corner the exact radius is at least $1+j/R-48/S$ (divide the squared error by the sum of the radii). The vector can move by at most $2/N+\pi/M$ within the sector. The total loss is below $0.007$. For $j=0$ we just use $r>1$.

The true horizontal component is positive by $2b(b+s\cos\theta)>0$. Replacing the lengths and angle by midpoints moves the vector by at most $1/N+\pi/(2M)$. Evaluating the two trigonometric components adds at most $12\sqrt2/S$. Clamping a nonpositive computed horizontal component to one integer unit costs at most a further $1/(2NS)$, because projection onto the nonnegative half-plane cannot increase the distance to the true vector. Thus the total displacement is less than $e_*=0.003097$. Tangency to the error disk bounds the angular displacement by $\arcsin(e_*/r)$.

The nonnegative computed slope and each tangent cut are floored to millionths. Since arctangent is 1-Lipschitz and the unrounded cuts have angular errors below $3\cdot10^{-8}$ by the sine and cosine bounds, this contributes at most $2.03\cdot10^{-6}$ radians to the distance from the assigned bin. Multiplying the total error by $r\le2$ and using convexity of arcsine gives

$$
r\left(\arcsin(e_*/r)+2.03\cdot10^{-6}\right)
\le \frac{e_*}{\sqrt{1-e_*^2}}+4.06\cdot10^{-6}<\frac{65\pi}{T}.
$$

For state angle index $m$ and direction index $k$ the center separations are $m-k$ and $m+k+1$ bins, folded into $[0,L]$ by reflection and periodicity. They correspond to the angle $\beta$ between $A-Z$ and $C-A$. Folding does not enlarge errors. In units $\pi/T$, the two half-widths together contribute $T/L=128$ and the additional error is at most $\delta_j=\lceil65/r_j^-\rceil$. The kernel uses both endpoints of this angular enclosure, clipped to $[0,T]$. The allowance ranges from 161 to 193 units.

#### Kernel at an upper radius and an angular bin

For $d=|Z-C|$ use $d^2=a^2+r^2+2ar\cos\beta$. Maximize over the endpoints of the $a$ bin by convexity, use the upper $r$ by $r\ge a$, and the cosine upper bound at the lower angle. If the result is at most one, store zero as a flag to use $w(s)$. Otherwise round the upper distance up on the $1/4096$ grid from 1 to 2, with larger bounds using zero lens area. The squared cuts in `kernels` are rounded down, which is safe for an upper distance. `penalty` bounds $E g(Z,C)$ from above.

For the surviving area $|L_0|$ integrate in polar coordinates about $A$. At radius $u$ the arc of $D_C$ has half-width $p$ and the arc outside $D_Z$ has half-width $q$, with
$$
\cos p=\frac{r^2+u^2-1}{2ru},\qquad
\cos q=\frac{1-a^2-u^2}{2au}
$$
after clipping to $[-1,1]$. The first argument increases in $r\ge1$ and is convex in $u$. For each of $U=4096$ radial bins take the upper $r$ and use both endpoints in $u$ to bound $p$ below. The second argument decreases in $a,u\le1$, so use both lower endpoints for a lower $q$. A zero lower denominator can always use half-width zero.

The arcs have center separation $\beta$. Their common angular measure is
$$
[p+q-\beta]_+ - [|p-q|-\beta]_+ + [p+q+\beta-2\pi]_+ .
$$
The first two terms give the ordinary interval overlap. The last adds its wrapped part. This is nonincreasing in $\beta$ since the last term can grow only where the first two together decrease at rate one. Use the upper angle. `hinge` evaluates the sums without sampling. With $B=T/L$, the upper angles below $\pi$ are $mB+\delta_j$ for $m=1,\ldots,L-1$ in units $\pi/T$. Hence a hinge $[h-mB-\delta_j]_+$ equals $[[h-\delta_j]_+-mB]_+$. Split the nonnegative shifted threshold $iB+a$ between nodes $i,i+1$ with integer weights $B-a,a$. This gives the exact hinge because its dependence on the threshold is linear between nodes. Two suffix sums evaluated at position $m+1$ supply the factors $[i-m]_+$ and $[i+1-m]_+$ for those weights. The wrapped term uses $[y]_+=y+[-y]_+$. At the two clipped upper angles the overlap is exactly $2[p+q-\pi]_+$ and is summed separately. With angular units $\pi/T$, the weights $(2i+1)$ on radial bins give an area multiplier $\pi/(2TU^2)$. This yields a lower bound on $Gx$ after rounding down. Multiply the resulting upper bounds on $e(x)$ and $g(Z,C)$ and round up at scale $K=7700$, capping at one in real units. On a mixed bin this also covers any terminal chord because the two real upper bounds before rounding dominate $1/2$ in product and $w\le v/2$.

## 4. Exact contraction check

Put
$$
Z_0=\left\lfloor\frac{2N^2 M K\cdot100000S}{89050\,P_1}\right\rfloor
=2308855901377.
$$
This is `Z` in the code. It is a lower bound on $2N^2 M K/(\lambda\pi)$. For (3) add the integer costs at scale $K$ times $W_{i\nu}$ for one sign and multiply by $2D$. The integer quotient by $Z_0$ plus one gives $w$ with strict slack.

For (2), `approx` proposes an integer $v$ using FFTs. The independent test `certify` requires $0<v\le V_i\le D$, $2w\le v$ and checks every entry of (2) with strict slack. The sum $Y$ to compare with $Z_0 v$ uses $W_{i\nu}$ times either the regular integer kernel times the next $v$ or $K$ times the next $w$. There are finitely many ratios in both tests, so the strict inequalities give a common $\rho<1$.

Here are details of the exact fast summation.

1. For each $b$ bin form two histograms, for the weights $W_{i\nu}v$ and $W_{i\nu}w$ of the next state. Group by the upper radius bin and the direction index $k$ of $C-A$. A discarded sector goes to a separate sentinel. Duplicate each direction into $-k-1$ modulo $2L$. Extend the regular kernel by even reflection. The other kernel is $K$ at the zero flags and zero elsewhere. Circular convolution of each kernel with its histogram, evaluated at $j$, now gives exactly the two signs $j-k$ and $j+k+1$. Sum over radius bins and the two kernels.
2. `transform` uses the ordinary bit-reversed radix-two transform modulo each of $P=167772161$ and $Q=469762049$. For each modulus $p$ the code checks that $\omega=3^{(p-1)/(2L)}$ has $\omega^L=-1$ modulo $p$. Thus $\omega^{2L}=1$ and the sum of every nonconstant Fourier character is zero. Indeed for $0<k<2L$ write $k=2^r d$ with $d$ odd. Shifting the summation index by $L/2^r$ negates the sum and 2 is invertible. This proves inversion and convolution here without needing a primality assumption. Each butterfly combines even and odd subtransforms as $a\pm\omega^j b$ with the root appropriate to its length. The inverse reverses the powers and divides by $2L$ modulo $p$.
3. The histogram is invariant under $j\mapsto-1-j$, and the kernel under $j\mapsto-j$. Consequently the transform of the convolution with positive powers satisfies $\widehat Y(-u)=\omega^u\widehat Y(u)$. This supplies the omitted frequencies in `block_residue`. Frequency by frequency, integer matrix products sum over radius bins and kernels. `spot_check` also computes 16 entries directly from the ungrouped sectors, including both signs, and requires equality.
4. The unreduced $Y$ is nonnegative and at most $2N^2MKD=77510737920000000<PQ=78812994116517889$. Hence the two residues determine $Y$ uniquely. The code uses the modular inverse of $Q$ modulo $P$ and tests the reconstructed integers strictly against $Z_0v$.

#### Integer ranges

The proof calculations use signed 64-bit integers where needed.
The sector indices $0,\ldots,63999$ and the discard value 65535
fit unsigned 16-bit storage. Masks exclude the discard value from
all sums. The kernel entries through 7700, the proposed vector entries
through 12000 and the transformed kernel entries modulo either modulus
fit signed 32-bit storage. The latter are widened before matrix products.
The limits on $v$ are checked after conversion to integer storage.
The approximation may use single precision because it only proposes a witness. Python scalars form $Z_0$ with unlimited precision. The cosine recurrence uses products below $1.6\cdot10^{18}$. The inverse cosine numerators before multiplication by $10^6$ are bounded by $4R^2U^2$, giving products below $4.195\cdot10^{18}$. The angular sums before area scaling are bounded in magnitude by $6TU^2$ even allowing for the three separate terms. After scaling by $\lfloor G\lambda P_0/S\rfloor$ this is below $1.85\cdot10^{18}$. The squared distances for the chord test use at most $9(FR)^2(S+12)<9.217\cdot10^{18}$. The slope numerators are at most $2N(S+12)E$. The function tables have products below $3\cdot10^{16}$ and multiplying the two upper function values by $K$ costs less than $8\cdot10^{15}$. Untransformed sums, including the direct tests, fit by the bound on $Y$. Individual modular products fit, with each inner matrix product reduced after at most 32 terms and $32(Q-1)^2+Q<2^{63}$. Reconstruction uses products below $PQ$ in absolute value. No floating approximation to a sign, transcendental function or integral enters the acceptance test.

The new boundary calculation has integer inverse-cosine numerators
bounded by $4(8N)^2$ before scaling by $10^6$. Its sector numerators
are at most $64(T/M)(2N-1)$. The new cost table uses $4N\le U$ in
the inverse-cosine bounds, and $T(4N)^2\lceil G\lambda P_1/S\rceil$
bounds the scaled suffix sums. The weighted cost sum with the $K$
factor is below $KD(E+32)$ by the bounds on the scalar functions and
$\sum d_i=D$. All these bounds are below $2^{63}$.
