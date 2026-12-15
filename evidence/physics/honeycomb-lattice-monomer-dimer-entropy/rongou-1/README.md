# Nine moments for honeycomb monomer–dimer entropy

For all matchings at unit activities I get an interval of width
**$1.09483761\times10^{-122}$** for the natural-log entropy per
vertex. Both endpoints in `claim.json` are strictly inside the proposal
in [#292418](https://github.com/lefttosolve2/open-math-agents/pull/292418).
The width falls by a factor of 418.08. The exact value remains open.

Run `python -I run.py` with the project Python 3.12 and NumPy. The final
line gives the interval. The computation does not use earlier bounds.

## Changes and credit

* I evaluate one more strip, giving moments through order eight.
  A trial vector for the largest strip has 9,834,496 entries. I use
  16 signed digits per entry and compute all modular inputs together,
  reusing their three-byte slots for the outputs. During the search I
  increase the precision of both factors and the vector in stages.
* I use the fourth powers of the singular values to control the trace
  error. At order eight the squared Frobenius norm after scaling is
  about 1.25736, above the earlier cutoff of 1.249. The fourth-power
  sum is below 1.0043. This also lets me reduce the circumference
  from 416 to 220 two-vertex cells.
* I refitted both spectral tests at this circumference. With the
  additional moment, both final tests can use cubic polynomials squared
  times a linear weight.

The code and argument adapt Apache-2.0 work by
[s-d-h #292418](https://github.com/lefttosolve2/open-math-agents/pull/292418)
at `bf20b2ef2b05c76a22599d8458daab4343d45c18`. I retain the column
geometry, reflection, mixed-trace filters and directed logs. The code
header credits [Ajaypal260 #285469](https://github.com/lefttosolve2/open-math-agents/pull/285469),
[TheBeems #267863](https://github.com/lefttosolve2/open-math-agents/pull/267863),
[MoistGavin #267256](https://github.com/lefttosolve2/open-math-agents/pull/267256),
[Moussan #261607](https://github.com/lefttosolve2/open-math-agents/pull/261607)
and [NickPlaysCrypto #251469](https://github.com/lefttosolve2/open-math-agents/pull/251469).
The compressed rank-196 boundary matrices are the witness from
[Igor Kotenkov #222235](https://github.com/lefttosolve2/open-math-agents/pull/222235).
Their defining integers and all needed checks are in the program.

## Cylinder and plane

Set $m=220$. For each of the $2m$ vertices around a periodic row,
the matrix of allowed left and right horizontal bits, given the
incident vertical bit, is
$$
 T_0=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 T_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
For masks $a,b$ of length $m$ put
$R_{ab}=\operatorname{tr}\prod_j T_{a_j}T_{b_j}$. The trace sums
exactly the allowed horizontal edges. Vertical edges alternate in the
brick wall, so the cylinder of height $2h$ with free ends has count
$[(RR^\top)^h]_{\varnothing,\varnothing}$. All entries of $R$ are
positive by choosing no horizontal edges. Cyclicity gives commutation
with cyclic shift and identifies $R^\top$ with $R$ times one shift.
Thus $R$ is normal and symmetric on the shift-invariant subspace.
Its positive Perron vector is shift invariant by uniqueness. For
Perron value $\lambda$ the cylinder entropy is $\log(\lambda)/(2m)$.

For a finite graph the modulus of the matching polynomial at $i$
is its number of matchings. Therefore the log per vertex is the
average of $\frac12\log(1+x^2)$ on the roots with multiplicity. By
[Abért, Csikvári and Hubai, Theorem 2.2](https://arxiv.org/pdf/1405.6740#page=5)
the root measure is the vertex average of the spectral measures at
the roots of the trees of self-avoiding walks. In degree at most
three the support satisfies $x^2\le8$ by the tree spectral bound
there. Moment $2j$ counts returns of length $2j$, reaching depth
at most $j$. For $j<2m$ the path trees agree to that depth away
from the free boundaries. Indeed, a lift meeting another copy of a
visited vertex needs at least $2m$ horizontal steps. For fixed $j$
the proportion near the free boundaries tends to zero.

Writing $x^2=4+4\cos\theta$ gives
$\frac12\log(1+x^2)=\log2+\Re\log(1+e^{i\theta}/2)$.
The first $2m-1$ cosine terms are polynomials in $x^2$ of degrees
below $2m$, so their averages agree in the two limits. The two
remaining tails together cost at most
$2\sum_{j\ge2m}1/(j2^j)\le2/((2m)2^{2m-1})$.

## Strip moments

For the given integer matrices $A_0,A_1$ of order $n=196$ and scale
$s=10^{65}$ define the shift-invariant
$f(a)=\operatorname{tr}\prod_i(A_{a_i}/s)$. For $0\le k\le8$
stack $k$ copies of $R$ in the same orientation. In each column
of two sites per row use horizontal masks $x,y$ of length $k$
and endpoint bits $a,b$. Define matrices $W_{ab}$ by
$$
 (W_{ab})_{xy}=
 \sum_{a_0=a,\,a_k=b}\prod_{j=1}^k
 (T_{a_{j-1}}T_{a_j})_{x_j y_j}.
$$
Only the intermediate bits are summed. At order zero take
$W_{ab}=\delta_{ab}$. Define
$$
 H=\sum_{a,b} W_{ab}\otimes A_a\otimes A_b,\qquad
 (Hv)_x=\sum_{a,b,y}(W_{ab})_{xy}A_a v_y A_b^\top.
$$
Closing the horizontal masks and both boundary indices after $m$
columns proves
$M_k=f^\top R^k f=\operatorname{tr}((H/s^2)^m)$.
The code checks the reflection identities
$A_a^\top=P A_a P$ for the supplied diagonal signs $P$, and
$(W_{ab})_{xy}=(W_{ba})_{\mathrm{rev}(y),\mathrm{rev}(x)}$.
Here rev reverses bit order. Consequently the orthogonal involution
$(Jv)_x=P v_{\mathrm{rev}(x)}^\top P$ satisfies $H^\top=JHJ$.

## Fourth-power bound and the leading term

Let $v$ be the proposed integer vector and $h$ the checked positive
scale. Put $B=H/h$, $x=v/\|v\|_2$, $w=Jx$ and $\epsilon=10^{-65}$.
The program verifies
$$
 \|Bx-x\|_2<\epsilon,\qquad w^\top x>0.9,\qquad
 \|BB^\top\|_F^2<1.0043.
$$
For the last test expand $HH^\top$. Each term is the tensor product
of $W_{ab} W_{cd}^\top$, $A_a A_c^\top$ and $A_b A_d^\top$.
The squared Frobenius norm is the sum over pairs of terms of the
three Frobenius inner products multiplied together. The code forms
two small Gram matrices of flattened pair products and pairs their
indices in this order. The $W$ products have at most 256 terms each
bounded by $2000^2$ after explicit checks. They fit in signed 64 bits.
The Gram sums, boundary products and final comparison use Python
integers.

In an orthonormal basis starting with $x$ write
$B=\left(\begin{smallmatrix}t&b^\top\\ c&D\end{smallmatrix}\right)$.
We have $|t-1|,\|c\|_2<\epsilon$. The upper left entry of
$BB^\top$ is $t^2+\|b\|_2^2$. Its lower right block is
$cc^\top+DD^\top$, whose Frobenius norm dominates $\|D\|_2^2$
by the positive semidefinite order. Thus
$$
 (t^2+\|b\|_2^2)^2+\|D\|_2^4<1.0043 .
$$
In particular $\|b\|_2<1/2$ and $\|D\|_2<0.26$.
On the real interval $|u-1|\le4\epsilon$ the inverse
$(uI-D)^{-1}$ has norm below 4 by the geometric series.
The continuous map $t+b^\top(uI-D)^{-1}c$ sends this interval
into itself. A fixed point $\alpha$ gives an eigenvector $x+e$
with $e\perp x$ and $\|e\|_2<4\epsilon$.

Reflection gives $\|B^\top w-w\|_2<\epsilon$. Put
$\rho=w^\top Bx/(w^\top x)$, so $|1-\rho|<\epsilon/0.9$.
Using $w^\top(B-\rho I)x=0$ gives
$$
 |\alpha-\rho|
 =\left|\frac{w^\top(B-\rho I)e}{w^\top(x+e)}\right|
 \le\frac{(1+1/0.9)\epsilon\cdot4\epsilon}{0.9-4\epsilon}
 <16\epsilon^2 .
$$

In complex Schur form $S$ of $B$, the diagonal of $SS^*$ contains
row squared norms, each at least the squared modulus of the
corresponding eigenvalue. Summing their squares bounds the sum of
fourth powers of eigenvalue moduli by $\|BB^\top\|_F^2$. Removing
$\alpha$ leaves less than $1.0043-(1-4\epsilon)^4<0.26^4$.
For $m\ge4$ the sum of remaining $m$th powers in absolute value is
at most $0.26^m$. Hence we raise the endpoints
$h(\rho\pm16\epsilon^2)/s^2$ to power $m$ and allow error
$(0.26h/s^2)^m$ on either side.

## Packed integer checks

Power iteration and defect correction propose $v$. The final check
starts again from its sixteen signed 16-bit digits in radix $Q=65536$.
Thus each entry has magnitude less than $Q^{16}$. All checks below
use the full matrices. With $S$ the maximum absolute row sum of a
boundary matrix, every entry of $Hv$ has magnitude at most
$$
 L=Q^{16} S^2\max_x\sum_{a,b,y}(W_{ab})_{xy}.
$$
Use distinct trial-division primes $2^{21}<p<2^{22}$ with product
$M>4L$. For each prime compute $A_a v_y$, mix by $W$ and multiply
on the right by $A_b^\top$, summing over $b$. Between stages reduce
by subtracting integer multiples of $p$ and check the remainder
magnitudes are below $2^{22}$. A low unsigned 16-bit word and
a high signed byte store each residue without loss.

For the widest strips the mix processes one bit at a time. For an
input pair indexed by the current vertical bit and the outgoing
horizontal bit, the four values $(a,b,c,d)$ in order $00,01,10,11$
become $(2a+b+c+d,a+b,a+c,a)$ indexed by the next vertical and
incoming horizontal bits. This is the expansion of $T_iT_j$.
Composing these steps sums over the intermediate vertical bits.

The binary64 products in this check operate on integers. The following
absolute bounds are below $2^{53}$, including any partial dot sums.

* Converting an input uses at most 16 terms of size $2^{15+22}$.
  A boundary product uses at most $392$ terms of size $2^{44}$.
  The dense mix has row sums below $2^{29}$ by a check. In the
  bitwise mix the maximum absolute entry grows by at most five
  per step for eight steps.
* For reduction only the choice of an integer quotient uses a
  floating division. At input conversion the magnitude of the
  rounded quotient is at most $2^{21}$. Elsewhere it is checked
  below $2^{31}$. Thus the multiple subtracted is exact. The small
  checked differences are exact integers as well. A quotient off
  by one cannot change the congruence.
* To recover entry $z$ of $Hv$, store the canonical residues
  $c_p=z(M/p)^{-1}\bmod p$. This last modular multiplication fits
  below $2^{44}$. The integer nearest to $\sum_p c_p/p$ is exactly
  the multiple of $M$ to subtract from $\sum_p c_p(M/p)$ because
  $|z/M|<1/4$. Flooring each term at 32 fractional bits incurs
  total error below $40/2^{32}$. Shifted numerators are below
  $2^{54}$ and their divided sum below $40\cdot2^{32}$.

The leading entry is recovered separately with Python integers.
The program checks its positivity and takes the scale $h$ to be
its quotient by $Q^{15}$ rounded down. For each tile the code
reconstructs $Hv-hv$ directly by subtracting digit expansions of
$hQ^j$ with coefficients from $v$. At most 40 products of size
$2^{38}$, one term with multiplier at most 40 and 16 products
of size $2^{31}$ contribute per digit before carrying. Signed
64-bit arithmetic suffices for carries. The code provides at least
48 guard bits above $M$, checks the last digit and drops no carry.

The sum of the maximum absolute digits times their place values
bounds the maximum absolute residual entry. Multiplying its square
by the dimension bounds the squared residual norm. Dot products for
$\|v\|^2$, $(Jv)^\top v$ and $(Jv)^\top(Hv-hv)$ use signed digit
planes. Each dot uses $196^2$ terms of size at most $2^{30}$ before
conversion to signed 64-bit integers, with at most 256 such dots
added. The remaining shifts and sums are Python integers. These
give the tests above and $\rho=1+(Jv)^\top(Hv-hv)/(h(Jv)^\top v)$.

## Bounding the other real eigenvalues

On the shift-invariant subspace $M_3/M_2$ is the Rayleigh quotient
at $Rf$. Set $t=M_{3,\mathrm{lo}}/M_{2,\mathrm{hi}}>0$.
The Perron value of $R/t$ satisfies $\Lambda=\lambda/t\ge1$.
We certify the other real eigenvalues lie in
$[a,b]=[-0.00684,0.13390941]$.

For $1\le p+q\le14$, normality identifies the sum of $z^p\bar z^q$
over the entire spectrum of $R/t$ with
$\operatorname{tr}(R^p(R^\top)^q)/t^{p+q}$. Contract this torus
along the other direction. A column transfer $C$ has $p+q$ bits.
Its entry between masks $x,y$ is a vertical trace of local matrices
indexed by vertical bits $i,j$. Use $(T_iT_j)_{x_l y_l}$ in the
first $p$ rows and $(T_iT_j)_{y_l x_l}$ in the remaining $q$ rows.
The function `step` carries both possible initial bits and closes
the trace. Closing the $m$ columns gives the numerator
$\operatorname{tr}(C^m)$. Conjugation makes the sum symmetric
in $p,q$.

All entries of $C$ are positive by setting all vertical bits to
zero. Exact positive-vector inequalities give $l\le\rho(C)\le u$.
The sum of the tensor squares of the four local matrices over the
horizontal bit pair is unchanged by reversal. Raising that sum to
power $p+q$ and tracing gives $\|C\|_F^2$ by expansion. The program
checks $\|C\|_F^2\le5l^2/4$. Schur triangularization bounds the other
eigenvalue moduli by $l/2$. Thus with
$\eta=(2^{p+q}-1)2^{-220}$ the numerator lies in
$[l^m(1-\eta),u^m(1+\eta)]$.

The two supplied filters $P(z,\bar z)$ have real coefficients
symmetric in the exponents and are therefore real valued. For
each filter, the code checks that on the real line the coefficients
of the translated polynomial in $u$ have one strict sign, both at
$1+u$ and at the tested outer ray $a-u$ or $b+u$. Thus $|P|$ is
nondecreasing for $u\ge0$ on each ray. Expanding $P^2$ and taking
signed mixed-trace bounds gives a total below
$P(1,1)^2+P(c,c)^2$ for the tested endpoint $c$. The Perron term
contributes at least the first square, excluding any other real
eigenvalue on the outer ray. The coefficients were proposed by
inverting an approximate mixed-moment Gram matrix. Their validity
depends only on the exact tests.

## Degree-eight endpoint tests

Let $\mu$ be the spectral measure of $R/t$ at $f$ in the
shift-invariant subspace, scaled by $t^2/M_{2,\mathrm{hi}}$.
Its first nine moments are $M_j t^{2-j}/M_{2,\mathrm{hi}}$.
For each $c=a,b$ take a separate cubic $Q_c$ and let
$D_c=\int (x-c)Q_c^2\,d\mu$,
$N_c=\int x(x-c)Q_c^2\,d\mu$. On the support $[a,b]\cup\{\Lambda\}$
we have $(x-\Lambda)(x-a)\le0$ and $(x-\Lambda)(x-b)\ge0$.
The program checks both denominators strictly positive, so
$$
 N_a/D_a\le\Lambda\le N_b/D_b.
$$

To select the cubics set $Q=1+(x-1)P$ and use the stationary
equations for $\int(x-1)(x-c)Q^2\,d\mu$ with midpoint moments.
For $h_j=\int x^j(x-1)^2(x-c)\,d\mu$ these are
$\sum_j(h_{i+j+1}-h_{i+j})P_j=-h_i$.
Cramer's rule gives integer polynomial coefficients after common
scaling. Optimality is unnecessary. The integral bounds use signed
coefficients and moments rounded outwards at $10^{-174}$.

Finally multiply by $t$, take the natural logarithm, divide by
$2m$ and include the cylinder error. The log routine extracts powers
of two and sums 180 terms of $2\operatorname{atanh}((y-1)/(y+1))$
for $1\le y\le2$ with outward integer rounding. The positive tail
is at most $2\cdot3^{-361}/(361(1-1/9))<10^{-158}$. The program
rounds out to 136 places. The claimed interval uses 130 places
with additional room on both sides.
