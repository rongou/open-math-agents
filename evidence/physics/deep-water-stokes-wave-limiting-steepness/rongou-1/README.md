# Steepness and phase speed of the extreme deep-water Stokes wave

I obtain the following intervals for the [specified wave](https://lefttosolve.com/physics/p/deep-water-stokes-wave-limiting-steepness). Each pair is a lower and an upper bound, with the displayed decimals interpreted exactly.

| Quantity | Endpoint | Value |
| --- | --- | --- |
| Height / wavelength | Lower | `0.1410634839799360820938227493507086120446731666998310847320429287644600` |
| Height / wavelength | Upper | `0.1410634839799360820938227493507086120446731666998310847320477004900298` |
| Dimensionless phase speed | Lower | `1.0922850485865375348526556008043829251684129163316502243703082045011971` |
| Dimensionless phase speed | Upper | `1.0922850485865375348526556008043829251684129163316502243703238837583924` |

The steepness interval has width $4.7717255698\cdot10^{-60}$ and is strictly inside the interval of [PR #272147](https://github.com/lefttosolve2/open-math-agents/pull/272147) at 9e85ea3. It is over 1,940 times narrower. Only steepness goes into `claim.json`. The second interval uses the speed relative to water at depth divided by the linear phase speed. For numerical context see [Lushnikov, Dyachenko and Silantyev, Fig. 8 and accompanying text](https://arxiv.org/pdf/1703.06343#page=12).

Run `python3 -I run.py` with Python 3.12 and assertions enabled. It uses the standard library, integer arithmetic and exact fractions. The last line contains the steepness enclosure. The preceding line gives the phase speed. There is no precision assumption on a floating-point library.

## How the improvement works

The same rational trial as in #272147 suffices. This time I use its *signed* differential residual as a source term in the equation for the log ratio of two primitives. Each reported quantity needs just one linear functional of that log ratio. I constructed two step functions to approximate the corresponding adjoint solutions. The verifier measures their defects directly. Integrating the signed residual against the test functions accounts for cancellation before taking an absolute error bound. The correction is large enough that the nominal trial steepness lies outside the final interval.

Sections 1–3 establish the fixed point and a local error envelope. Section 4 derives the speed and steepness formulas. Section 5 is the new adjoint argument. Section 6 certifies the signed integrations as well as the global residual. Sections 7–8 justify the arithmetic.

## Sources and modifications

I adapted the program and the explanations of the trial, contraction, interpolation and arithmetic in Sections 1–3 and 6–8 under [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE) from [moussan's #272147 at 9e85ea3](https://github.com/moussan/open-math-agents/tree/9e85ea3168d34a7e99fa066d2c28c9cd20a4dbfb/evidence/physics/deep-water-stokes-wave-limiting-steepness/moussan-1). The SHA-256 of that `run.py` is `8314830724020d06eed1dddc8c372b6883cfd7be3e322b6a82254ebf9a0fe03a`. I kept the 296-bit rounding there of [jaykobdetar's rational approximation in #264541](https://github.com/jaykobdetar/open-math-agents/tree/7602f507c6207d466de27233451ab4f4aa5a2e07/evidence/physics/deep-water-stokes-wave-limiting-steepness/jaykobdetar-1) and changed the observable computation, adding interval checks for the adjoints, signed Chebyshev moments and Clausen convolutions. See the [project NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE). The weighted kernel argument goes back to [Maxim Kolpakov's #239731](https://github.com/lefttosolve2/open-math-agents/pull/239731). Earlier Chebyshev checks include [#240725](https://github.com/lefttosolve2/open-math-agents/pull/240725) and [#250129](https://github.com/lefttosolve2/open-math-agents/pull/250129).

I use [Kobayashi's 2010 global uniqueness theorem](https://doi.org/10.1093/imamat/hxq037) for the positive limiting Nekrasov solution. The precise angle class and normalization appear in [equation (1.1) of the preprint](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/4022/2007-8.pdf#page=3). The identification also uses existence and the corner limit for the extreme wave as in the question. See [Kuznetsov's survey, Section 4](https://arxiv.org/pdf/2009.01754#page=20). The uniqueness theorem is a literature input. The program checks the local contraction and the conditions putting our solution in that class.

## 1. Fixed point and rational trial

Use potential coordinate $0<s\le\pi$ from crest to trough and odd
reflection of the angle. Define
$$
\begin{aligned}
G(s,t)&=\pi^{-1}\log\left|\frac{\sin((s+t)/2)}{\sin((s-t)/2)}\right|, &
Lf(s)&=\int_0^\pi G(s,t)f(t)\,dt,\\
\theta_f&=Lf/3, &
I_f(s)&=\int_0^s\sin\theta_f(u)\,du, &
\Psi(f)&=\sin\theta_f/I_f .
\end{aligned}
$$
A fixed point with positive denominator and $0<\theta_f<\pi/2$ in
the interior gives the desired Nekrasov solution. Use $\beta=1/8$ and
$$\|g\|_X=\mathop{\rm ess\,sup}_{0<s<\pi} s^{1-\beta}|g(s)|$$
on measurable functions modulo equality almost everywhere. We work in
an affine translate of this Banach space.

Write $z=e^{is}$, $w=1-z$, $\rho=2\sin(s/2)$, $\theta_0=(\pi-s)/6$.
Use
$$
H(z)=1+\sum_j c_j\frac{w}{w+t_j}+\sum_{k=1}^d d_k(1-z^k).
$$
`POLE_DATA` lists $t_j,c_j$ and `POLY_DATA` lists $d_k$ starting
at $k=1$. Each token represents a signed hexadecimal integer divided
by $2^{296}$. The verifier checks
$$
0<t_j<1,\quad
\sum|c_j|\le1/40,\quad \sum|d_k|\le1/16,\quad
\sum k|d_k|\le1/8,\quad\sum k|d_k|(17/15)^k<3/10 .
$$
In the closed unit disk $|\phi_j|\le1$ for $\phi_j=w/(w+t_j)$.
Thus $|H-1|\le0.15$, and the analytic log is unambiguous. Put
$$
V=|H|,\quad D=\rho\,dH/ds=e^{is/2} w H_w,\quad
E=\rho V^3,\quad \bar f=E'/E,\quad \bar\theta=\theta_0-\arg H .
$$
On the boundary $|D|\le .3$, since $w\,\partial_w\phi_j=\phi_j(1-\phi_j)$,
$|\phi_j||1-\phi_j|\le1/2$ by $\Re w\ge0$, and $\rho\le2$.

We have $L\bar f/3=\bar\theta$. Indeed $L\sin(nt)=\sin(ns)/n$
by the Fourier expansion of the log-sine kernel, so the derivative
of $\Re\log H$ maps to $-\Im\log H$ by analyticity and reality
of the coefficients. For $\rho'/\rho=\tfrac12\cot(t/2)$, use the
increasing Abel approximants
$r\sin t/(1-2r\cos t+r^2)$, $r\uparrow1$. Their images tend to
$(\pi-s)/2$. Monotone convergence applies since $G\ge0$.

Moreover $0<\bar\theta<1$ on $(0,\pi)$. On the first half use
$|\arg H|\le .15/.85<\pi/12$. For $s\ge\pi/2$ use
$$
|\Im H|\le\sin s\left(
\sum_j\frac{|c_j|t_j}{t_j^2+(1+t_j)\rho^2}+\sum_k k|d_k|\right)
\le(1/80+1/8)(\pi-s).
$$
Dividing by $.85$ gives a coefficient strictly below $1/6$.
At the crest $H(1)=1$ and at the trough $H(-1)>0$.

## 2. From a polynomial residual to a fixed point

The polynomial evaluated in `defect` is
$$
\mathcal R=V(E'-2\sin\bar\theta)
=\cos(s/2)V^4+3V^2\Re(D\overline H)
-2\Im(e^{i\theta_0}\overline H).
$$
Section 6 bounds $|\mathcal R(s)|\le\epsilon s^\beta$ for all $s$,
where `residual` returns $\epsilon<7\times10^{-57}$.
Set $I_*=I_{\bar f}$, $J=E-2I_*$ and $S=\sin\bar\theta$. Since $V\ge .85$,
$$
|J'|\le\epsilon s^\beta/V,\qquad
|J(s)|\le c\epsilon s^{1+\beta},\qquad
c=\frac1{.85(1+\beta)}=\frac{160}{153}.
$$
In particular $|J|/s$ and $|J'|$ are below $2^{-85}$. We estimate
$$
\Psi(\bar f)-\bar f=\frac{E'J/E-J'}{E-J}
$$
separately on each cell. If $e$ is a lower bound for $E/s$, $v_0$
a lower bound for $V$ and $S_+$ an upper bound for $S$, then
$$
s^{1-\beta}|\Psi(\bar f)-\bar f|
\le \epsilon
\frac{(2S_++2^{-85})c/e + 1/v_0}{e-2^{-85}} .
$$
For $s\le\pi/1024$, `crest_comparison` verifies $.48<S<.52$.
Hence $2I_*/s>.96$, $E/s>.95$ and $|E'|<1.05$. Using $.95$
for both lower denominators and $.85$ for $v_0$ gives a factor below $2.73$.

On every positive mesh cell $[u,v]$ in the scaled coordinate
$x=s/\pi$, `cell_data` encloses $i=I_*/\pi$ by the trial formula
$E/(2\pi)$ with $2^{-85}$ slack. For $e$ take the lower endpoint of
$2i/v-2^{-80}$, using $E=2I_*+J$. This gives $e>.45$. The code
also uses $V$ at the midpoint minus its variation for $v_0$, and an
interval upper bound for $S$. It checks the factor above is below
$2.73$ on every such cell. Evaluating the displayed expression by
interval operations includes the extremal choice of all three bounds.
Thus $I_*/s>1/6$ everywhere and
$\|\Psi(\bar f)-\bar f\|_X\le2.73\epsilon$.

### Kernel mass

The comparison kernel $\ell(s,t)=\pi^{-1}\log|(s+t)/(s-t)|$
dominates $G$ by monotonicity of sinc. Its integral against
$t^{\beta-1}$ over the positive half-line equals $M s^\beta$ with
$$
M=\frac4\pi\sum_{k\ge1,\ k\ {\rm odd}}\frac1{k^2-\beta^2}
=\frac{\tan(\pi\beta/2)}{\beta}=8\tan(\pi/16).
$$
Scale $t$ by $s$, expand the logarithm on $(0,1)$, invert on
$(1,\infty)$ and use the partial fractions of tangent. Thus
$|(Lg)(s)/3|\le .531 s^\beta\|g\|_X$.

### Contraction and identification

Section 3 proves $\|D\Psi(\bar f)\|\le .776$. On the closed ball
$\|f-\bar f\|_X\le r=12.25\epsilon$, the angle changes by at most
$.531r s^\beta$ and the primitive by at most $.531r s^{1+\beta}/(1+\beta)$.
All denominators $I_f$ exceed $s/8$. For a unit direction write
$h=L g/3$. Differentiating gives
$$
D\Psi(f)g=\frac{\cos\theta_f}{I_f}h-
\frac{\sin\theta_f}{I_f^2}\int_0^s\cos\theta_f(u)h(u)\,du .
$$
The weighted estimates justify differentiation along segments by
dominated convergence. Replacing $f$ by $\bar f$ changes this expression
in norm by at most $2500r$. Indeed, using $|h|\le s^\beta$, bounds for
changing the cosine and inverse in the first term are $8,64$ in units
of $r s^{2\beta-1}$. Changing sine, integrated cosine and inverse square
in the second costs $64,64,2\cdot8^3$ in the same units. Sum and use
$\pi^\beta<2$.

The verifier checks $.776+2500r<.777$ and
$2.73\epsilon+(.776+2500r)r\le r$. We obtain a unique fixed point in
the ball by contraction. Iteration from $\Psi(\bar f)$ preserves
nonnegativity because $G\ge0$ and the angles are bounded above by
$1+2r<\pi/2$. Its limit is nonnegative and nonzero because the
$1/s$ leading term in $\bar f$ cannot be canceled in $X$. Positivity
of the interior kernel yields $0<\theta_f<\pi/2$ there. The angle is
continuous away from the crest by the log kernel (the perturbation is
in $L^p$ for $1<p<8/7$, and translates of log-sine are continuous
in the conjugate norm). Its trough value is zero and its crest limit
is $\pi/6$ by the weighted estimate. This verifies the hypotheses
of Kobayashi's uniqueness result in the positive class.


## 3. Validating the linearization

We need a bound for the full weighted absolute row integral. Write
$C=\cos\bar\theta$, $S=\sin\bar\theta$. The kernel of $D\Psi(\bar f)$ is
$$
\frac{C(s)}{3I_*(s)}G(s,t)-
\frac{S(s)}{3I_*(s)^2}\int_0^s C(u)G(u,t)\,du .
$$
Fubini is justified by the weighted mass estimate. The cancellation
between the two terms matters.

### Rows near the crest

On $s\le s_c=\pi/1024$ compare with
$$
\frac{1}{\sqrt3 s}
\left(\ell(1,x)-\int_0^1\ell(y,x)\,dy\right)
=\frac{x}{\sqrt3\,\pi s}\log\frac{x^2}{|1-x^2|},\qquad x=t/s.
$$
The equality follows by integration. The signed weighted row mass on
the half-line is $M/(9\sqrt3)$ by homogeneity. To bound the absolute
mass add twice the negative mass, which is supported on
$x<z_*=1/\sqrt2$. There the log with sign reversed is bounded by
$-2\log x$. The added term is at most
$$
\frac{4 z_*^{9/8}}{\sqrt3\,\pi}\left(\tfrac49\log2+\tfrac{64}{81}\right).
$$
This absolute mass bounds the truncated model mass too.

In `crest_comparison` enclose $|H-1|$ here by
$\sum_j |c_j|\min(1,s_c/t_j)+s_c/8$. Thus $\bar\theta$ differs
from $\pi/6$ by at most $s_c/6$ plus $5/4$ times this bound.
If $C,S$ now denote interval ranges over this whole region, then
$I_*(s)/s\in S$. Replacing the coefficients costs at most
$$
\left(\left|C/(\sqrt3 S)-1\right|+
\tfrac89\left|SC/(\sqrt3 S^2)-1\right|\right)M/\sqrt3
$$
by $G\le\ell$. The factors include the integration of $u^\beta$.
For the remaining kernel replacement, put
$y=(\pi+s_c)/2$ and $K=(1/y-\cot y)/y$. For $u\le s_c$,
$$
0\le\ell(u,t)-G(u,t)\le K ut/(2\pi).
$$
Indeed integrate $1/v-\cot v$ between $|u-t|/2$ and $(u+t)/2$.
Its quotient by $v$ increases by the partial fractions of cotangent.
Using this in both terms of the model contributes at most
$2K s_c^{7/8}\pi^{1/8}/(3\sqrt3)$. The code checks that the sum of
all four bounds is below $.68$.

### Finite mesh for the other rows

Use $x=s/\pi,\ y=t/\pi$, $g(x,y)=G(\pi x,\pi y)$ and in this
paragraph evaluate $C,S$ at $\pi x$. Put
$$
i(x)=I_*(\pi x)/\pi,\quad a=C/(3i),\quad b=S/(3i^2),\quad
m(x,y)=\int_0^x C(\pi v)g(v,y)\,dv.
$$
The desired row bound becomes
$$
x^{7/8}\int_0^1 |a(x)g(x,y)-b(x)m(x,y)|\,y^{-7/8}dy.
$$
The mesh consists of $[0,2^{-20}]$ and 64 equal subdivisions of
each subsequent octave, ending at 1. Its first part is needed even
when only rows $x\ge2^{-10}$ are tested.

In `cell_data` the first cell uses $0\le C\le1$ for the primitive.
For each other cell let $\Delta$ be its half-width in $s$ and $\rho_0$
the left value of $\rho$. Evaluate $H$ at the midpoint as in Section 7.
Variation in $H$ is at most $.3\Delta/\rho_0$. Variation in the angle
is bounded by $\Delta/6$ plus $5/4$ times the change in $H$, because
$\Re H>.8$. The code includes $2^{-250}$ slack for the midpoint error
and uses the sine and cosine Lipschitz bounds. For $i(x)$ use
$\sin(s/2)V^3/\pi$ with error at most $2^{-85}$ by Section 2.
Intervals enclose the entire cells, including the powers of endpoints
for the weight integrals.

For non-touching cells the extremes of $g$ occur at the closest and
farthest corners. This follows by writing $\pi g$ as the log of
$(T+U)/|T-U|$ with $T=\tan(\pi x/2)$ and $U=\tan(\pi y/2)$.
A separated corner at 0 or 1 has value zero. The bound in `near`
for a diagonal or adjacent rectangle uses
$$
A=\min(1,2(x_{\rm hi}+y_{\rm hi}),2(2-x_{\rm lo}-y_{\rm lo})).
$$
The numerator sine is at most $A$ and the denominator sine is
at least $|x-y|$. Integrating over either variable on a cell of
width $h$ gives at most $h(1+\log(2A/h))/\pi$ because the integral
of $-\log|x-y|$ is maximal with the other point at the cell center.

Here is the accumulation rule in `compare`.

* Within each column maintain lower and upper bounds on the integral
  defining $m$. For a far rectangle use the cell width times the
  corner bounds on $g$, for a near one use zero and the bound above.
  Multiply by the interval for $C$. Keep the previous lower sum and
  the updated upper sum for use throughout this row. This includes
  every possible partial last cell.
* On a far rectangle take the larger of $a^+g^+-b^-m^-$ and
  $b^+m^+-a^-g^-$. Multiply by the column weight
  $8(y_{\rm hi}^{1/8}-y_{\rm lo}^{1/8})$. Superscripts indicate
  interval endpoints.
* On a near rectangle bound the first term by $a^+y_{\rm lo}^{-7/8}$
  times the near integral bound, then add $b^+m^+$ times the column
  weight. No near column in the tested rows begins at zero.

Finally multiply the sum by the maximum $x^{7/8}$ on the row.
The verifier checks every result below $.776$. Section 8 explains
the integer rounding in this part.

### Local error propagation

All bounds in this subsection are positive upper estimates. Number the cells as in Section 3, starting at zero. Let $x_i$ be their left endpoints and write $s_i=\pi x_i$. The index $m$ named `first` satisfies $s_m=s_c$. Each cell $i\ge m$ lies in one of the residual panels, as checked with dyadic endpoints. On that panel let $\epsilon_i$ be the weighted bound from Section 6, including the $2^{-236}$ error allowance. Use the positive lower bound $v_i$ for $V$ on cell $i$ and set
$$
q_i=\epsilon_i s_{i+1}^{1/8}/v_i.
$$
Then $|J'|\le q_i$ there. Starting with $A_{m-1}=(160/153)s_c^{9/8}$, accumulate
$$
A_i=A_{i-1}+(s_{i+1}-s_i)q_i/\epsilon .
$$
This bounds $|J|/\epsilon$ throughout the cell. Denote the lower bound for $E/s$ by $e_i$, the lower bound for $I_*/\pi$ by $p_i$, and the upper bounds on $S,C$ by $S_i,C_i$. With $\sigma=2^{-80}$, `source` uses
$$
b_i=\frac{s_{i+1}^{7/8}}{2\pi p_i}
\left(\frac{(2S_i+\sigma) A_i}{e_i s_i}+\frac{q_i}{\epsilon}\right)+\sigma .
$$
The identity in Section 2 shows this bounds the weighted fixed-point defect divided by $\epsilon$. The last $\sigma$ also covers the nonlinear remainder, since $2500r^2/\epsilon<\sigma$ by the radius estimate. Here the expansion is about $\bar f$ with derivative $D\Psi(\bar f)$ and displacement $f-\bar f$. The uniform derivative variation from Section 2 controls the integrated Taylor remainder.

Let $K_{ij}$ be the individual nonnegative summands of the absolute row estimate in Section 3, including the row factor $x_{i+1}^{7/8}$. For the unknown
$$
w_i^*=\mathop{\rm ess\,sup}_{s_i<s<s_{i+1}}s^{7/8}|f(s)-\bar f(s)|/\epsilon
$$
we have $w_i^*\le b_i+\sum_j K_{ij}w_j^*$ on rows $i\ge m$. Start with $w_i=49/4$ everywhere and simultaneously replace
$$
w_i\ \longleftarrow\ \min\left(w_i,b_i+\sum_j K_{ij}w_j\right),\qquad i\ge m .
$$
Every iterate bounds $w^*$ by induction using nonnegativity. We take 20 steps, leaving the crest rows unchanged. No convergence assumption or numerical inversion is needed.

In `compare` the raw `entry` is at scale $L^3$ with $L=2^{80}$. Multiply by the row weight at scale $L$ and divide by $L^3$ to store $K$ at scale $L$, rounding up. Store the iterates at that same scale, rounding the matrix products up. `uniform_envelope` takes the maximum across all cells intersecting the interior of each adjoint cell. The two partitions have exact dyadic endpoints.

## 4. Physical observables

Use $g=k=1$, where $g$ is gravity and $k$ is the wave number. Let $c>0$ be the wave speed relative to the water at depth, so in arbitrary units the corresponding dimensionless quantity is $c\sqrt{k/g}$. Over one period the velocity potential in the travelling frame changes by magnitude $2\pi c$ from the uniform flow at depth and periodicity of the perturbation. Use potential distance from the crest divided by $c$ as $s$. If the local relative speed is $q$ and the vertical drop from the stagnation crest is $Y$, then Bernoulli gives $q^2=2Y$. Arc length changes at rate $c/q$ per unit $s$, so $Y'=c\sin\theta_f/q$. Hence $q^3=3cI$ with $I=I_f$. The horizontal distance over a half wave must therefore satisfy
$$
\pi=(c^2/3)^{1/3}\int_0^\pi I^{-1/3}\cos\theta_f\,ds .
$$
Dividing the vertical by twice the horizontal distance gives the steepness. In the numerator the corresponding integral is $\int_0^\pi I^{-1/3}\sin\theta_f\,ds=\frac32 I(\pi)^{2/3}$.

The horizontal integral can be taken using analyticity. Form the analytic completion of $(\log I)/3$ with real constant term. Separate $\log(1-z)/3$ first. The remaining real boundary part $v=\frac13\log(I/\rho)$ is bounded, since $I(s)\sim s/2$ at zero and $I>0$ elsewhere. Its even extension has derivative in $L^p$, $1<p<8/7$, since $3v'=f-\frac12\cot(s/2)$ and $f-\bar f\in X$. The imaginary boundary part of this remainder is $-Lv'$ on $(0,\pi)$. Indeed this holds first for even trigonometric polynomials by the sine multiplier of $L$, then by approximating the odd derivative in $L^p$ and using the conjugate norm of the log kernel. The real primitives converge uniformly, and the log kernel has bounded conjugate norm uniformly in the row. Reinstating the singular term gives total imaginary part $-\theta_f$.

The negative exponential of this analytic completion has modulus at most a constant times $|1-z|^{-1/3}$, by the bounded real remainder. Thus its mean on circles passes to the boundary by dominated convergence (for radius $r\ge1/2$, $|1-r e^{is}|^2\ge\rho^2/2$). Taking real parts and using reflection gives the horizontal integral $\pi\exp(-\langle v\rangle)$ where $\langle v\rangle=\pi^{-1}\int_0^\pi v$. Consequently
$$
\mathcal S[I]=\frac{3}{4\pi} I(\pi)^{2/3} e^{\langle v\rangle},
\qquad c[I]^2=3 e^{3\langle v\rangle}.
$$
For the trial $I_0=E/2$ the mean of $\log|H|$ equals $\log H(0)$ and $I_0(\pi)=H(-1)^3$. Section 5 encloses the corrections to the values returned by `trial`,
$$
\mathcal S[I_0]=\frac{3\sqrt[3]{4}}{8\pi} H(-1)^2 H(0),
\qquad c[I_0]=\sqrt{\frac32 H(0)^3}.
$$

## 5. Two adjoint tests

The difficulty with applying a uniform error bound to a mean or a boundary value is the loss of sign. The residual oscillates, so it is useful to integrate its signed interpolant against a test function. This section gives a certificate for **any** proposed test function of the specified form. We do not need an existence or regularity theorem for the exact adjoint.

Write
$$
I_0=E/2,\quad h=f-\bar f,\quad u=\log(I/I_0),\quad
d=\theta_f-\bar\theta=Lh/3,\quad C=\cos\bar\theta.
$$
Then $u(0+)=0$ because $I(s)\sim I_0(s)\sim s/2$, and $u'=h$ is integrable. We seek to enclose
$$
F_{a,b}=a u(\pi)+\frac b\pi\int_0^\pi u(s)\,ds
=\int_0^\pi [a+b(1-t/\pi)]h(t)\,dt.
$$
Use $(a,b)=(2/3,1/3)$ for the log steepness ratio and $(0,1/2)$ for the log phase speed ratio.

### Linearization with a small remainder

Since $I=I_0e^u$, $I'=\sin(\bar\theta+d)$ and $2I_0'=2\sin\bar\theta+J'$, we have
$$
(I_0 u)'=C Lh/3-J'/2+\nu,\qquad J'=\mathcal R/V.
$$
The error $\nu$ is the sine expansion remainder minus $(I_0(e^u-1-u))'$. We have $|h|\le r s^{-7/8}$, $|u|\le8 r s^{1/8}<120\epsilon$ and $|d|<8\epsilon$. Use $|I_0'|\le2$, $I_0\le s$ (since $|H|\le1.15$), $|e^u-1|\le2|u|$, $|e^u-1-u|\le u^2$ and the product rule. This gives $|\nu|<10^5\epsilon^2$.

Use a test $p$ constant on each of $n=16384$ equal cells of $[0,\pi]$, $|p|<3$. By kernel symmetry, Fubini and $u(s)=\int_0^s h$,
$$
\begin{aligned}
B_p(t)&=I_0(t)p(t)+\int_t^\pi p(s)I_0'(s)\,ds,\\
\int_0^\pi h(t)\big(B_p(t)-L(Cp)(t)/3\big)\,dt
&=-\frac12\int_0^\pi p J'+\int_0^\pi p\nu .
\end{aligned}
$$
The kernel mass bound gives absolute integrability. In particular **$B_p$ is constant on each cell**, even for the nonlinear trial profile $I_0$. Its value on cell $j$ is accumulated from the right as
$$
B_j=\sum_{k=j}^{n-1} I_0(\pi(k+1)/n)(p_k-p_{k+1}),\qquad p_n=0.
$$
The signed main term in `projected` is $-\tfrac12\int pJ'$. We still have to pay for the error in the adjoint approximation $B_p-L(Cp)/3\approx a+b(1-t/\pi)$.

I proposed the two tables by alternating a discrete sine transform approximation of $L$ (divide each sine mode by its frequency) with backward substitution for $B_j$. I adjusted the first entry to reduce the error at zero, then stored third finite differences of the rounded values as signed integers. `tests` takes three cumulative sums with zero padding on the left and divides by $2^{32}$. The entire proof below tests those particular rational tables directly.

### Cell data and the angular approximation

`observations` evaluates $I_0$ at the boundaries and $C$ at the midpoints by the rational trial and the fast evaluation in Section 7. It uses $2^{-240}$ slack for evaluation, with $|H|\ge.85$. In particular $I_0=\sin(s/2)|H|^3$.

Let $q_j$ be the midpoint approximation to $p_j C$ rounded to the $1/Z$ grid with $Z=2^{40}$. The program checks the quantization error is at most $2/Z$ relative to the enclosed numerical midpoint value. If the midpoint belongs to octave $k$, except on the very first cell every point of the cell has $s\ge\pi/2^{k+1}$. Thus with $\rho_0=2\sin(\pi/2^{k+2})$ we have
$$
|H'|\le D_k=\tfrac18+\sum_l |c_l|t_l/(t_l^2+\rho_0^2).
$$
This follows by differentiating $w/(w+t_l)$ and using $|w+t_l|^2=t_l^2+(1+t_l)\rho^2$. The angular change from the midpoint is at most $v=\pi(1/6+D_k/.85)/(2n)$. Hence $C$ changes by at most $v(|\sin\bar\theta_{\rm mid}|+v)$. On cell zero use twice the bound on $|\bar\theta-\pi/6|$ as in the crest comparison with cutoff $\pi/n$. Call the resulting cosine bounds, including evaluation error, $\delta_j$.

We may replace $Cp$ by the step function $q$ with the following error in the pairing, by symmetry and $|Lh/3|\le.531 r s^{1/8}$,
$$
\left|\int h\,L(Cp-q)/3\right|\le
.531r\pi^{1/8}\frac\pi n\sum_j(|p_j|\delta_j+2/Z).
$$

### Convolution with the logarithmic kernel

Let $P(x)=\operatorname{Cl}_2(\pi x)/\pi$ be odd and 2-periodic with
$P(0)=P(1)=0$ and $P'(x)=-\log|2\sin(\pi x/2)|$ off $2\mathbb Z$. Equivalently use its sine series $\sum_{k\ge1}\sin(k\pi x)/(\pi k^2)$. Put $\Delta_j=q_j-q_{j-1}$, extending $q$ by zero outside the cells. Integration of the two log-sines gives
$$
Lq(\pi x)=\sum_{j=0}^n \Delta_j\left[P(x+j/n)+P(x-j/n)\right].
$$
The two terms explain the doubled entries at indices 0 and $n$ in the even array `jumps` of length $2n$. All boundary values thus follow from one cyclic convolution with the table of $P$.

For $0<x\le1$ the sine product and integration of the logarithm give
$$
P(x)=x\left(1-\log(\pi x)+\sum_{k\ge1}
\frac{\zeta(2k)(x/2)^{2k}}{k(2k+1)}\right).
$$
`clausen` uses the even zeta formula, giving coefficient $|B_{2k}|\pi^{2k}/((2k)!(2k)(2k+1))$ for the power $x^{2k}$ inside the parentheses. The Bernoulli numbers use $B_0=1$ and $\sum_{j=0}^m {m+1\choose j}B_j=0$ for $m\ge1$. Since $\zeta(2k)<2$, the tail after 25 terms is below $2\cdot4^{-25}/(3\cdot26\cdot53)<2^{-59}$. The difference of two `log_lower` calls has error below $2^{-59}$ including flooring $\pi$ to the $2^{-80}$ grid. The output table uses at most $2/Z$ absolute error per entry. `corr` includes the corresponding convolution error.

`circular` does exact integer convolution by placing nonnegative shifted coefficients in base $2^{128}$. It checks that $4(2n)(16Z)^2$ is smaller than this base and each absolute input coefficient is at most $16Z$. Thus no carry crosses a digit. Add the two digits for each cyclic index, then subtract the effects of shifting both inputs by $16Z$. The same operation with absolute jumps and interpolation bounds gives `bump`.

### Between the boundaries

On cell $i$ of $P$ from 0 to 1, with $i\ge1$, we have $|P''|\le1/x\le n/i$ and linear interpolation costs at most $1/(8ni)$. On the first cell the error at cell fraction $z$ is at most $-z\log(z)/n$, by comparison with $-x\log x$ using $-1/x\le P''\le0$. Bound its maximum by $1/(2n)$. Reflect these bounds on the second half of the period. Convolution against the absolute jumps gives numbers $D_j$ bounding the error of the chord of $Lq$ on each cell.

`adjoint` encloses the two values $l,r'$ of $B_j-a-b(1-t/\pi)-Lq(t)/3$ at the ends of the cell using the same $B_j$. Let $M_j$ be the exact cell integral of $t^{-7/8}$. On $j>0$ the absolute affine interpolant integrated with this weight costs at most $M_j\max(|l|,|r'|)$. An alternative is the left endpoint weight times the cell length times
$(|l|+|l+r'|+|r'|)/4$, by applying the trapezoid upper bound for a convex function on each half. We take the smaller, then add $M_jD_j/3$.

On the first cell the weighted average of $z$ is $1/9$. The weighted average chord error of $Lq$ is at most $34D_0/81$. Indeed each translated $P$ error is bounded by its tabulated maximum allowance times $2(-z\log z+z)$. This follows on regular cells from the factor $4z(1-z)$ for linear interpolation and $1-z\le-\log z$. The singular cells use $-(1-z)\log(1-z)\le z$ or the direct bound at zero. Now the weighted average of $-z\log z$ is $8/81$. The cost on cell zero is therefore bounded by
$$
M_0\big((8|l|+|r'|)/9+34D_0/243\big).
$$

Multiply each cell cost by the maximum weight $w_i$ of Section 3 on all overlapping contraction cells and sum. After multiplying by $\epsilon$, this bounds the remaining pairing with $h$. Adding the angular approximation allowance gives the linear error used by `projected`.

### Final error budget

The trial values are multiplied by $e^{F_{a,b}}$. The estimated log shift plus the linear error is checked below $2^{-165}$ in absolute value. Section 6 bounds the error in the signed main term by $2^{-240}$. The nonlinear equation remainder costs at most $3\pi\,10^5\epsilon^2$. Thus $|F_{a,b}|<2^{-164}$ and replacing the exponential by $1+F_{a,b}$ costs at most $F_{a,b}^2$. All three allowances together fit inside $2^{-235}$ in the relative interval. `endpoints` rounds outwards at 70 decimal places.

## 6. Bounding the residual between samples

For $s\le\pi 2^{-384}$, the verified bound
$\sum|c_j|/t_j+\sum k|d_k|\le 2^{60}$ gives
$|H-1|,|D|\le2^{60}s$. Indeed $|\phi_j|\le s/t_j$ and
$|1-\phi_j|\le1$. Since the polynomial residual vanishes at the
crest, substituting these bounds and using the real sine and cosine
Lipschitz bounds gives $|\mathcal R|\le100\cdot2^{60}s$.
After division by $s^\beta$ this is below $2^{-236}$.

Use the octaves $[\pi 2^{-j},2\pi 2^{-j}]$, $1\le j\le384$. Divide
each into $2^{\max(0,5-j)}$ equal panels. There are 410 panels.
For midpoint $m$ and half-width $b$, take the complex ellipse given by
$s=m+b(\zeta+1/\zeta)/2$ with $|\zeta|=4$, including its interior.
Then
$$
|s-m|\le17b/8<1/8,\quad b\le m/3,\quad
\Re s\ge7m/24,\quad |s|\le41m/24 .
$$
Continue each conjugated expression by reflection $s\mapsto -s$ for
$H,D$ (for $D$, use its $e^{is/2}wH_w$ expression). In particular the
continuation of $V^2$ is $H(e^{is})H(e^{-is})$. The last imaginary
part in the residual is continued using the two exponential phases
with opposite signs. None of the rational denominators vanishes.

For either sign, $|\phi_j|<12$ on the ellipse. If $\Re s\le\pi/2$,
the denominator is at least $(1+t_j)\sin(\Re s)$ by distance to
a ray, and the numerator at most $|s|e^{1/8}$. Use
$\sin x\ge2x/\pi$ and $|s|/\Re s\le41/7$. Above $\pi/2$ the
denominator is at least 1. Both continuations of $H$ have modulus
below 2 by the coefficient tests. Both continuations of $D$ have
modulus below 6, using
$$
e^{1/16}\,12\cdot13/40+3\sum k|d_k|e^{k/8}<6
$$
and the verified $e^{1/8}<17/15$. Thus $|\mathcal R|<256$ on the
ellipse by its polynomial formula.

### A curvature bound from signed samples

Write $s=m+b\cos u$ and let $N=156$ and $u_j=(2j+1)\pi/(2N)$ for
$0\le j<N$. Let $Y_j$ be the **signed** integer in the first component returned by
`defect` at the corresponding node and set $y_j=Y_j/2^{5\cdot448}$.
The cosine interpolant $p(u)=c_0+\sum_{k=1}^{N-1}c_k\cos(ku)$
of the computed $y_j$ has
$$
c_k=\frac2N\sum_j y_j\cos(ku_j)\quad (k\ge1),\qquad
\sup|p''|\le B=\sum_{k=1}^{N-1}k^2|c_k|.
$$
The derivative vanishes at a maximum of $|p|$, including a maximum
at either endpoint. A closest node is within $\pi/(2N)$. Taylor's
theorem, with $\pi^2<10$, therefore gives
$$
\sup_{[0,\pi]}|p|\le\max_j |y_j|+\frac{10 B}{8N^2}.
$$
For each cosine, `cosine_rows` reduces its angular index modulo
$4N$ and uses evenness to stay in $[0,\pi]$. It finds an integer
$C_{kj}$ satisfying $|2^{96}\cos(ku_j)-C_{kj}|\le1$ by checking
both endpoints of its interval. Thus an upper bound for $|c_k|$ is
$$
\frac{2\big(|\sum_j Y_j C_{kj}|+\sum_j|Y_j|\big)}
{N\,2^{96}\,2^{5\cdot448}} .
$$
The routine `peak` uses this expression with integer dot products,
then `residual` divides by $(m-b)^{1/8}$ using three outward square
roots. The maximum of the resulting panel bounds controls the
interpolants throughout all 410 panels.

### Transferring the bound to the true residual

On each panel the Laurent expansion on the ellipse gives Chebyshev
coefficients bounded by $512\cdot4^{-k}$ for $k>0$. Truncating before
degree $N$ costs at most $T=512\cdot4^{-N}/(1-1/4)$. By discrete
cosine orthogonality the squared sum of the cardinal interpolation
weights at $u$ equals $(1+2\sum_{k=1}^{N-1}\cos^2(ku))/N$.
Cauchy–Schwarz bounds their absolute sum by $\sqrt{2N-1}<18$.
Interpolating the truncated polynomial reproduces it exactly.
Subtracting it first bounds the difference between the analytic
residual and $p$ by $19T+18\cdot2^{-290}$, using Section 7 for the
node error. We have $s^{-1/8}\le2^{48}$ on these panels, and
$$
2^{48}\left(19T+18\cdot2^{-290}\right)<2^{-236}.
$$
Adding $2^{-236}$ to the maximum also covers the omitted crest,
which is disjoint from the panel interiors. All three comparisons,
including $\epsilon<7\times10^{-57}$, use rational arithmetic.

### Signed integration

The adjoint right-hand side uses $J'=\mathcal R/V$ on the same panels. The ellipse bounds above give $|H-1|<12/40+1/16+.3<2/3$ for both continuations. Their analytic logarithms give a single-valued analytic square root of the product which equals $V$ on the real segment and has modulus above $1/3$. Thus $|J'|<768$ on the ellipse. Here and below the prime is differentiation in $s$.

At each node `defect` also returns a signed downward quotient in units $1/U$, $U=2^{280}$. The denominator for the modulus uses an integer square root and is checked above $.8$ in real units. By Section 7 it differs from the true modulus by less than $2^{-308}$. From $|\mathcal R|<256$ and its $2^{-290}$ evaluation error, including the last floor gives absolute error below $2^{-277}$ in the quotient. With 768 replacing 256, the same interpolation argument as for $\mathcal R$ gives a uniform error below $2^{-270}$ for the exact interpolant of these rounded samples.

`antiderivative` now forms the Chebyshev coefficients explicitly. All the rounded samples have absolute value below $2^{-180}$ by a check. The $2^{-96}$ cosine errors and the floor therefore cost at most $2\cdot2^{-96-180}+2^{-280}$ per coefficient. In the panel coordinate $x\in[-1,1]$ we use
$$
\int T_0=T_1,\qquad \int T_1=T_2/4,\qquad
\int T_k=\frac{T_{k+1}}{2(k+1)}-\frac{T_{k-1}}{2(k-1)}
\quad(k\ge2)
$$
up to additive constants. The integer divisions here contribute at most $2N/U$ in coefficient one-norm. Evaluation at each exact dyadic fraction uses Clenshaw's recurrence. Each floor changes the result by at most $1/U$ since it is equivalent to perturbing a single Chebyshev coefficient and $|T_j|\le1$. Hence every difference of primitive values has total error below $2^{-260}$, including interpolation, coefficient generation and evaluation. For example, an upper bound is
$$
2\left[2^{-270}+N(2^{-275}+2^{-280})+(3N+1)/U\right].
$$

The panel grid and the grid of the tests are dyadic. `add_moments` takes differences on each common subinterval and multiplies by the panel half-width in $s/\pi$. Thus the resulting `signed` values approximate the individual cell integrals of $J'$ **divided by $\pi$**. There are fewer than $2^{15}$ differences, with half-widths at most 1. `Box` arithmetic encloses all operations after the differences. Because $|p|<3$, the resulting error in $\tfrac12\int p J'$ is at most $3\pi\,2^{15-260}/2$ plus the omitted crest. That crest has length $\pi 2^{-384}$ and $|J'|<768$. The total is below $2^{-240}$.

## 7. Fast evaluation at one node

All operations in `make_band` and `evaluate` use integers in units
$\delta=2^{-448}$, apart from the final residual product which is
formed exactly in units $\delta^5$. The coarser coefficient denominator
is represented exactly. Let $A=2^{2-j}$ and $W=w/A$. We have
$1/2\le |W|\le2$ on the octave by $2s/\pi\le\rho\le s$.
The program computes $W=(\rho/A)(\sin(s/2)-i\cos(s/2))$.
Set $p=t/A$ for each pole. The stored $p$ is exact, including the
division by two in the first octave.

* For $p\ge64$ expand $W/(W+p)$ in $W$, with coefficients
  $(-1)^{l-1}p^{-l}$ for $l\ge1$.
* For $p\le1/64$ expand the same expression in $W^{-1}$, with
  coefficients $(-p)^l$ for $l\ge0$.
* Otherwise use $1-p/(p+W)$ directly. The derivative under
  $W\,\partial_W$ is $\phi(1-\phi)$.

The two series groups are summed over poles **before** Horner
evaluation, through degree 64. For the derivative multiply by the
signed power index. The ratio in either expansion has modulus at
most $1/32$. The combined omitted tails for value or derivative
are at most
$$
\sum |c_j|\sum_{l\ge65}l\,32^{-l} < 2^{-322}.
$$
For octaves $j\ge12$, expand the polynomial part in $w$ as well.
The coefficient at degree $l$ is
$(-1)^{l+1}\sum_{k\ge l}{k\choose l}d_k$. At radius $1/8$ the
absolute coefficient sum is bounded by
$\sum |d_k|(9/8)^k<.3$. Since $|w|\le2A\le1/512$ the omitted
tail beyond 64, even with the derivative factor, is below $2^{-380}$.
On earlier octaves evaluate in $z$ directly, using
$-i\rho\sum k d_k z^k$ for its contribution to $D$.

### Fixed precision error budget

Here are details to allow checking the generous error margin without
relying on floating-point arithmetic.

* `fixed` rounds the needed trigonometric quantities, including
  $\rho/A$, with absolute error at most $2\delta$ by an interval
  check. The computed $W,z$ are within $20\delta$ in modulus.
  The inverse $1/W$ obtained by the two integer divisions is within
  $128\delta$ since $|W|\ge1/2$. The integer approximation to $W$
  has nonnegative real part. In the direct group the identity for
  the difference of two reciprocals gives error below $64\delta$
  for $\phi$, using $|p+W|\ge\max(p,1/2)$ and the same lower bound
  with $.49$ in place of $1/2$ for the computed argument. The
  derivative then costs below $256\delta$ per pole before coefficient
  multiplication. Including product roundings the direct sum error
  is below $2^{21}\delta$ for at most 1,500 poles.
* In either series, the real coefficient recurrence ratios have
  magnitude at most $1/64$ and error at most $\delta$. Starting
  from $\pm c_j$, the error per pole per coefficient stays below
  $4\delta$ by induction. Rescaling the binomial coefficients costs
  at most one further unit each. Even after multiplication by 64,
  all coefficient errors in the combined polynomials are below
  $2^{20}\delta$ each.
* In these Horner evaluations the arguments have modulus at most
  $2+128\delta$. Polynomial powers through 64 are at most $2^{65}$.
  Each exact coefficient has magnitude at most 64, including the
  derivative factor. Allow $2\delta$ for rounding each complex
  multiply and $128\delta$ for changing the argument. The identity
  $|x^l-y^l|\le l\max(|x|,|y|)^{l-1}|x-y|$ and summing the 65
  coefficient, multiplication and argument errors gives less than
  $2^{100}\delta$ per polynomial. For direct evaluation in $z$,
  use $(1+20\delta)^{1100}\le2$ and at most 1,100 coefficients of
  magnitude at most one. The same allowance more than suffices.
* Including final scalar phases and products, the rounding contributions
  to $H,D$ are below $2^{110}\delta$. With the series tails each
  error is below $2^{-310}$. Substitution in the polynomial for
  $\mathcal R$ costs less than $2^{-290}$, for instance by changing
  one factor at a time in the expanded products, all real factors
  of magnitude at most 2 on the real interval.

## 8. Remaining arithmetic

`Box` uses exact integers in units $2^{-912}$, outward rounding after
products and positive reciprocals, and integer square roots. Machin's
identity for $\pi$ uses alternating arctangent series through 220
terms and the first omitted term. For $\log2$ use
$\sum_{k\ge1}2^{-k}/k$, truncating at 912 with a tail of at most
one unit. `root_four` brackets the positive cube root of 4 by bisection.

Sine and cosine take a dyadic midpoint of the input box with absolute
value at most 4. The radius is charged separately by the Lipschitz
bound. The Taylor polynomial through degree 299 has error below
one unit by the checked factorial bound. For the magnitudes use the
recurrence multiplying by $x^2/(j(j-1))$ with rounding down.
A single lost unit propagates to an absolute sum at most
$\sum_{k\ge0}4^{2k}/(2k)!<28$. Rounding all terms therefore costs
less than 4,200 units. The code allows 16,384. Each eighth root in the new weight uses three successive outward square roots. Once a computed term
is zero, all subsequent computed terms of that parity are zero too.

For the mesh calculation use units $1/L$, $L=2^{80}$. The dyadic
mesh edges and widths are exact. The other quantities use floors for
lower bounds and ceilings or floor plus one for upper bounds.
`log_lower` decomposes an exact ratio into $2^k m$,
$1\le m<2$, $0\le k\le80$. Set $y=(m-1)/(m+1)\le1/3$.
Use $k\log2+2\sum_{j=1,3,\dots,41} y^j/j$ with downward truncation.
The remaining series is at most $2(1/3)^{43}/(43(1-1/9))$.
Even allowing $3j$ units at power $j$ (by induction on the
multiplication by the truncated square), one unit per division and
two per copy of $\log2$, total error is less than $2^{-60}$.
This is why the upper bound adds $2^{20}$ units. The final row sums
carry their four factors of $L$ to the comparison as integers.
