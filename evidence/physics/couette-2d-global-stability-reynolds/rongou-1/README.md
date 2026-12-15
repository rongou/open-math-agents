# 2D plane Couette flow is globally stable through Reynolds number 522

For the exact period $L=1659/1000$, in full-gap and full-velocity units, the enclosure is

$$0\leq \kappa(L)\leq 1/522.$$

The proof covers every $0<Re\leq522$ and every initial datum in the specified $H$. Whether the critical Reynolds number is infinite remains open.

Run `python -I run.py` with the project's NumPy. All inputs are in the program. It prints a JSON interval after checking the certificate. Diagnostic counts go to standard error. The checker only needs real and complex ball arithmetic, rational arithmetic and integer polynomial tests. No optimizer or time discretization enters the verification.

## What changes in this certificate

This work adapts the Apache-2.0 code and witnesses of [CharlyCst, PR 287355](https://github.com/lefttosolve2/open-math-agents/pull/287355) at `cdb52b0ae831f335973c4e399a9e12fe6e688bbe`. This includes the mode profiles, polynomial identities, moment interpolation machinery, Fourier and Legendre matrices and residual checks. The background to those methods includes [jaykobdetar](https://github.com/lefttosolve2/open-math-agents/pull/265549) and [moussan](https://github.com/lefttosolve2/open-math-agents/pull/271386). For comparison, [PR 294665](https://github.com/lefttosolve2/open-math-agents/pull/294665) proposes $512+1/8192$. These are earlier proposals. Their correctness is not a premise here.

Three changes allow a shorter proof at a higher Reynolds number.

* Each point of a moment grid gets its own relaxation rate as well as its own multiplier for the preceding absorbing set. The rate can fall when the nonlinear stress is large.
* Five absorbing sets suffice. A sixth functional proves **entry** into the inner set directly by decreasing outside it. This removes the need to contain an entire final shifted ellipsoid in the set.
* In the inner estimate each stress gets a different share of the available dissipation in each horizontal harmonic. Convexity then gives a common bound on the vector of stresses.

I refitted the first background, adjusted radii and moment caps, regenerated the moment grids and fitted new inner estimates on 16 occupation intervals. Exploratory calculations used SciPy for constrained minimization and generalized eigenvalues, and Clarabel for second-order cone problems with cuts from trial eigenvectors. Only the final witnesses are needed. For context see [Fuentes, Goluskin and Chernyshenko](https://arxiv.org/abs/1911.09079), [Darrow, Carlson and Goluskin](https://arxiv.org/abs/2606.18232) and [Zhang](https://doi.org/10.5281/zenodo.24031059).

## Evolution and the energy tests

Write $r=Re$, $R=522$ and $\tau=t/r$. Inner products integrate over the channel and divide by $L$. Use the real inner product for real fields. Put

$$
 D(v,u)=\langle\nabla v,\nabla u\rangle,\quad
 J(v,u)=\langle v,y\partial_x u+(u_2,0)\rangle,\quad
 C_v(u)=\langle u,(u\cdot\nabla)v\rangle .
$$

For an admissible fixed test field $v$ the weak equation gives

$$\frac{d}{d\tau}\langle v,u\rangle=-D(v,u)-rJ(v,u)+r C_v(u).$$

Periodic and no-slip boundary conditions remove the boundary terms. The pressure drops out by incompressibility. For the energy, $C_u=0$ and $J(u,u)=\langle u_1,u_2\rangle$. These formulas apply almost everywhere to the solutions in the question. Indeed on any finite time interval $u\in L^\infty_\tau H\cap L^2_\tau V$ with $V$ the solenoidal no-slip $H^1$ space. The two-dimensional interpolation inequality $\|u\|_4^2\leq c\|u\|_2\|\nabla u\|_2$ gives the nonlinear term in $L^2_\tau V'$. Thus the equation gives the time derivative there as well. The Hilbert space chain rule in $V\subset H\subset V'$ gives continuity in $H$ and the absolutely continuous energy identity. All other terms differentiated below are products of fixed test moments.

Each negative time derivative in this proof is affine in $r$ at a fixed field. We certify its two endpoint estimates at $0,R$ and take a convex combination. Zero is a formal diffusion endpoint in rescaled time. We interpolate the inequalities on the full fields, before any truncation estimates.

### Storage functionals and the order of entry

The outer trial fields are an odd mean velocity $W=(W(y),0)$ and up to two horizontal harmonics. A positive harmonic $k$ has a test pair $v_{k,0},v_{k,1}$ in quadrature, with complex moment $a_k=\langle v_{k,0},u\rangle+i\langle v_{k,1},u\rangle$. Missing tests are zero. Define

$$
 Q_j=\tfrac12(\|u+W_j\|^2-|a_1|^2-|a_2|^2),\quad
 S_j=Q_j-b_j^2/2.
$$

The equal-norm quadratures are orthogonal, and each squared norm is checked below one. Hence $Q_j\geq0$. The mean shift and the pairs depend on $j$. Set $E_j=\{S_j\leq0\}$ for $1\leq j\leq5$ and take $E_0=H$. With the inner quadratic form $I$ defined below and $h=21/400$, set

$$
 T_j=Q_j-(b_j-2^{-23})^2/2 \quad(j\leq5),\qquad
 T_6=(I-h^2)/2 .
$$

At each endpoint the certified inequality on $E_{j-1}$ is

$$-\dot Q_j \ \geq\ s_j T_j+\epsilon_j,\qquad s_j>0,\quad\epsilon_j>0.$$

The rate can depend on moments, with a positive lower bound from finitely many vertices. The positive constant follows from strict positive definiteness with homogeneous coordinate one or from strict Bernstein coefficients on a finite cover. Both persist under interpolation in $r$. For $j\leq5$ this gives strict uniform decrease whenever $Q_j\geq b_j^2/2$. Once the preceding set holds forever, integration and nonnegativity force entry into $E_j$ in finite time and preclude escape. This induction uses no geometric nesting assumption. At step six the same argument forces $I<h^2$ at some finite time. The local inequality then keeps the solution there and gives decay.

| Stage | Absorbing radius (rounded) | Check at 522 |
| --- | ---: | ---: |
| 1 | 0.18610049 | single quadratic form |
| 2 | 0.149 | two endpoints |
| 3 | 0.111 | 1,591 nodes |
| 4 | 0.0845 | 1,130 nodes |
| 5 | 0.065 | 1,138 nodes |
| 6 | direct entry | 811 nodes |

## Fourier and Legendre conventions

The streamwise wave number is $\alpha=2\pi/L=2000\pi/1659$. Expand in $e^{ik\alpha x}$, using conjugate coefficients for negative $k$. With $\phi_n(y)=\sqrt{2n+1}P_n(2y)$, write $A$ for integration from $-1/2$ in $y$. The mean velocity has first component $\sum_{n\geq1}c_{0n}A\phi_n$ and second component zero. For $k>0$ take

$$
 \psi_k=\sum_{n\geq2}(c_{kn}+i d_{kn})\frac{i^{n-2}}{\sqrt{2}} A^2\phi_n,\qquad
 U_k=(\psi_k',-ik\alpha\psi_k).
$$

The conditions at both walls follow by orthogonality to constants and, for double integration, linear polynomials. Conversely expand the mean derivative or the second derivative of a clamped streamfunction. Incompressibility and the wall conditions give exactly these representations in $V$. The coefficient squares sum to the mean derivative energy and the paired $\psi_k''$ energies. All series identities follow by density from finite sums.

The positive-harmonic pair uses coefficients $(v,0)$ and $(0,v)$ for a real vector $v$. Translation by phase $\theta$ multiplies a complex moment by $e^{ik\theta}$. The phase $i^{n-2}$ also makes $u(x,y)\mapsto-u(-x,-y)$ conjugate the complex coefficients, since $A\phi_n$ has parity $(-1)^{n+1}$. The odd backgrounds and all outer derivatives respect this symmetry. We may thus make $a_1$ real nonnegative by translation and $\operatorname{Im}a_2\geq0$ by the central symmetry, including when one moment vanishes.

In `Forms`, `I` and `II` implement the antiderivatives with the Legendre identity $A P_n(2y)=(P_{n+1}(2y)-P_{n-1}(2y))/(2(2n+1))$ for $n\geq1$. The mass matrix on the unnormalized polynomials is diagonal with entries $1/(2n+1)$. `gaunt` computes integrals of triple products by the exact three-term recurrence. `fields` stores the two component maps $X,Y$. The matrices `g`, `diff` and `l` represent the mass, $D$ and $J$ on the retained fields. For instance the positive harmonic contributes

$$
 2\operatorname{Re}\int\left(ik\alpha y(\overline X_v X_u+\overline Y_v Y_u)+\overline X_v Y_u\right)dy
$$

to $J(v,u)$. The gradient form is the coefficient identity plus $(k\alpha)^2$ times the paired energy of $2|X|^2+|Y|^2$.

For a positive test harmonic $p$ the symmetric gradient of its positive Fourier coefficient has rows $(f,g),(g,-f)$ with $f=ip\alpha\psi_p'$ and $g=(\psi_p''+(p\alpha)^2\psi_p)/2$. If $z=\sum_j\int U_{j+p}^*\,\mathrm{sym}(\nabla v)_p U_j\,dy$, the two stresses are $2\operatorname{Re}z,-2\operatorname{Im}z$. This explains the signs in `stress`. The complex matrix has operator norm $\max(|f+ig|,|f-ig|)$ by diagonalizing its Hermitian square. The mean stress is $\int v_0' u_1u_2$ with the horizontal average understood. Its norm bound is $\sup|v_0'|/2$. `bernstein_poly` bounds polynomial suprema using degree 16 Bernstein coefficients on 32 equal subintervals and the convex hull property.

## Outer inequalities

Use $z$ for the vector of all real coefficients with homogeneous coordinate one. For a given stage, let $v$ range over its real test quadratures and $a_v=\langle v,u\rangle$. Direct differentiation gives

$$
 -\dot Q=D(u,u)+D(W,u)+r[J(u,u)-C_W(u)]
 -\sum_v a_v[D(v,u)+rJ(v,u)-r C_v(u)].
$$

Here $J(W,u)=0$ by horizontal averaging. `Stage` forms this expression minus $sT_j$. The cubic terms use the actual moments as parameters. The mean linear term for $j\leq5$ is $D(W,u)-s\langle W,u\rangle$, implemented as `w - s * gw`. For step six `direct_entry` adds $s(Q_6-(b_6-2^{-23})^2/2-T_6)$, cancelling the provisional shifted target entirely.

The rate at zero is the base value in the row. There is no cubic term there. At $R$ the first stage has just the mean shift. For later stages we add $\rho S_{j-1}$, $\rho\geq0$, to the form to be proved nonnegative. This only makes the test harder on the preceding set.

### Parameter domain

For a nonzero current test $v$ in harmonic $p$, let $v_-$ be its predecessor in the same phase. The squared dual norm of the moment in the preceding metric is

$$
 e_p=\|v\|^2+\frac{\langle v,v_-\rangle^2}{1-\|v_-\|^2}.
$$

This follows by inverting the rank-one modification of the identity in that phase. Opposite phases of these real profiles are orthogonal even across stages. The preceding mean shift is orthogonal to both harmonics. The code checks $m_p^2>b_{j-1}^2 e_p$ and uses orthogonality in the preceding metric to obtain

$$
 t=(x,y,w)=(a_1/m_1,\operatorname{Re}a_2/m_2,\operatorname{Im}a_2/m_2),
 \qquad x,w\geq0,\quad x^2+y^2+w^2\leq1.
$$

Here $y$ is a parameter. The physical wall-normal coordinate is suppressed. At step two only $x$ is used.

Write $\ell=(x,y,w,1)$ as linear functionals on $z$. Their code indices are $1,3,4,5$. The term `PHASE` times the squared imaginary first moment vanishes. For each pair $i,j$ in `Fij` we also add $(f^T z)(t_i\ell_j(z)-t_j\ell_i(z))$ with the constant parameter equal to one. This vanishes at the true moments. All of these are finite-support terms. With $t$ held fixed, the result is quadratic in $z$ and affine jointly in $t,\rho,s$. In particular the two tests at $x=0,1$ suffice for step two. At stages three through six, `shift_str` is added to the base rate and the checker verifies its positivity.

### Grid certificate

At a vertex $v$, write $M_v$ for the full quadratic form including the multiplier and vanishing terms. We bound it below by a finite matrix using the tail estimates below. After the diagonal congruence `scale`, let this matrix be $A$ and let $T$ be the similarly scaled four rows of $\ell$. Scaling the homogeneous coordinate by five is just a change of variables. The desired bound on the original full space is

$$M_v(z)\geq\ell(z)^T Y_v\ell(z).$$

For $\mu=200$ certify $K=A+\mu T^T T\succeq LL^T+\gamma\,\mathrm{Id}$ with $\gamma>0$. A numerical triangular solve proposes $Z$. Enclose $E=T^T-LZ$, $S=Z^TZ$ and choose a dyadic symmetric $Y_v$ with denominator $2^{28}$. With $W=Y_v+\mu\,\mathrm{Id}$ and $\epsilon=2^{-32}$ the verifier checks

$$
 W\succ0,\qquad W-(1+\epsilon)WSW\succ0,\qquad
 (1+\epsilon^{-1})\|E\|_F^2\|W\|_F<\gamma .
$$

The middle inequality gives $(1+\epsilon)\|ZW^{1/2}\|_2^2<1$. Splitting $Tz=Z^TL^Tz+E^Tz$ with weighted Cauchy proves $T^T WT\preceq K$, as needed.

On a box interpolate the full $M_v$ trilinearly, using the same weights for $\rho$ and $s$. At the actual moments this gives the scalar lower bound $\ell^T(\sum_v \lambda_v(t)Y_v)\ell$. The nonlinear estimates used to eliminate the tails have already been applied separately at the vertices. The scalar polynomial has degree at most three in each variable. `check_moment_cover` starts at $[0,1]\times[-1,1]\times[0,1]$, skips only boxes with squared distance from zero greater than one, and accepts a box if all 64 tensor Bernstein coefficients are positive. Otherwise it bisects all three axes or fails at the depth limit. The samples are at coordinate fractions $0,1/3,2/3,1$. The matrix `TO_BERNSTEIN` divided by six inverts the cubic Bernstein evaluation matrix there. All common positive denominators are suppressed and the test uses Python integers. Thus a finite accepted cover supplies uniform strict positivity.

## Local estimate and harmonic allocation

There are seven test profiles, one mean and two in each of harmonics $1,2,3$. In this section $a_i$ denotes their complex moments (real for the mean), and $C_i$ denotes the corresponding complex stresses. For the supplied $-1<\eta_i<0$, $w_i>0$, put

$$I=\|u\|^2+\sum_i\eta_i |a_i|^2,\qquad P=\sum_i w_i|a_i|^2.$$

The test $I-P\succ0$ on each affected finite harmonic block suffices on the entire space. Take the mass-orthogonal projection onto the span of the retained velocity fields. The moments all depend on that projection, and its orthogonal complement contributes its full squared norm to $I-P$. Thus $I$ is equivalent to $\|u\|^2$ and $0\leq P/I<1$ off zero.

Let $\delta=1/500$. With $v$ running over the quadratures of profile $i$, set

$$
 B_r=D(u,u)+rJ(u,u)+
 \sum_i\eta_i\sum_{v\text{ of }i}\langle v,u\rangle[D(v,u)+rJ(v,u)]-\delta\|u\|^2 .
$$

Then $-\dot I/2-\delta\|u\|^2=B_r-r\sum_i\eta_i\operatorname{Re}(\overline{a_i} C_i)$. Both $B_0,B_R$ pass the full positivity test. Write $B_R=\sum_{j=0}^4 B^{(j)}$, grouping all harmonics $k\geq4$ in the last term and each other harmonic separately. Each term is nonnegative by restricting $B_R$ to the corresponding subspace.

### Stress identities

`basin_identities_spec` adds corrections to $C_i$ preserving the weighted sum exactly. Here is a complex description of its real entries. A free coefficient $z_k$ means $c_{kn}+i d_{kn}$ at the specified degree, or a real mean coefficient at zero. It transforms with frequency $k$. Each line below can be multiplied by an arbitrary common real number, given by `theta`. The implemented matrix uses the real part of each correction.

* A single positive-frequency mode can receive $-i a_j z_0$ in $C_j$. Its real contraction is zero.
* For a pair $a,b$ of moments at frequencies $p\leq q$, write the corrections to **weighted** stresses $(\eta_a C_a,\eta_b C_b)$. At equal frequencies the alternatives are $(b z_0,-a z_0)$ and $(-i b z_0,-i a z_0)$, the latter only for positive frequencies.
* With $p=0<q$ use $(-\operatorname{Re}(\bar b z_q),a z_q)$.
* With $0<p<q$ use $(b\bar z_{q-p},-a z_{q-p})$. For all $p,q>0$ the sum frequency gives $(\bar b z_{p+q},-\bar a z_{p+q})$.

In each case multiplying by the conjugate moments, summing and taking the real part gives zero. Each corrected stress $\widetilde C_i$ still transforms with the frequency of the corresponding moment. Thus for positive frequency a bound on $-\operatorname{Re}\widetilde C_i$ valid under all translations bounds the modulus. For the mean the checker uses both signs.

### The budget test

For each interval $[l,u_*]$ of $P/I$, the program checks, with $d_{ij}>0,\ \sigma_i>0,\ \beta_i\geq0$,

$$
 \sum_j d_{ij}B^{(j)}+\beta_i(lI-P)
       +\sigma_i^{-1}\operatorname{Re}\widetilde C_i\ \geq\ 0
$$

and the other sign for the mean. The interval term is nonpositive in the cell. Translation preserves $I,P$ and each $B^{(j)}$. Consequently $|\widetilde C_i|\leq\sigma_i\sum_jd_{ij}B^{(j)}$. For each of the five columns we check in exact fractions

$$
 R^2 h^2 u_*\sum_i\frac{\eta_i^2\sigma_i^2 d_{ij}^2}{w_i}<1.
$$

Indeed the vector with components $|\eta_i\widetilde C_i|/\sqrt{w_i}$ is bounded componentwise by a sum of column vectors with coefficients $B^{(j)}$. The Euclidean triangle inequality bounds its norm by the largest column norm times $B_R$. Contracting with the vector of components $\sqrt{w_i}|a_i|$ adds at most a factor $\sqrt{P}\le h\sqrt{u_*}$ when $I\leq h^2$. This proves $-\dot I/2\geq\delta\|u\|^2$ there at $R$. At zero the linear check suffices. Interpolation gives the same inequality throughout. Since $I\leq\|u\|^2$, entry strictly below $h^2$ implies exponential decay of $I$ and hence decay in $H$.

## Removing both infinite tails

The checker retains $|k|\le K=9$ and vertical indices through $N=41$. The bounds below apply to the full quadratic forms at fixed parameters. In a local stress test write $d_k=d_{i,\min(k,4)}$ for the current row of shares and $d_{\min}=\min_k d_k$. Otherwise use $d_k=1$. For tail estimates use the mass and coefficient norms weighted by $d_k$, or equivalently rescale each harmonic by $\sqrt{d_k}$.

All moments and fixed-field linear terms are supported within the retained coefficients. The mean derivative profiles have degree at most 16, the positive harmonic streamfunctions use indices at most 14 and the two stress polynomials have degrees at most 15 and 16 respectively. Integration shifts indices by one at each application. Multiplication by a polynomial of degree $m$ connects indices at distance at most $m$ by Legendre orthogonality. This gives finite support well below 41 for all fixed mass, gradient and $J$ pairings, including the extra factor $y$ in $J$. The outer correction rows use at most ten coefficients in harmonics through four. The inner corrections use at most 26 mean or 13 nonzero harmonic coefficients in harmonics through six.

### Horizontal removal

For the outer test, bound the diagonal mass terms in absolute value by

$$c_0=(s+\rho+r\|1-W'\|_\infty)/2.$$

In particular this also covers step six since its full mass part is the same. Let $c_p$ be $r m_p$ times the modulus of its moment parameter times the certified norm of the positive stress matrix for $p=1,2$. Thus the parameters used are $x$ and $\sqrt{y^2+w^2}$. For the following estimates write $c=\sum_p c_p$.

A positive stress couples $k$ and $k+p$ across all signed frequencies with cost at most $2c_p\|U_k\|\|U_{k+p}\|$. Charge $c_p$ times each incident mass to each edge touching an omitted frequency. This costs at most $2c$ per omitted mass, and only $c_p$ on the retained boundary $K-p<|k|\leq K$ for that stress. The code checks $\alpha^2(K+1)^2>c_0+2c$, so the omitted horizontal dissipation pays these charges. Deduct the retained boundary charges as quadratic mass forms on **all** their vertical modes.

For a local stress row the corresponding bound on diagonal terms is

$$c_0=R/2+\delta+\beta_i l/d_{\min}.$$

The occupation correction has no other full-mass term. Let $q$ be the stress norm bound divided by $\sigma_i$. All boundary and omitted harmonics have weight $d_4$ because $p\leq3$. Use $q/d_4$ in the horizontal test and deduct $q$ times the unweighted boundary mass. For mean stress there are no crossing edges, just a diagonal cost $q/d_4$ on omitted modes. Linear endpoint checks use zero stress charge and the corresponding endpoint in place of $R$.

### Vertical removal

`proj` keeps the full coefficient identity on retained modes. In the remaining nonnegative gradient terms keep degrees strictly below $N$ for $X$ and strictly below $N-1$ for $Y$. No omitted coefficient can reach those degrees. The omitted vertical part thus supplies at least its weighted coefficient norm squared. Fixed test pairings always use `diff`, the full gradient form.

The remaining bounded mass and stress operator, including the boundary deductions, has norm bounded in weighted mass coordinates by

* $C=c_0+3c$ for the outer tests, since each shifted stress and its adjoint cost $2c_p$ and the deduction costs at most $c_p$,
* $C=c_0+3q/d_{\min}$ for a positive local stress or $C=c_0+q/d_{\min}$ for a mean stress.

This bounds also the bilinear interactions by the product of the two mass norms times $C$. The omitted coefficients can interact only with the retained shell of indices at least $j=N+1-19=23$. For the $Y,Y$ stress product the shift is at most $15+4$, for $X,Y$ at most $16+3$. All other terms have no larger shift.

For coefficients supported from $n\ge a$ the squared norm of their single integral is at most $1/((2a-1)(2a+3))$ times the squared coefficient norm. Indeed each output receives at most two terms. Bounding its square by twice the sum of their squares gives precisely this bound by the antiderivative identity. Applying it again from $a-1$ shows that the mass of either part is bounded by its squared coefficient norm times

$$
 L_a=\frac{1+(K\alpha)^2/((2a-3)(2a+1))}{(2a-1)(2a+3)} .
$$

If $v$ is the weighted coefficient norm of the omitted part and $u_s$ that of the shell, the extra contribution is at least

$$
 (1-C L_{N+1})v^2-2C\sqrt{L_{N+1}L_j}\,v u_s .
$$

The reciprocal test enforces $1-CL_{N+1}>0$. Completing the square gives the diagonal deduction $C^2 L_{N+1}L_j/(1-C L_{N+1})$ on the shell, multiplied by $d_k$ in the original coordinates. This proves the reduction in `reduce_form`, its batched vertex version and `close_tails_basin`.

## Numerical verification and error budget

The following describes the arithmetic assumptions so that the test can be audited. It assumes IEEE binary64 with ordinary rounded operations and square roots, and conventional dot products as in NumPy's CPU BLAS. Fused multiply-add and reassociation of sums are allowed. Linear solves, inversion and Cholesky only propose witnesses. No forward accuracy of those routines is used.

* The input is base64-encoded XZ-compressed JSON. In each `chain` row the first seven entries are $b,s,W,v_1,v_2,m_1,m_2$, scaled by $2^{-35}$, meaning the stored integers are multiplied by this factor. The last entry contains the identity rows, scaled by $2^{-30}$. Mean profiles start at even index two and use every other coefficient. Positive harmonics start at two and use consecutive coefficients. In an identity row, a negative harmonic denotes imaginary phase and 99 denotes the homogeneous coordinate. The three node entries give the coordinates, $\rho$ and the additive rate change. Inner profiles use the same $2^{-35}$ scale, corrections use $2^{-30}$. Cell numbers and node data are exact rationals.
* `B` encloses a complex center with a radius in the sum of the absolute real and imaginary errors. This norm is submultiplicative. Dyadic integers are checked for exact conversion. `wave` uses Machin's formula and 19 alternating arctangent terms. For each arctangent the first omitted term bounds the truncation, and the radius $2^{-48}$ covers both this and conversion. `exactroot` uses integer square root with mesh $2^{-52}$. Polynomial tables use exact fractions before conversion, with the indicated conversion radii.
* Put $e=2^{-47}=64u$ with binary64 unit roundoff $u=2^{-53}$. The usual product bound for $m$ rounding steps is $mu/(1-mu)$ from multiplying the individual $1+\theta$ factors with $|\theta|\le u$. In a real component of a complex dot of length $n$ there are at most $2n$ real products and their sums. Even $4(n+1)$ steps give a smaller bound than $q=e(n+1)$ for these dimensions. For center magnitudes $a,b$ and radii $x,y$, the dot radius therefore uses $a(y+qb)+x(b+y)$ with nonnegative matrix products, inflated by $1+4q$ for its own rounding. The scalar product uses $q=e$. For addition the center error is bounded by $e$ times the computed magnitude plus padding. The nonnegative radius additions get their own factor $1+e$. The reciprocal uses the distance of the input ball from zero. The padding $10^{-220}$ dominates absolute underflow errors even over the longest sums here.
* At the moment nodes the program bounds row sums directly. Each fixed matrix contributes its symmetrized radius and the scalar's uncertainty times the row sum of absolute center plus radius. The linear combination has at most five scaled additions, covered by $12e$ times the absolute combination. Boundary and shell subtractions add their own product and subtraction errors. At the entrance to the factor check the accumulated radius sums are inflated again by $1+10^{-9}$ and padded by $10^{-100}$. This covers the nonnegative row reductions even in serial order, with at most 1024 columns and fewer than 100 additional scalar operations along any one path.
* `pd_factor_rowsum` proposes a factor $L$ at a positive margin $m$. It bounds the symmetric residual of $X-LL^T-m\,\mathrm{Id}$ by the maximum absolute row sum, taking the larger absolute value across transposed entries and adding the input radius row sums. A further $4en\|L\|_F^2+e\|X\|_\infty$ covers the floating products and subtractions. Indeed the row norm of $|L||L|^T$ is at most $\sqrt n\|L\|_F^2$, and the dot error costs at most $(n+1)u/(1-(n+1)u)$ per absolute dot. Here $n\leq1024$. The final factor $1.000001$ and additive $10^{-100}$ cover the nonnegative reductions. If the bound is below $m$, the remaining margin, rounded down, is a valid $\gamma$ by symmetry. For the rectangular solve residual and the small Frobenius norms, $1+10^{-10}$ and $10^{-100}$ cover the sums of at most 4096 squares and scalar operations. Integer Bernstein and rational budget comparisons have no rounding error.

All six stages, the inner metric, both linear inequalities, all 128 component inequalities and the complete moment covers must pass before the interval is printed.
