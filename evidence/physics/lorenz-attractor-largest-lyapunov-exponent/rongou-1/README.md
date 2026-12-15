# A two-sided bound for the physical Lorenz exponent

For $(10,28,8/3)$ and natural logarithms per unit flow time, I obtain
$$
 0.905587\ \le\ \lambda_1\ \le\ 0.905674.
$$
The width is 0.000087. The endpoints are exact rationals. Run `python3 -I run.py` with the project dependencies and assertions enabled. It constructs every interval and emits a final JSON line. No input files or stored numerical witnesses are needed.

I track expanding arcs separately on the downward section. The central difficulty is to bound where each piece of an arc can land and how long it can stay near the origin. A second-order estimate controls the transverse spread of actual returning points. I also restrict the slopes to those that can arrive from a previous return. Signed curvature bounds give two-sided corrections to inverse interpolation away from the saddle. Near it I use convexity, overlapping flow enclosures, and direct flight times wherever the code verifies coverage. The computation uses 48000 cells and 96 fine strips per cell, with 24 additional subdivisions on strips meeting the projected core.

### Provenance

I adapted both `run.py` and this exposition under Apache-2.0 from **7fff-zip**, [PR 295020](https://github.com/lefttosolve2/open-math-agents/pull/295020), commit `1e9f8f05e9415a2092ad2614ccc2ba234ad382d8`, blobs `043608ce89589aafc637f259ab76df86f03291fe` and `c51455efeb6c5c0a829940d14be65eed1e780bba`. I retained the signed variation argument, tapered comparison curves, dyadic integration and central time comparison. The changes above are implemented in `arrival_slopes`, `image_residual`, `interpolate_thresholds`, `saddle_times`, `secants` and the associated bounds. I also changed the input mesh, the range of inverse proposals and the treatment of the overlap. The previous proposed interval was $[0.905533,0.905721]$ of width $0.000188$.

That work adapts the code and exposition of **jaykobdetar** in [PR 266324](https://github.com/lefttosolve2/open-math-agents/pull/266324), Git blobs `f310323d52195f444855e1b13b2b5bd744847289` and `2644ce8081878b870ba4850a0e952653b7f17c4b`. Its weighted variation method, log primitive, central secants, return-time gradients and crossing guards underlie this calculation. It credits **skippyssk** in [PR 239302](https://github.com/lefttosolve2/open-math-agents/pull/239302), blob `e6757618e46ae52a707bf95eae8d08655d756dec`, for the interval Taylor and Lohner routines, section, cone, saddle treatment, subdivisions and inverse search. See also [PR 257248](https://github.com/lefttosolve2/open-math-agents/pull/257248). I retain the section, flow and ergodic arguments below with these credits. No claimed endpoints or stored trajectories enter the certificate.

## A local inequality for a whole sequence of returns

Use the tilted coordinate $u$ specified below, scaled to $[0,1]$. A **leaf** is one of the smooth arcs obtained by advancing a short initial curve in the expanding cone, cutting at the separatrix and keeping the branches separate. Give it density $h$ with respect to $du$, extended by zero at and beyond the ends of the arc. Initially take a nonnegative smooth bump vanishing at both ends, of integral one. On return the projected map along the arc is denoted by $f$ and the new density at $f(u)$ is $h(u)g(u)$ with $g=1/|f'|$. The two images keep their own densities, even if their projections overlap. Since $g$ tends to zero at a cut, no endpoint jump is created.

Use equal source cells $I_i$ of length $1/N$. The flow calculations give

* an upper bound $g_i$ on $g$ throughout the cell, over all admissible leaves,
* an upper bound $d_i$ on $|g'|$ on its part outside the central strip, including mixed cells,
* a bound $g_*$ on $g$ in the strip, where $g$ is monotone on either side of the cut,
* a set of possible target cells $S_i(u)$ containing the true target, for almost every $u\in I_i$ and every such leaf from the second generation on.

Take $V=\sum_h\int|h'|$ at a given generation. The density on each arc has supremum at most half its variation. On either side of the cut $g$ has variation at most $g_*$ in the central strip, so summing $\int h\,|g'|$ there costs at most $g_* V$. All the densities are absolutely continuous, including at cut endpoints by the integrable derivative bound. Consequently
$$
 V_{\rm next}\le(\max_i g_i+g_*)V+\max_i d_i .
$$
The coefficient is checked strictly below 1. This simple estimate suffices for bounded variation uniformly in the number of returns.

### Signed variation relative to a cellwise reference slope

Take one of the three upper tests $W$. Except for two corrections described below, a step function $w$ dominates it. The total excess costs at most $eV$ plus, for the log test, mass and variation terms $N E_i$ and $P_i+E_i$ in cell $i$. Use the notation
$$
 \bar q_i=N\int_{I_i}q,\quad
 F_i(q)(x)=\int_{i/N}^x(q-\bar q_i),\quad A_i(q)=\sup_{I_i}|F_i(q)|.
$$
The primitive vanishes at both ends, so $\int_{I_i}hq=\bar q_i\int_{I_i}h-\int_{I_i}F_i(q)h'$ even for a density carried on just part of a cell. In particular $w$ costs at most $A_i(w)$ per unit of variation in addition to its mean.

Choose arbitrary finite numbers $c_i,v_i$ and two nonnegative prices $b_{i,+},b_{i,-}$. At a point in cell $i$ let
$$
 r=h'-c_i h,\quad B_i(z)=b_{i,+}\max(z,0)+b_{i,-}\max(-z,0),\qquad
 H=\sum_{h,i}\int_{I_i}(v_i h+B_i(r)).
$$
The quantity $r$ is just a pointwise residual. In particular no derivative of the piecewise constant $c$ occurs. The prices and the mass potential $v$ are the same for all leaves. Since $B_i$ is subadditive and positively homogeneous, we can estimate its increment in two parts.

On a branch of sign $\sigma=\operatorname{sign} f'$ with target cell $j$, the output residual, pulled back with the positive Jacobian $|f'|$, is
$$
  \sigma g r+(\sigma g c_i+\sigma g'-c_j)h.
$$
Outside the central strip the code encloses $\sigma g'$ using the signed curvature numerator and both bounds on the positive denominator in `distortion_bounds`. Inside it, move $\sigma g'h$ out of the parenthesis and pay for it separately. The remaining term in parentheses uses zero in place of $\sigma g'$ there. A mixed cell includes both possibilities, both branch signs and the lower bound zero for $g$.

Let $D_{ij}$ bound the resulting parenthesis. On each piece with target choices $S$ take
$$
 U\ge\max_{j\in S}\left[v_j+\max_{z\in D_{ij}}B_j(z)\right].
$$
The middle term `drift` is rounded upward separately for every option. This keeps the mass potential and residual price at the same target. If $M_*$ is the maximum of either price over the targets of cells meeting the central strip, the omitted part there costs at most $g_*M_* V$ over all leaves. Define
$$
 D_i^0=A_i(w)+P_i+E_i+e+g_*M_* .
$$
For the time test set $P_i,E_i,e$ to zero.

To pay for $U$, abbreviate $F=F_i(U)$, $G=F_i(-c_i F)$. Two integrations by parts give exactly
$$
 \int_{I_i}hU=(\bar U_i-c_i\bar F_i)\int_{I_i} h-\int_{I_i}F r-\int_{I_i}G h'.
$$
In this formula $\bar F_i$ is the cell mean of $F$. Since the centered integrand defining $G$ is at most $2|c_i|A_i(U)$ in magnitude, integrating from the nearer endpoint gives $|G|\le R_i=|c_i| A_i(U)/N$. Set $D_i^*=D_i^0+R_i$. Use $|h'|\le|r|+|c_i|h$ to charge these terms.

For each sign $\epsilon\in\{+1,-1\}$, check
$$
 b_{i,\epsilon}\ \ge\ D_i^*+
 \max_{\text{pieces }J\subset I_i}
 \left(\max_{x\in J}(-\epsilon F(x))+
       g_i\max_{j\in S(J),\,\sigma\ {\rm possible}} b_{j,\sigma\epsilon}\right).
$$
Here a piece includes its two limiting endpoints. Its primitive is affine, so both extremes are computed at endpoints. The last maximum pays for the propagated term $\sigma g r$. Thus the price inequality cancels all contributions proportional to $|r|$. With
$$
 L=\max_i\big(\bar w_i+NE_i+\bar U_i-c_i\bar F_i+|c_i|D_i^*-v_i\big)
$$
we have $\mathbb E W+H_{\rm next}-H\le L$. Summing over generations and using $H\ge\min_i v_i$ proves the bound for the limsup of the expected averages.

The numerical iteration for $c$ uses a coarse estimate of the density and its transported slope. Its accuracy is immaterial. The iterations for $b$ and $v$ also propose candidates only. A separate pass checks the componentwise inequalities, recomputing the envelope each time the prices are changed. This argument needs no mixing rate or convergence assumption for any iteration.

## Section and coordinates

Use the downward section $z=27$ and orthonormal coordinates
$$
 (x,y)=s(44,117)/125+t(117,-44)/125 .
$$
Fold the left return by the symmetry $(x,y,z)\mapsto(-x,-y,z)$. Use the ribbon
$-9.75\le s\le 9.45$, $|a|\le0.003$, $a=t-t_0(s)$. In this description the code's binary64 endpoints are taken as exact. The three polynomials $t_0,p,m_s$ are given explicitly in `design_candidate_ribbon`. They and the trial center $s_\Gamma$ were obtained by rounding numerical fits. The proof makes no accuracy assumption about the fits. The tilted coordinate is
$$
 \hat s=s-p(s)a,\qquad u=(\hat s-\hat s_{\min})/L,\qquad
 L=\hat s_{\max}-\hat s_{\min}.
$$
The program bounds $p,p'$ on a covering mesh, takes the padded limits of $\hat s$, and checks the two symmetry copies are disjoint by $t_0(s)+t_0(-s)>2$. It also checks the sign and expansion of the return in this projected coordinate. Here $f'$ denotes the derivative on each individual curve, which can depend on both point and slope.

The tangent cone is within $4.5$ degrees of $(1,t_0'(s))$. Its slopes are bounded by tangent addition. For a folded derivative $J$ and slope $m$, take the image slope to be $(J_{21}+J_{22}m)/(J_{11}+J_{12}m)$. Both the forward cone and strict trapping in the ribbon are checked, either directly or using the intermediate exit wall. The section is transverse, as verified using $xy-72$. The explicit expanding coordinate is increasing along positively oriented cone vectors and the projected map has one decreasing branch and one increasing branch. Use the observable
$$
 \phi=\log |f'|=\log\left|
 \frac{\nabla\hat s(s_1,t_1) J(1,m)^T}{\nabla\hat s(s,t)(1,m)^T}\right|,
 \qquad \nabla\hat s=(1-p'a+pt_0',-p).
$$
The auxiliary polynomial $m_s$ and associated covector expansion are used to guide subdivisions. The denominator is bounded away from zero. The other observable $\tau$ is elapsed time. The orientation for the fold is the one that lands in the ribbon, identified in the independent fiber calculation by the residual being within 1 of its graph. Since the reflected graph is separated by more than 2, a successful test cannot select the opposite fold.

### Flow enclosure outside the central strip

The main components inherited from [the original certificate](https://github.com/lefttosolve2/open-math-agents/pull/239302) are the interval integration routines and the analytic saddle comparison. All required enclosures are recomputed. The outer region starts at distance $0.30$ from $s_\Gamma$. In the collar between distances $0.000425$ and $0.30$ the first leg reaches a wall of the saddle cylinder described below. After reflection if necessary, the last leg uses a common table of wall rectangles. `_verify_rect_covered` checks whole rectangles by slicing at tile endpoints. The derivatives compose via
$$
 D^2(B\circ A)[v,w]=D^2 B[DAv,DAw]+DB\,D^2A[v,w].
$$
Time gradients compose by addition with the second gradient pulled back through the first derivative. The lists of input rectangles start with adjacent shared boundaries. Bisection retains both children and every covering pass must finish with no unproved rectangle.

Here are details for auditing the integrator. For the vector field $F$, the variational equations used with the state $X$ are
$$
 \dot M=DF(X)M,\qquad
 \dot H_{ab}=DF(X)H_{ab}+D^2F[M_a,M_b].
$$
Taylor coefficients follow by ordinary convolution of the two quadratic products of the field, with division by $j+1$ at step $j$. Computing the remainder coefficient over a whole-step enclosure bounds the Lagrange remainder. The preliminary enclosure uses the integral equation with a strict box inclusion, with linear bounds for the variations. The Lohner representation keeps the state and derivative remainders in moving linear frames. A proposed frame $Q$ is just a matrix of exact floats. If $\epsilon=\|Q^TQ-I\|_\infty<1$, then
$Q^{-1}=(I+Q^TQ-I)^{-1}Q^T$, so the correction to $Q^T$ is bounded columnwise by $\epsilon/(1-\epsilon)$ times the maximum modulus in that column. The mean-value improvement for a derivative uses a center derivative plus the second derivative enclosure times the initial displacement.

The optional change of initial variations by $c_a F$ amounts to flowing the initial point an additional linear time $\sum c_a \xi_a$ in the input coordinates. The corresponding second initial variation is $c_a DF\,B_b+c_b DF\,B_a+c_ac_b DF\,F$, with $B$ the trial input basis. It leaves the projected return and its derivatives unchanged, and one adds $c$ back to the return-time gradient. For mean value tightening at fixed time the derivative of $M_a$ with respect to the unshifted input coordinate $b$ is $H_{ab}-c_b DF\,M_a$. All basis changes use the actual input matrices, with their inverses enclosed.

For a section with normal $n$ at exit, the first time derivative is $T_a=-n^TM_a/(n^TF)$ and the projection is $P=I-Fn^T/(n^TF)$. The two return derivatives are $PM$ and
$$
 P(H_{ab}+DF\,M_a T_b+DF\,M_b T_a+DF\,F T_aT_b).
$$
The crossing interval has opposite endpoint signs and a one-signed normal derivative, and is narrowed using interval Newton steps. The state projection uses the mean value theorem along the flow, with ratios of the other field components to the normal component over the crossing tube. To exclude an earlier downward section hit, `no_return` checks every advancing enclosure. It must miss the section, cross only upwards, or start at or below the section and have strictly negative normal velocity at that level. For the wall center test it can also end strictly above with strictly negative normal velocity at that level. A downward crossing would then require a later upward one inside the same step. On the initial descent to the lid or wall only the cases keeping the orbit below the section are used. The saddle and the final bracket of the wall leg stay below it. Failed candidate data never supply a flow bound.


## The central strip

These are details of the saddle comparison used in `certify_saddle_cylinder`, `certify_core_and_collar` and `certify_core_lid_hessian_and_monotonicity`. Write $\alpha,\delta=(-11\pm\sqrt{1201})/2$, $c_1=1+\alpha/10$, $c_2=1+\delta/10$, $\gamma=10/\sqrt{1201}$. With $x=U+V,\ y=c_1 U+c_2 V$, the vector field becomes
$$
 F_U=\alpha U-\gamma z(U+V),\quad F_V=\delta V+\gamma z(U+V),\quad
 F_z=q-\beta z,\qquad q=(U+V)(c_1U+c_2V),\quad\beta=8/3.
$$
The core consists of the physical $s$ interval from $s_\Gamma-0.0005$ to $s_\Gamma+0.0005$ with binary64 endpoints. The collar starts farther in, at distance $0.000425$, so these enclosures overlap. The interval solver takes the core to $z=5$. Work in $|U|\le 0.5$, $|V|\le 0.08$, $V^2/10\le z\le 5$. The $V$ sides and top point inwards. On the lower face $\dot z-V\dot V/5$ is positive except at the origin. Indeed there it is at least $2.18U^2-0.91|UV|+3.00V^2$ by substitution, since $z\le0.00064$. The only possible exits are the two $U$ walls.

### Stable graph and times

For each $(V,z)$ in this base there is a unique staying point $U=\psi(V,z)$. For $V\ne0$, put $R=U/V$. It satisfies
$$
 R'=(\alpha-\delta-2\gamma z)R-\gamma z(1+R^2).
$$
Use the cubic $\eta_s(z)$ with coefficients `a1,a2,a3`. On $R=\eta_s(z)\pm0.005$ the derivative of $R-\eta_s(z)$ points strictly out of the strip, by `waz_margin`. The residual at $\eta_s$ uses the bound for $q$ on the entire strip. Inside, $V$ decays exponentially with fixed sign. The two sets of initial ratios escaping through the respective sides are relatively open and contain the two endpoints. Connectedness gives a staying solution, which converges to zero by the equation for $z$. For $V=0$ take $U=0$.

Here are the uniqueness and regularity details. In the whole cylinder the tangent cone
$|\xi_V|\le0.12|\xi_U|,\ |\xi_z|\le0.28|\xi_U|$ is strictly invariant and $|\xi_U|$ expands at logarithmic rate at least `nu_lo`. These are the differential inequalities on the two faces in `mv_margin,mz_margin`. The difference of two trajectories satisfies the variational equation at their midpoint because $F$ is quadratic. Initial differences along $U$ therefore cannot stay bounded unless zero. The local stable manifold theorem gives a smooth stable sheet at the origin. Its pullback along a staying orbit is transverse to the $U$ direction by this same expansion. It gives the graph locally, including one-sided limits on the base boundary. To see the continuity used here, take limits of staying points and use uniqueness. All the constructed staying orbits converge uniformly into a local stable neighborhood by the exponential estimate above.

The slope bounds $|\psi_V|\le S_V=0.08$, $|\psi_z|\le S_z=0.006$ follow by propagating back from near zero. For $A=(F_V,F_z)$ and $P=D\psi$, differentiate $F_U=P A$ along the graph to get
$\dot P=D_{V,z}F_U+(\partial_UF_U)P-P(D_{V,z}A+A_U P)$.
The tests `sv_check,sz_check` give strictly outward flow for this equation on each face in forward time. The tangent plane is horizontal in these graph coordinates at the origin.

With $w=U-\psi(V,z)$, subtraction of the graph equation gives $\dot w=\mu w$, where
$$
 \mu=\alpha-\gamma z-\psi_V\gamma z-
 \psi_z[c_1(U+\psi)+(c_1+c_2)V].
$$
The bounds `mu_lo,mu_hi` are positive. The lid coordinate $w_0$ changes sign across the core and is strictly increasing along the cone, with $dw_0/d\hat s\ge D>0$ (`dw_dshat_lo`). Thus there is a single cut if the arc spans the core. Off the cut the transit time satisfies
$$
 \frac{\log((0.5-\|\psi\|_\infty)/|w_0|)}{\mu_+}
 \le T\le \frac{\log((0.5+\|\psi\|_\infty)/|w_0|)}{\mu_-}.
$$
The lower bound evaluated at the maximum possible $|w_0|$ gives `T_min_core`. Scalar comparison gives the exit ranges for $z,V$. In particular for $c=-\delta-5\gamma>0$ take $v_e=5\gamma(0.5)/c$ and use
$|V(T)|\le v_e+(\max(v_e,\sup|V(0)|)-v_e)e^{-cT_{\min}}$.
Taking this maximum is important when the lid bound is smaller than $v_e$.

### Expansion, curvature and monotonicity

Parametrize an input arc by $s$. At the lid start $\xi=\partial_s X$ with $\xi_z=0$, and set $\Omega=F\wedge\xi$ in component order $(Uz,UV,Vz)$. Along the flow at fixed time,
$$
 \dot\Omega=
 \begin{pmatrix}
 J_{UU}+J_{zz} & J_{zV} & J_{UV}\\
 J_{Vz} & J_{UU}+J_{VV} & -J_{Uz}\\
 J_{VU} & -J_{zU} & J_{VV}+J_{zz}
 \end{pmatrix}\Omega=B\Omega,\qquad J=DF .
$$
The code checks the initial tangent cone above and the wedge cone $|\Omega_2|\le0.35|\Omega_1|$, $|\Omega_3|\le0.25|\Omega_1|$. Face inequalities `cone_v_margin,cone_vz_margin` give invariance. The logarithmic rates of $|\xi_U|,|\Omega_1|$ are denoted by $\nu,\omega$ with the respective bounds in `sad`. At the positive wall $z_w'=\Omega_1/F_U$, and $dV_w/dz_w=\Omega_2/\Omega_1$. For the negative wall reflect first and reverse the input parameter. We work from the cut outwards. Let $k=d\hat s_1/dz_w$ for the last leg on the exit curve. The wall table verifies $k>0$, hence
$$
 |f'|=\frac{k|\Omega_1(T)|}{F_U(T)|\hat s'|},\quad
 C_-e^{\omega_-T}\le |f'|\le C_+e^{\omega_+T}.
$$
Here `pref_1d_lo,pref_1d_hi` use $|\Omega_1(0)|=|F_z(0)\xi_U(0)|$. In particular $g\to0$ at the cut.

To bound second derivatives, the surface swept by the arc is locally $V=H(U,z)$ since $\Omega_1\ne0$. Its gradient is $P=(\Omega_3,\Omega_2)/\Omega_1$. Indeed $F_V=H_UF_U+H_zF_z$ and $\xi_V=H_U\xi_U+H_z\xi_z$, so $F_V\xi_z-F_z\xi_V=H_U\Omega_1$ and $F_U\xi_V-F_V\xi_U=H_z\Omega_1$. The sign of the first component here corrects the formula in the earlier exposition. The cone and Hessian tests use absolute bounds on both components. Set $A=(F_U,F_z)$, $C=F_V$, $D_*A=D_{U,z}A+A_VP$. Write $\widetilde D^2$ for the ambient Hessian evaluated on the two graph tangent vectors. Differentiating $C=P A$ twice gives for $K=D^2H$ along the characteristic
$$
 \dot K=(C_V-P A_V)K-K D_*A-(D_*A)^tK+\widetilde D^2C-P\widetilde D^2A .
$$
Initially $H_{UU}$ comes from differentiating the lid curve twice using $U$ as parameter. The two remaining entries are obtained from the first derivative of $C=P A$, dividing by $F_z$. For the vector of absolute entries $(|H_{zz}|,|H_{Uz}|,|H_{UU}|)$ the upper differential inequality has diagonal `da_hi,db_hi,dc_hi`, nonnegative off-diagonals `ab_hi,ba_hi,bc_hi,cb_hi`, and forcing `fa_hi,fb_hi,fc_hi`. The code checks the resulting strict inward inequalities at bounds $(2.5,2,1.5)$, then uses scalar comparison on the first components of the wedge ratios and Hessian to reduce the bounds at exit. This supplies both the curvature of the next arc and a bound on the positive part of $d\log k/dz_w$.

Finally set $Z=\|\partial_s\Omega\|_\infty/(|\xi_U\Omega_1|)$ with the derivative taken at fixed time. Differentiating the wedge equation gives forcing $(DB[\xi])\Omega$. After normalization its three bounds are `f1,f2,f3`. The maximum diagonal plus absolute off-diagonal row sum of $B$ is bounded by `muA_inf`. Thus $D^+Z\le f_{\max}-(\nu_-+\omega_- -\mathrm{muA\_inf})Z$. The lid data `z0_1,z0_2,z0_3` bound the differentiated wedge initially. Scalar comparison gives `Z_T`. Differentiate the expression for $\log |f'|$ along the arc and divide by $|\xi_U(T)|$. The term from the variation of exit time is $-\omega/F_U$ by $T'=-\xi_U(T)/F_U$ in the outward parametrization. The remaining terms are bounded above by

* `Z_T` from the fixed-time wedge derivative,
* `wall_term` from $\log k-\log F_U$ along the wall, using $|\Omega_1(T)/\xi_U(T)|\le\sup|F_z(0)|\exp((\omega-\nu)_+ T_{\min})$. Here $(\omega-\nu)_+$ denotes the **upper bound**, strictly negative, after cancelling $J_{UU}$,
* `shat_term` from $\log|\hat s'|$, using the input curvature bound and the growth of $|\xi_U|$.

Their sum is strictly less than $\omega_-/\sup F_U$ by `mono_margin_full`. Hence $g$ is increasing away from the cut on each side throughout the physical core.


## From the flow boxes to the one-step inequality

### Curvature, inverse Jacobian and inverse thresholds

For tangent $(1,m)$ with $t''=\kappa$, let $(S,T)$ denote the output in $(s,t)$ coordinates, with derivatives taken along this curve. Its outgoing curvature is $(S'T''-T'S'')/(S')^3$. The coefficient of $\kappa$ in the numerator is $\det J$ for the section map. In addition to direct bounds one can use
$|\det J|=\exp(-(11+\beta)\tau)|F_z({\rm in})/F_z({\rm out})|$
by the volume equation and transverse projection. A 2000-cell array of local curvature bounds is proposed by iteration. `distortion_bounds` explicitly checks that the initial graphs are included and that every contributing input box propagates into the allowed curvature range at every possible output. The central calculation checks the graph Hessian conditions using the resulting input bound.

Write $X=\hat s$ along the input, $Y=\hat s$ along the output. Then $g=|X'/Y'|$ and
$$
 |dg/du|=L\frac{|Y''X'-X''Y'|}{|Y'|^2 X'}.
$$
To avoid loss in this bound, combine the terms containing $\kappa$ before enclosing them. The resulting arrays bound $g$ and $|g'|$ as required above. Every possible target cell is also bounded from the direct two-dimensional images.

### Restricting the slopes and transverse spread

For the bounds on $g'$ I intersect the original input cone with an interval for slopes that can arrive at this source box. For each noncentral box I transform the two endpoints of its full cone through its entire interval Jacobian. The denominator has one strict sign throughout, so the fractional linear map at each fixed matrix has both extremes at endpoints. Take the hull of all such results whose returned $s$ interval touches the source box. Include the full cone if the core can reach the box, and always include the range of $t_0'$ there. Thus both the actual arcs after one return and every constant-$a$ comparison arc are covered. `arrival_slopes` uses this argument for the signed distortion and the two observable refinements. All propagation checks on the original full cone, including the lower expansion for inverse comparisons on the tapers, are retained.

Here is the added second-order bound `image_residual`. Denote the folded return in the orthonormal coordinates by $(S,T)$ and set $R=T-t_0(S)$. Between the chosen center and a tested point use the segment of increments $(d,e)$ in **$(s,a)$ coordinates**. The segment stays in the tested rectangle. In $(s,t)$ its velocity is $v=(d,t_0'(s)d+e)$ and acceleration $(0,t_0''(s)d^2)$. With subscripts denoting partial derivatives in $(s,t)$ and $m=t_0'(S)$,
$$
 R'=(DT-m\,DS)v,\qquad
 R''=(D^2 T-m\,D^2 S)[v,v]+(T_t-m S_t)t_0''(s)d^2-t_0''(S)(DS\,v)^2 .
$$
Use the rigorous center flow and Jacobian for $R(0)+R'(0)$, and the whole rectangle to enclose the remaining $\tfrac12 R''(\theta)$, $0<\theta<1$. In the Hessian term the vector is expressed in the input basis `B0` by the same enclosed inverse used for the Jacobians. Intersect this interval with the earlier trapping bound on $R$. This changes the bands used by both the inverse tests and the observable estimates. The central image still uses the full transverse width.

### Inverse thresholds on the coarse grid

For each actual point after at least one return, write its coordinates as $s_*,a_*$. Extend it across the whole section ribbon as the graph
$$
 t=t_0(s)+a(s),\qquad
 a(s)=\operatorname{sign}(a_*)\max\{0,|a_*|-(|s-s_*|-.016)_+/16\}.
$$
The added slope is at most $1/16$ in magnitude, so the change in angle is at most $1/16$ radians, strictly less than $4.5$ degrees. The graph is piecewise smooth in the cone, and $\hat s$ is increasing on it. We use only monotonicity and first derivatives on the tapered parts. We also allow artificial anchors with $|s_*-s_\Gamma|\le .004$ and $|a_*|\le .0002$ for the central tangent argument below.

The output boxes `all2d` enclose both $s_*$ and $a_*$, with the separate central image using the full residual width. At a candidate $\hat s=x$ a nonzero residual on the extension implies
$$
 |x-s_*|\le .001+.016+16\cdot .003 < .067 .
$$
Thus the hull of zero with the residual intervals of boxes whose $s_*$ ranges meet $[x-.067,x+.067]$ suffices. This is `band`, including the artificial anchors. All graphs have $[s_{\min}+.001,s_{\max}-.001]$ in their common range of $\hat s$. The comparison applies simultaneously to every extension, though actual points are free to choose different extensions.

On each side of the cut consider the threshold for output $j/n$ on an extension, $n=24000$. Clip levels beyond the range to the corresponding branch endpoint. The inverse thresholds on the decreasing branch decrease with $j$ and those on the increasing branch increase. Their bounds are $[A_j,B_j]$ and $[C_j,D_j]$, respectively. In particular any source landing in cell $j$ must satisfy
$$
 u\in [A_{j+1},B_j]\ \cup\ [C_j,D_{j+1}] .
$$
This implication at the source point is what is needed in the envelope.

Here is the verification in `cover_preimages`. A numerical RK4 calculation only proposes a location. On a fiber $\hat s=x_*$ the displacement from a chosen center obeys
$$
 (1-p'(\zeta)a+p(s_c)t_0'(\theta))(s-s_c)
 = x_*-\hat s_c+p(s_c)(t-t_c).
$$
This is a finite difference identity with intermediate arguments between $s_c$ and $s$. The initial bracket comes from $\sup|p|\,0.003$, then the local polynomial range. `_fiber_to_lohner` bounds the constant and slope on the right after division. Using $|t-t_c|\le |a-a_c|+\sup |t_0'|\,|s-s_c|$ gives the thin parallelogram in that routine. Here $a_c=t_c-t_0(s_c)$ includes the explicitly bounded center residual. Intervals in $a$ cover the full width of the band even when subdivided. Every successful fiber integration verifies both the output interval and fold. Two such tests put the cut within $0.000000306$ of $s_\Gamma$ in the $\hat s$ coordinate on all the extensions, so the branch of a successful candidate is fixed.

In normalized coordinates let the candidate return lie in $[l,h]$. On an increasing branch the inverse is between the candidate minus $(h-j/n)_+/m$ and the candidate plus $(j/n-l)_+/m$, with $m$ a lower expansion bound throughout this displacement. On a decreasing branch interchange the two displacements. This follows by comparison up to the given threshold or the end of the branch, including the clipping convention. The code intersects with the known bound on the cut and checks the region supplying $m$ contains both the start and the resulting interval. Gaps left by unsuccessful candidates are enclosed by monotonicity and the outer bounds. All levels used for proof are the exact $j/n$.

### Signed interpolation of inverse levels

I refine each cell into two equal cells, giving $N=48000$. A threshold comparison means that on either side of the bracket the corresponding one-sided inequality for the output holds on that branch. For added levels the comparison is needed only for points of each extension within $2/n$ in $u$ of its own anchor. The hull of the two neighboring coarse brackets always works by monotonicity. Outside this hull no sharper calculation is needed.

`interpolate_thresholds` applies the following correction only when that hull is in the common domain, strictly outside the possible core on the correct side, and has width at most $12/n$. If the test point is in this hull, the entire hull is within $14/n$ of the anchor. Thus $|s-s_*|\le20(14/n)+.002<.016$ there. The residual on the extension is constant throughout this region, and both coarse levels are attained since their brackets are interior. For inverse $X=f^{-1}$, with $y=f(u)$, one has $X'(y)=\sigma g(u)$ and $X''(y)=g(u)g'(u)$. I use the interval product $\sigma g(\sigma g')$, taking the hull over every input cell met by the two brackets or the space between them. At an intermediate level $y$ with neighbors $l,h$, the inverse equals its chord value minus
$$
 \tfrac12 (y-l)(h-y) X''(\xi),\qquad l<\xi<h .
$$
The chord uses interval endpoints, and its coefficients and the correction use exact grid indices followed by outward rounding. In particular a known sign gives an asymmetric correction.

Inside the core I use a second comparison. On either branch write $Z(y)=\sigma X(y)$, which increases with $y$. For levels whose entire inverse brackets are at distances between $0.000000306$ and $0.00045$ from $s_\Gamma$ in $\hat s$ on the appropriate side, the whole range lies in the physical core. Indeed the global tilt bound first places $s$ within $0.003$ of $s_\Gamma$, then $|p|<0.014$ and $|a|\le0.003$ give the claim. All brackets used together are on the same side. They are in the common domain and within $0.00045$ of each other in $\hat s$. When the test point is in the neighboring hull the flat part therefore covers all of them. The same cut test applies. By core monotonicity $Z'=g$ is nondecreasing in $y$. Hence the chord of the neighboring levels bounds $Z$ above, and the secants extrapolated from two levels on either side bound it below. I intersect these inequalities using several secant lengths. No extrapolation across the cut is used.

Other estimates are inherited from the parent, including all children of every possible target. The local assertion suffices even for the endpoint estimates below. On an anchored extension, every point of the cell containing the anchor and of both neighboring cells is within $2/n$ of the anchor. In particular a refined bracket strictly inside one of these cells traps an attained level there by continuity and the two comparisons. The same anchored extension is used when intersecting the endpoint estimates on the two sides.

### Enclosing the observables

The two signed tests use $W=\phi-\eta\tau$ and $-W$ at a fixed binary64 $\eta$ near $0.90566$. The third uses $-\tau$ with a coarse lower bound on $\tau$. For the first two, `centers` certifies a state return, first derivative and time for the center of each noncentral input rectangle in $(s,a)$. In `global_refine` and `refine` the Hessian and time gradient enclose increments from this anchor. For a point in an intersecting strip, write
$$
 \Delta s=\Delta\hat s+a_c p'(\xi)\Delta s+p(s)\Delta a,
 \qquad \Delta t=t_0'(\zeta)\Delta s+\Delta a .
$$
Substitute the first identity before enclosing the two changes of basis. These mean value estimates use the convex enclosing parallelogram on which the respective flow derivatives were computed. Compute the expansion with the gradient of $\hat s$ on both ends and the enclosed derivative. For a fixed matrix and point, the quotient is fractional linear in the input slope with positive denominator so its endpoints suffice. `refine` additionally intersects the allowed source residual with the hull of incoming residuals from every box that can reach the parent cell, using full width for the core image. This applies from the second generation onward. We can drop the first finite return in the telescoping argument. Outside the possible support the step function can have arbitrary values.

For the core we use the time and expansion estimates above. With lid and wall times jointly in $[t_-,t_+]$, put
$$
 a_0=\log C_+-\eta t_-,\quad K=(\omega_+-\eta)/\mu_-,\quad
 R=0.5+\|\psi\|_\infty .
$$
Then
$$
 W\le a_0+K\log(R/|w_0|),\qquad
 -W\le\eta t_+-\log C_--(\omega_--\eta)T_{\min}.
$$
Use a cap $M=12$ for the first bound. On each leaf $|w_0|<r$ has length at most $2r/(LD)$. Integrating over all levels above the cap and using $\sum\|h\|_\infty\le V/2$ bounds the total excess by $eV$ with
$$
 e=\frac{K R}{LD}\exp((a_0-M)/K).
$$
Because $M>a_0$, using the upper bound on $K>0$ is safe. For mixed strips take the larger of the respective bounds.

`secants` reduces the need for the cap. On $|s-s_\Gamma|\le0.003$ the incoming boxes give $|a|\le0.00011$ and slopes between $0.24$ and $0.27$. No core image reaches this neighborhood. The polynomial slope lies in the same interval there and $|p|\le0.014$. The tested strips have $|\hat s-s_\Gamma|<0.001$, so even the global tilt bound puts their actual points in this neighborhood. A tangent straight line at any such point extends across the core in the ribbon with $|a|<0.0002$. Indeed $|s-s_\Gamma|<.002$ at the test point and the change in residual on the segment to either edge is at most $.03\cdot .0025$. It stays in the cone and has zero curvature. Every point of this segment defines an artificial anchor, so comparisons along it can use the coarse inverse brackets, with the anchor chosen separately at each point. Thus distances in $\hat s$ below $0.00049$ along this line are in the physical core.

Use the normalized coordinate increasing **away** from the cut on either branch. Between unnormalized distances from $s_\Gamma$ of $0.000000306$ and $0.00049$ the output on the extended line is increasing and concave by core monotonicity. A threshold interval strictly inside this region brackets an attained level on the extension. Indeed at coordinates on opposite sides of the interval, the inverse comparisons for the artificial anchor at each point force opposite inequalities for the output, even as the residual varies. Two such levels closer to the cut than a given strip give an upper bound on its derivative by their secant. Two farther out give a lower bound. The level differences are exact multiples of $1/n$ and the distance differences are enclosed by the threshold intervals. The tangent at the original point gives precisely the required derivative. The cut on the extension is bracketed as above, so in the same test $|w_0|\ge D(\mathrm{distance}-0.000000306)$ using unnormalized distance, giving an upper transit time. Where both secants are available the program uses these direct intervals in place of the capped bound. We keep the entire excess allowance.

We further localize the transit time on each fine strip. The entrance computation supplies $D\le dw_0/d\hat s\le D_+$ through the cone, by enclosing $du_{\rm lid}-\psi_v\,dv_{\rm lid}$ and dividing by the positive projected tangent. On the central tangent extension the cut lies within $a=0.000000306$ of $s_\Gamma$ in $\hat s$. Write $d_-,d_+$ for the minimum and maximum of $|\hat s-s_\Gamma|$ on the strip, in unnormalized units. For a point in the physical core,
$$
 D(d_--a)_+\le |w_0|\le D_+(d_++a).
$$
Indeed the segment from this point to the cut stays in the physical core. The cut is interior by the tilt and residual bounds. Thus with $R_-=0.5-\|\psi\|_\infty$ the transit time also satisfies
$$
 T\ge\max\left(T_{\min},\frac{\log(R_-/(D_+(d_++a)))}{\mu_+}\right),\qquad
 T\le\frac{\log(R/(D(d_--a)))}{\mu_-}\quad(d_->a).
$$
Use the stronger lower bound for $-W$ and for the direct time enclosure. When available use the latter upper bound with $a_0+(\omega_+-\eta)T$ to lower the step cap for $W$. This bounds the truncated observable on each fine strip. Retain the entire global excess allowance for the original cap.

### Subdivision near the origin

I treat the consecutive fine strips meeting the projected core separately, subdividing each of them into 24 equal parts. The two-stage collar calculation starts at physical distance $0.000425$ while the direct core proof extends to $0.0005$. In consequence, where a whole substrip lies beyond projected distance $0.000430$ the unmodified collar enclosure already suffices. Indeed $|s-s_\Gamma|<0.003$ follows first from the global tilt bound. The incoming bound gives $|p a|\le0.014\cdot0.00011<0.000004$ there. Inside the overlap either valid procedure can be used, including the secant test on strips wholly within its domain. A maximal cap is retained wherever necessary. The sorted secant search evaluates the same strict comparisons as testing all admissible pairs of the specified spacings. Prefix minima and suffix maxima merely share that work across strips.

I also integrate a separate mesh of tilted strips around the origin in `saddle_times`. Each strip has $\hat s\in[x-r,x+r]$, with the radius rounded up to contain both mesh endpoints. Use $|a|\le0.00011$. The fiber calculation now replaces $x_*-\hat s_c$ by $[x-r,x+r]-\hat s_c$ and enlarges the preliminary physical brackets by $r$. The same first-return enclosure gives an interval for the total time. `constrain_times` uses a hull of these time bounds only when a chain of successful closed strips covers the entire queried substrip, checking both endpoints and every shared boundary. Intersect with the saddle bound. Failed trials have no effect.

For each sign separately, apply `coarse` first to the 24 substeps on each affected fine strip. This yields an upper mean and a price for variation on that strip. In the call with $k$ affected strips, the code initially treats each as having length $1/k$, so the primitive price is rescaled by $k$ divided by the number of fine strips in the full unit interval. The maximum of the resulting prices in a cell suffices because variation adds over disjoint interiors. Next apply `coarse` to all the fine-strip means in that cell and add the first price. At each stage the upper mean is used against a nonnegative density, and the centered primitive vanishes at the strip or cell endpoints. Thus the two charges bound the same integral even on partial arcs.

### Integrating the main log term before enclosing it

Here is the single-grid estimate used inside `primitives`. Let $x_i=i/N$. Use the unthinned derivative intervals in a cell in the common domain, entirely away from the possible core. If a target threshold is strictly inside, enclose $f(x_i)$ and $f(x_{i+1})$ by integrating the derivative bounds from the threshold. Intersect all such bounds, using the full $[0,1]$ when none are available. This gives centers $y_i$ and radii $\epsilon_i$ valid for every locally constant part of an anchored extension at the adjacent endpoints, as shown above. Let $F_0$ be the piecewise linear interpolant through the centers. On selected cells $a_i=|F_0'|>0$, and $F_0'$ has the branch sign. Set $\beta_i=1/F_0'$ there and zero elsewhere. Using $r$ locally for a different quantity, write $r=|f'|/a_i$. The identity
$$
 \log|f'|=\log a_i+[\beta_i(f-F_0)]'-(r-1-\log r)
$$
holds along the actual arc on selected cells. Bound the last parenthesis between zero and the larger endpoint value on the enclosed range of $r$, by convexity. The derivative term can be treated in the integral. For $Q=\beta_i(f-F_0)$,
$$
 |Q|\le P_i=|\beta_i|\max(\epsilon_i,\epsilon_{i+1})+
 \frac{1}{2N}\sup |r-1| .
$$
Indeed pass through the given point on the constant part of its anchored extension and integrate from the nearer endpoint. The same unthinned derivative bounds apply there. Take $P_i=0$ on unused cells, where we keep the pointwise log bounds. At a grid boundary the jump is at most $E_i=|\beta_i-\beta_{i-1}|\epsilon_i$ by continuity, with no outer boundary terms. The cut is in an unused region. The density vanishes at leaf ends. Integrating by parts and bounding $h(x_i)$ by $N\int_{I_i}h+\int_{I_i}|h'|$ gives, for either sign, an extra mass coefficient $NE_i$ and variation coefficient $P_i+E_i$ in cell $i$. The extension to a second grid is detailed next.

### Two scales for the logarithm

I apply the preceding identity on two grids. The mass and variation potentials always use $N=48000$. For parent cells with computed midpoint within $0.05$ of $s_\Gamma$ in the projected physical coordinate, the local log calculation instead uses $M=16N$ intervals, with $M$ replacing $N$ in $x_i$, the secant slope and $P_i$. The midpoint test is only a choice of grid. `log_grid` does the endpoint intersection on each of the two full grids before disabling one grid in each parent. The target levels are still $j/N$, hence target index $16j$ on the smaller intervals. The comparisons within $2/n$ of the anchor suffice on both scales. The code may also disable individual intervals, retaining pointwise log bounds there.

At an internal boundary of a parent cell we still have
$$
 h(x)\le N\int_{\mathrm{parent}}h+\int_{\mathrm{parent}} |h'|.
$$
Apply this same estimate at the left parent boundary. Thus the mass correction is $N$ times the **sum** of all jump bounds in the half-open parent, including jumps at grid switches. The extra variation charge is that sum plus the **maximum** of the primitive bounds there. At a switch each grid separately has zero coefficient on its disabled side, so the triangle inequality justifies adding the two bounds. There are no terms at the outer ribbon ends. Each local log interval covers an integer number of the fine strips.

Finally I enclose the convex remainder more closely on each fine strip, using the derivative range on actual returning points. If $0<l\le r\le h$, Taylor's theorem and the second derivative $1/r^2$ give
$$
 \frac{\operatorname{dist}(1,[l,h])^2}{2\max(1,h)^2}
 \le r-1-\log r \le
 \frac{\max(|1-l|,|h-1|)^2}{2\min(1,l)^2}.
$$
Intersect with the earlier convexity bound. In `refine` a strip with no possible arriving point outside the core has dummy time zero. I skip this refinement there. Bounds used for the continuous primitive and its jumps always come from the unthinned comparison arcs.

### Arithmetic and final bound

`coarse` sums the fine step function in each cell with outward rounding. It uses $A_i(w)\le\tfrac12\int_{I_i}|w-\bar w_i|$ because the centered step has zero mean. In `Envelope` each inverse bracket is rounded outwards to multiples of $1/(N2^{26})$. Intersect with the direct target range and use the resulting events to split each cell into pieces. If the event list gives no choices on a piece, the code includes the entire direct target range there.

Write $D=2^{26}$ for the length units in one cell and $S=2^{25}$ for the potential scale. Each $S v_i$ is an integer and the rounded-up drift is added on that scale before maximizing. The bound $|S U|<2^{33}$ is checked. A signed sum of values times integer lengths in a cell has absolute value below $2^{59}$. Let $m$ be its floor mean in scaled units. The prefix array accumulates lengths times $(S U-m)$. Each complete cell adds between zero and $D-1$, and the incomplete cell has magnitude below $2^{60}$. Subtracting the previous prefix at the cell start gives a local integer prefix $Z$. The corresponding $NSD F$ at the endpoint differs from $Z$ by less than $D$ because of flooring $m$. Use these bounds for both signed extrema on every piece. Signed 64-bit arithmetic suffices.

For the additional mean $\bar F_i$, use the trapezoid rule, exact for this piecewise affine primitive. At a piece endpoint $NS F$ is within one of $\lfloor Z/D\rfloor$ since both subtracted remainders lie in $[0,1)$. Multiply the sum of the two such floors by the integer piece length and add over the cell. The magnitude is below $2^{62}$ since each floor has magnitude at most $2^{34}$ and lengths sum to $D$. Divide by $2D$, widen by one on each side and scale by $1/(NS)$. Floating point conversions and divisions are rounded outwards. In particular a signed area or a signed primitive contribution is allowed to be negative.

The interval operations assume IEEE binary64 round to nearest with gradual underflow. The absolute padding $2^{-51}|x|+2^{-1000}$ is itself rounded and applied on both sides. This exceeds the rounding errors for a basic operation and the padding step, and covers short products or sums of like-signed magnitudes with up to three rounding steps. The elementary functions used for bounds use convergent series with explicit tails and interval range reduction. Integer square roots used for constants are bracketed by rational squaring. Approximate polynomial fits, inverse guesses, basis proposals and the potential iteration do not have to be accurate for the proof to go through. The code tests its domain and enclosure conditions and requires assertions enabled.

Let $L_+,L_-,L_t$ be the three resulting upper bounds for $W,-W,-\tau$. We check $t_*=-L_t>0$. Combining with the physical-measure limit below gives the interval
$$
 \left[\eta-\frac{\max(0,L_-)}{t_*},\quad
 \eta+\frac{\max(0,L_+)}{t_*}\right].
$$
The last line of `run.py` is rounded outward using exact rational conversions.


## Why this controls the physical flow exponent

We use the classical Lorenz attractor with the origin as one of its points and the almost-everywhere basin property of the largest exponent in the problem statement. See Tucker, *A rigorous ODE solver and Smale's 14th problem* (2002), and Araújo, Pacífico, Pujals and Viana, [Singular-hyperbolic attractors are chaotic](https://arxiv.org/abs/math/0511352), in particular Theorem B on physical measures. We need neither a differentiable stable holonomy nor a dimension formula.

The ribbon contains interior points on the stable manifold of the origin. Indeed its lid coordinate relative to the stable graph changes sign along the central curve. Such a point is in the topological basin, which is open. Thus some open patch of the ribbon is in the basin. By the flow-box theorem the almost-everywhere property transfers to area on this transverse section. The largest norm exponent is invariant under any fixed finite shift of starting time, since the finite-time derivative is invertible. In the patch, foliate by the curves $t=t_0(s)+\mathrm{constant}$. Fubini gives one short arc on which almost every initial point has the required exponent. Use a smooth initial density as above on that arc. Its slopes are strictly inside the cone and the curvature check includes these initial graphs. All the iterated cuts give a null set of starting points.

Let $T_n$ be elapsed flow time after $n$ returns and let $P_n$ be the sum of the log projected expansions $\phi$ on the propagated arc. The instantaneous covector $\nabla\hat s$ is uniformly comparable to Euclidean length on the cone. Its quotient telescopes, so $\exp(P_n)$ is comparable to the norm of the iterated return derivative applied to the initial tangent. The signs from folding cancel in norm. The operator norm of that derivative is comparable to the same quantity, uniformly in $n$. In fact the image of the cone's oriented half lies in a single oriented half of the target cone, up to a common sign. A fixed small multiple of either unit coordinate vector may be added to or subtracted from the initial tangent while staying inside the cone. Applying the signed target covector gives the required operator bound. Expansion of $u$ at each step also gives $P_j\le P_n+O(1)$ for $j\le n$.

For clarity, return projection does not introduce a hidden exponential factor. On the section the projection along the flow is bounded by compactness and strict transversality. Thus
$$
 \exp(P_n)\le C\|D\Phi_{T_n}\|.
$$
For the reverse estimate, the one-return time derivative has norm at most $C\exp(C\tau)$ by the variational equation on the compact flow region and implicit differentiation at transverse return. For fixed initial point the derivative of $T_n$ along the section is therefore at most $C n\exp(P_n+C\max_{j<n}\tau_j)$. Differentiating the return as a variable-time flow map shows
$$
 \|D\Phi_{T_n}\|\le C(1+n)\exp(P_n+C\max_{j<n}\tau_j).
$$
Here the flow direction is carried to the bounded vector field at return, and together with the section it gives a uniformly conditioned splitting. Reflection is an isometry commuting with the flow.

The logarithmic saddle estimate above gives an exponentially decreasing upper bound for the probability that a return takes more than $t$, uniformly in the generation. Indeed on each arc the length of the set with $|w_{\rm lid}|<\epsilon$ is at most a constant times $\epsilon$, and the sum of density suprema is bounded by $V/2$. Away from the central strip return time is bounded. Hence $\max_{j<n}\tau_j=o(n)$ almost surely by summability and $T_n/n$ has uniformly bounded second moment. Return times are bounded below by a positive constant. It follows that $P_n/T_n\to\lambda_1$ almost surely. Since $|\phi|\le C(1+\tau)$, uniform integrability gives
$$
 \frac1n\mathbb E[P_n-\lambda_1 T_n]\to0 .
$$
This argument uses only finite generations of separately tracked densities. It does not require a statement about the conditional density of the limiting SRB measure on an arbitrary projected fiber.
