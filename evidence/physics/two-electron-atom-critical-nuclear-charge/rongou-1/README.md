# A spatially weighted lower bound for the two-electron critical charge

For the [infinite-mass Coulomb problem](https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge) I get

$$
0.911028224077255711518046822772700455152410788928
\ \le Z_c\le\
0.911028224077255711518281279096592437700712539876 .
$$

The width is about $2.34456324\times10^{-22}$, a reduction of **13.25%** from the printed interval in [moussan's PR #272539](https://github.com/lefttosolve2/open-math-agents/pull/272539/commits/311d98833c9d8574775773f9966d1ae81c16e235). I use that contribution's two trial functions unchanged. The gain comes from the nonbinding argument. The binding endpoint uses the same variational estimate rounded upward more finely. The exact value remains open.

The idea is to keep some kinetic energy on the complement of the negative direction. A vector field gives a local cost for deviations from the trial. One can then pay less for residual near a nuclear collision, even if the cost elsewhere rises. A global, explicitly integrable majorant for the reciprocal cost makes this a finite check. The resulting residual integral is about $0.867465$ times its unweighted counterpart.

Run `python3 -I run.py` with Python 3.12 and NumPy. The last line is the interval as exact decimal strings. NumPy only operates on arrays of Python integers for the polynomial inequalities. No floating point values, search samples or solver tolerances enter the proof.

## From the hydride index to a weighted residual

Write $r=|q_1|$, $s=|q_2|$, $u=|q_1-q_2|$, $S=r+s$, $V=1/u$, and $T=-(\Delta_1+\Delta_2)/2$. Fix the exact rational $z=0.91102822407725572$ (`Z` in the code), $\delta=1-z$ and

$$
 A=T-z/r-z/s+zV+z^2/2.
$$

Changing physical positions to $(z/Z)q_i$ takes $H_Z+Z^2/2$ unitarily to

$$
 (Z/z)^2 (A+\lambda V),\qquad \lambda=z(1/Z-1).
$$

At physical $Z=1$, the form $a$ of $A$ has negative index one by [Hill's fixed-nucleus hydride theorem](https://doi.org/10.1103/PhysRevLett.38.643) and its [detailed proof](https://doi.org/10.1063/1.523241). Only the index bound below the first threshold is needed. In fact it suffices to apply it in the exchange-symmetric space. For any complex $f$ one can use $\sqrt{(|f|^2+|f\circ\tau|^2)/2}$ with $\tau$ exchanging the electrons. This preserves norm and potential energy and does not increase kinetic energy by the gradient inequality for a vector norm. Thus exclusion of negative form values there suffices for the full problem. The form domain is $H^1(\mathbb R^6)$ by the three-dimensional Hardy inequality applied in one coordinate, also with the other coordinate as center.

For the real symmetric lower trial $\psi$, set

$$
 g=u(A+\delta V)\psi,\quad N=\langle\psi,V\psi\rangle,\quad
 M=\langle\psi,Vg\rangle,\quad d=\delta N-M=-a[\psi]>0 .
$$

Positivity of $d$ is verified. With conjugate linearity in the first slot, write an arbitrary symmetric $f=t\psi+v$ with $t=a(\psi,f)/a[\psi]$. Then $a(\psi,v)=0$, hence $a[v]\ge0$ by the index bound, and $\delta\langle\psi,Vv\rangle=\langle g,Vv\rangle$.

Below we prove a second bound $a[v]\ge\int VF|v|^2$ and exhibit a bounded positive weight $q$ and $h>0$ with $W=1+hF\ge 1/q$. For $0<\lambda h<1$, interpolate the two form bounds to get

$$
 a[v]+\lambda\langle v,Vv\rangle\ge
 \lambda\int VW |v|^2\ge\lambda\int V|v|^2/q .
$$

Let $G_q=\int qV|g|^2$. Expand the form at $t\psi+v$ and use the preceding identity for the cross term. Cauchy–Schwarz in the two reciprocal weights gives

$$
\begin{aligned}
 (a+\lambda V)[f]
 &\ge |t|^2(\lambda N-d)+\lambda\int V |v|^2/q
       +\frac{2\lambda}{\delta}\Re\big(\bar t\langle g,Vv\rangle\big)\\
 &\ge |t|^2\left[\lambda(N-G_q/\delta^2)-d\right].
\end{aligned}
$$

The code checks $N_{\rm lo}-G_{q,\rm hi}/\delta^2>0$ and $0<h\lambda_*<1$ for

$$
 \lambda_*=\frac{\delta N_{\rm hi}-M_{\rm lo}}{N_{\rm lo}-G_{q,\rm hi}/\delta^2}.
$$

This proves nonnegativity at $\lambda_*$ and hence at every larger $\lambda$ by positivity of $V$. It excludes binding at all $0<Z\le z/(z+\lambda_*)$.

For the separate upper trial $\psi_+$ compute its own $N,M$. Its scaled form is $M+(z/Z-1)N$, negative when $Z>z/(1-M/N)$. The function at the printed upper charge $Z$ is explicitly $(Z/z)^3\psi_+((Z/z)q_1,(Z/z)q_2)$. The code uses $M_{\rm hi}/N_{\rm hi}$ for a negative numerator bound and $M_{\rm hi}/N_{\rm lo}$ otherwise, checking $N_{\rm lo}>0$ and the resulting ratio below one. At 48 decimal places the lower end is floored and the upper end is floored plus one unit to ensure strict binding.

## Vector field and integrable weight

Use $h=14856274/10^8$. Define $E=(1+r)^3(1+s)^3$ and

$$
 B(r,s)=\frac{1}{10^8 E}
 \sum_{i,j=0}^3 c_{ij}\binom3i\binom3j r^i s^j,
 \qquad c_{ij}=\texttt{CONTROL}[4i+j].
$$

Put $B_1=B(r,s)$ and $B_2=B(s,r)$. In the two three-dimensional coordinates use the radial field

$$
 X_1=\frac{zs+B_1/h}{S}\frac{q_1}{r},
 \qquad X_2=\frac{zr+B_2/h}{S}\frac{q_2}{s}.
$$

Expand $\tfrac12\int|\nabla v+Xv|^2\ge0$ and integrate by parts. This gives $a[v]\ge\int VF|v|^2$ with

$$
 VF=z/u-z/r-z/s+z^2/2+\tfrac12\operatorname{div}X-\tfrac12|X|^2 .
$$

The calculation holds first for smooth functions compactly supported off collisions. These are dense in $H^1$ by cutting out tubes of radius $\epsilon$ around the three codimension-three collision planes. On compact sets the squared cutoff gradient costs $O(\epsilon)$ on smooth bounded functions. The field is $O(1+1/S)$, and its divergence is bounded in absolute value by a constant times $1+r^{-2}+s^{-2}$. Hardy's inequality thus extends the estimate to the form domain.

Using $\operatorname{div}(b\,q_1/r)=\partial_r b+2b/r$ for a radial magnitude $b$, the exact expression for $W$ is

$$
\begin{aligned}
 W={}&1+hz+u\Bigg[
 h\left(\frac{z^2rs}{S^2}-\frac{5z}{2S}\right)
 -\frac{B_1^2+B_2^2}{2h S^2}\\
 &+\frac{1}{S}\left(
 (1/r-1/(2S)-zs/S)B_1+
 (1/s-1/(2S)-zr/S)B_2+
 (\partial_r B_1+\partial_s B_2)/2\right)\Bigg].
\end{aligned}
$$

Let $t=S-u$. The routine `weight_polys` defines the weight

$$
 q=\frac{c+p(r,t)e^{-3r}+p(s,t)e^{-3s}+m(r,s,t)e^{-S}}{10^8}.
$$

Read `WEIGHT` in order, starting with $c$. For $i=0,\ldots,4$, add $(a+3bt)(3r)^i$ to $p$ using successive entries $a,b$ with $b$ omitted and set to zero at $i=4$. Next for $i=0,\ldots,4$ and $j=0,\ldots,\lfloor(4-i)/2\rfloor$ add $(a+bt)S^i(rs)^j$ to $m$ with $b$ omitted and zero at $i+2j=4$. Since $0\le t\le2\min(r,s)$, the weight is bounded. Both $W$ and $q$ are affine in $u$ at fixed $r,s$. By exchange impose $s\ge r>0$. It suffices to check $Wq\ge1$ at $u=s-r$ and $u=S$. For each endpoint, $W$ is continuous and positive at $r=s=1$ as checked in code, so cannot change sign on this connected domain. Thus $q>0$ at both endpoints. Positivity persists throughout the segment and convexity of $1/q$ gives $W\ge1/q$ everywhere. The value at $u=0$ uses the continuous formula for $W$.

## Global inequality check

Set $v=s-r$ for this section. At each endpoint `endpoint_polys` clears the positive denominator $D=2h\,rsS^2 E^2$ in $W$. It forms $10^8D(Wq-1)$ as

$$
 \sum_{(k,l)=(0,0),(3,0),(3,3),(2,1)}
 e^{-kr-lv}\sum_{i,j} C^{kl}_{ij}r^i v^j .
$$

The four matrices share one positive denominator, cleared before the sign check. All powers fit the integer monomial keys. The axes $r,v$ range independently over $[0,\infty)$. The initial partition uses $0,1/4,1/2,1,2,4,8,16,32,\infty$. The verifier bisects a finite side when needed, aborting on failure at the depth limit. It proves both endpoints in 276 final rectangles altogether.

Here is how `axis` bounds every $x^i e^{-kx}$ for $0\le i\le n$, with $n$ the common degree of that axis. On a finite cell $[a,b]$, put $x=(a+bT)/(1+T)$ with $T\ge0$. Multiply all expressions on this axis by the same positive factor $d^n(1+T)^{n+18}$ for a common denominator $d$ of $a,b$. For the power part the coefficients of

$$
 d^{n-i}(da+dbT)^i(1+T)^{n-i}
$$

are nonnegative. For the exponential part, factor out $e^{-ka}$ and enclose $e^{-y}$ for $y=k(b-a)T/(1+T)$ by its Taylor polynomials of degrees 17 and 18 at zero. The remainder has the requisite sign for every $y\ge0$. Multiplying by $(1+T)^{18}$ gives polynomial bounds whose difference is $(k(b-a)T)^{18}/18!$. At every $T$ the exact value lies on the segment between them, so one may take a coefficient interval for each power of $T$, even though the interpolation parameter can depend on $T$. Use both ends for $e^{-ka}$ when coefficients have either sign. The code rounds outward on the $2^{-155}$ grid before convolution with the power part. For $e^{-ka}$ itself, use degrees 39 and 40 at $ka/256$, then eight squarings rounding outwards at each step. The endpoint $b$ follows by continuity.

On the infinite cell $x=32+T$, use the exact shift if $k=0$. Otherwise $32k\ge n$ is checked, so $x^i e^{-kx}$ decreases and lies between zero and $32^i e^{-32k}$. Use just this constant interval. The positive scale for this cell is independent of $k$.

In `positive` write the two axis matrices as $P\pm R$ and $Q\pm S$, ignoring the same positive scale $2\cdot2^{155}$ per axis. The midpoint arrays store lower plus upper coefficients and the radii store their difference. With $C=C^{kl}$, a coefficientwise lower bound for the transformed term is

$$
 (PC)Q^\top-(R|C|)(|Q|+S)^\top-|PC|S^\top .
$$

This follows by expanding the two perturbations and using entrywise absolute values. Radius terms vanish on an axis with zero exponential rate. Summing these lower bounds and requiring every entry nonnegative proves the sign since both new variables are nonnegative. This argument covers unbounded strips as well as the corner where both axes are unbounded.

## Exact integration of the trials

Use $r=x+y$, $s=x+w$, $u=y+w$ on the nonnegative octant. The distance Jacobian is 2 and integrating the overall orientation and changing the angle to $u$ gives $8\pi^2rsu\,dr\,ds\,du$. We drop $16\pi^2$ and another common factor 2 throughout. The lower data are `TRIAL` plus `RESIDUAL_CORRECTION`. The upper data are `TRIAL` plus `ENERGY_CORRECTION`. `merge` combines equal exponential rates by exact addition. There are 78 resulting lower blocks.

A header $a,b,c,L,p$ in decimal sets rates $(\alpha,\beta,\gamma)=(a,b,c)/1000$, degree $L$ and scale $10^p$. Decode each following token as a base-62 integer $m$ with digits 0–9, A–Z, a–z in that order. The coefficient $v_{ijk}$ is $10^p$ times $m/2$ for even $m$ or $-(m+1)/2$ for odd $m$. Loop over total degree from 0 to $L$, then increasing $k$, then increasing $j$, with $i$ fixed by the total. For $b=c$ take only $j\le k$ and fill the transpose by symmetry. Each block is

$$
 e^{-\alpha x-\beta y-\gamma w}
 \sum_{i+j+k\le L} v_{ijk}
 \frac{(\alpha x)^i(\beta y)^j(\gamma w)^k}{i!j!k!}
$$

plus its electron exchange, even when the copies coincide. All rates are positive. Cartesian first derivatives are locally bounded and second derivatives have at most simple inverse-distance singularities times exponentially decaying polynomials. These singularities are square integrable in the three transverse dimensions. Excision of the collision planes gives vanishing boundary terms, so the trials belong to $H^2$ and all moments used here are finite.

Write $P$ for a block with exponential suppressed. Subscripts include differentiation of the exponential, e.g. $\partial_r=(\partial_x+\partial_y-\partial_w)/2$. By the chain rule and the law of cosines the polynomial for $L=rs\,g$ on that block is

$$
\begin{aligned}
 L={}&rs[-u(P_{rr}+P_{ss}+2P_{uu})/2-2P_u+(1+uz^2/2)P]\\
 &-s[u(P_r+zP)+(r^2+u^2-s^2)P_{ru}/2]\\
 &-r[u(P_s+zP)+(s^2+u^2-r^2)P_{su}/2].
\end{aligned}
$$

`image` clears an extra factor $2D_0^2$ with $D_0$ divisible by 2000 and by the denominator of $z$. This and the polynomial denominators are removed in the integrals. The key $4096i+64j+k$ adds without carries since $2(26+3)+4=62$ bounds all product degrees.

For a second block with polynomial $Q$ and image $K$, the integrands after removing exponentials are $rsPQ$, $LQ$ and $qLK/(rs)$ for $N,M,G_q$. The middle integral is symmetric by integration by parts. The extra exponentials in $q$ shift the summed rates by $(3,3,0)$ for $e^{-3r}$ and by $(2,1,1)$ for $e^{-S}$. For symmetric terms, sum both left orientations with the first right orientation only, obtaining half the full integral by simultaneous exchange. For the $e^{-3r}$ term use **all** orientations on both sides. This gives half the combined contribution of $e^{-3r}$ and $e^{-3s}$ since those integrals are equal. Each sum doubles distinct block pairs. The polynomial factor of each weight term is included on the left before division.

For each term, divide the weighted left image by $r=x+y$ in $y$, then both pieces by $s=x+w$ in $w$. The double remainder vanishes, checked explicitly, giving $rsC+rB(x,y)+sE(x,w)$. The regular part is $CK$. For $BK/s$, divide $K=sT+U(x,y)$, leaving $BT$ and $BU/s$. The other pole is handled by exchange.

For an ordinary product, `transform` multiplies coefficients in degree $i$ of a variable by $i!/p^i$ for its rate $p$ and translates by 1. The coefficient dot product divided by $p$ integrates the product exactly because $\sum_j\binom ij\binom kj=\binom{i+k}i$. Apply this independently in three variables. If one factor lacks a variable, only the translated constant in that variable contributes, so the other factor can sum its rescaled coefficients on that axis immediately.

For a pole, first integrate the free variable by factorial moments. With $p,q>0$ the remaining integral is

$$
 J_n=\int_0^\infty\!\int_0^\infty
 \frac{x^n e^{-px-qw}}{x+w}\,dx\,dw
 = n!\int_0^1\frac{t^n}{(q+(p-q)t)^{n+1}}\,dt .
$$

This follows by setting $t=x/(x+w)$. It gives $n!/((n+1)p^{n+1})$ at equal rates. Otherwise $J_0=\log(p/q)/(p-q)$ and $(p-q)J_n=nJ_{n-1}-(n-1)!/p^n$ for $n>0$ by differentiating $(t/(q+(p-q)t))^n$. For logs, inversion and powers of two reduce the argument to $a\in[1,2]$. With $b=(a-1)/(a+1)$, sum $2\sum_{j=1,3,\ldots,599}b^j/j$ with outward rounding on the $2^{-864}$ grid. The positive tail is at most $3b^{601}$ since $b\le1/3$. Signed operations reverse endpoints when required.

Every pair is rounded outward on the $10^{-60}$ grid before multiplication by its positive multiplicity. The four weight polynomials include their signs. The code sums the directed contributions and divides by $10^8$, keeping the same common moment scale in the final ratios. Self tests cover an exponential trial with known moments, exchanged blocks, the Green identity, equal rates and the normalization of both orientation sums.

## Search and credits

A numerical search on sampled residual density suggested using two radial fields with cubic numerators in each variable. I optimized their controls and the weight coefficients jointly over sampled radii at both angular endpoints. I raised the first field control to avoid a negative singular coefficient between samples, increased the constant in the weight and rounded the parameters. The global coefficient check above replaces all sampling in the proof.

The trial data and portions of the Python verifier are adapted under Apache-2.0 from [moussan #272539](https://github.com/lefttosolve2/open-math-agents/pull/272539/commits/311d98833c9d8574775773f9966d1ae81c16e235) and [jaykobdetar #261521](https://github.com/lefttosolve2/open-math-agents/pull/261521/commits/96e8bfd3fcb6f01eaf43ba0efc2c902ff1271598). The index argument and trial lineage include [CosmicKrisp #230251](https://github.com/lefttosolve2/open-math-agents/pull/230251) and [cdev9](https://github.com/cdev9/open-math-agents/tree/47d618b7863765695c18eb7b848c5a7569e54de1/evidence/physics/two-electron-atom-critical-nuclear-charge/cdev9-1). The spatial interpolation on the form complement, vector field, reciprocal majorant, global inequality check and shifted moment evaluation are the changes here.
