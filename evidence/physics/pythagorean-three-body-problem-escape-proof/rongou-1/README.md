# Burrau's orbit between a box of escapes and a nearby collision

I get $\chi=1$ for the [stated orbit](https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof). The same proof puts **two bounds on the distance from the initial data to a collision**. It also gives a collision example among right triangles at rest with the same masses. The proof of the example is an existence test. Rounding its initial coordinate to a decimal and integrating need not give a collision.

## Results in the units of the question

Use the maximum absolute component of the changes in
$(q_1-q_3,q_3-q_2,\dot q_1-\dot q_3,\dot q_3-\dot q_2)$ as the norm on relative initial data. Thus we factor out common translations and boosts. Keep the masses and $G$ fixed.

* **Inner bound.** In the closed ball of radius $10^{-12}$ about $((0,4),(3,0),0,0)$, every solution is global and every pair distance stays above $1/3000$. On the forward branch, for some $61.3<T<61.4$ depending on the data, the distance from mass 3 to the centre of masses 4 and 5 exceeds $55/8+2(t-T)$ for $t\ge T$. The separation of masses 4 and 5 then lies in $(1/240,9/8)$. The ball is invariant under reversing all initial velocities, so the corresponding statements hold backwards too.
* **Outer bound.** Leave the initial data of the question unchanged except for lowering the first body to $(1,3-d)$. For some $d$ within $10^{-18}$ of $6.2644051252769\cdot10^{-8}$, masses 4 and 5 suffer a first binary collision at a time in $(59.481962297,59.481962298)$. The light body is separated from both. Consequently the infimum distance to data giving a forward collision lies in $[10^{-12},6.265\cdot10^{-8}]$. There is no claim that this particular collision is the nearest one.

Run `python -I run.py` with Python 3.12. Only the standard library is used. All tests are integer operations and remain active under `-O`. The last line is `{"interval": ["1", "1"]}`. The filed interval $[1/2,1]$ has positive width as required by `tools/physics_merge.py` and `tools/physics_record.py`. Either interval forces $\chi=1$ for this binary quantity. Only the inner bound is needed for the contract.

[Szebehely and Peters (1967)](https://adsabs.harvard.edu/pdf/1967AJ.....72..876S) describe the numerical escape. Several pending submissions here already propose $\chi=1$. In particular I use the single regularizing chart of [#217947](https://github.com/lefttosolve2/open-math-agents/pull/217947), also used with energy elimination in [#251533](https://github.com/lefttosolve2/open-math-agents/pull/251533). [#274744](https://github.com/lefttosolve2/open-math-agents/pull/274744) gives a $2^{-265}$ box in the equivalent relative norm and a very precise closest approach. [#285602](https://github.com/lefttosolve2/open-math-agents/pull/285602) transports signed sensitivities in physical time and estimates scattering data. I draw on their inverse-power residual, signed products and tidal estimates. Here every node of a regularized field carries both a central time polynomial and a polynomial linear in the initial error of a step. Short blocks keep the errors small while preserving a signed map of the original inputs. This enables the much larger box and the two-variable collision test.

## Regularized field

Identify plane vectors with complex numbers, using the real dot product. Let
$$
r=q_3-q_2=z^2,\quad R=q_1-(4q_2+5q_3)/9,\quad V=\dot R,\quad
\sigma=|z|^2,\quad dt/ds=\sigma,\quad p=z'.
$$
Dots denote physical time and primes denote $s$ derivatives. Write $H=|\dot r|^2/2-9/|r|$ and $F(x)=x/|x|^3$. Set
$$
A=F(R+5r/9),\quad B=F(R-4r/9),\quad f=3(B-A),\quad
g=-(16A+20B)/3.
$$
The arguments are $q_1-q_2,q_1-q_3$ respectively. Direct subtraction gives $\ddot r=-9 F(r)+f,\ \ddot R=g$. The graph in `make_graph` acts on the real and imaginary parts in the order $(z,p,H,R,V)$, with $H$ real. It implements
$$
z'=p,\quad p'=(Hz+\sigma\bar z f)/2,\quad
H'=2p\cdot(\bar z f),\quad R'=\sigma V,\quad V'=\sigma g.
$$
The field is smooth even at $z=0$ provided both exterior distances stay positive. Differentiating gives $(2|p|^2-H\sigma)'=0$. On physical data this constant is 9. Where $z\ne 0$, $\dot r=2p/\bar z$, so differentiation using the invariant recovers the Newtonian equation and the definition of $H$. This also gives the signed binary angular momentum $J=r\times\dot r=2z\times p$, where $x\times y=x_1y_2-x_2y_1$. The linear centre-of-mass motion reconstructs the absolute solution.

The reference state is $(\sqrt3,0,-3,(4/3,4),0)$ in these variables. For the escape calculation let $\epsilon=10^{-12}$. Changes in $r,\dot r$ have length at most $\sqrt2\epsilon$, and $R=(q_1-q_3)+4r/9$ and $V$ change by at most $13\epsilon/9$ per component. Use the square root with positive real part. Then
$$
|z-\sqrt3|\le\sqrt2\epsilon/\sqrt3,\qquad
|p|=|\bar z\dot r|/2<1.3\epsilon,\qquad
|H+3|\le\epsilon^2+3\sqrt2\epsilon/(3-\sqrt2\epsilon)<1.5\epsilon.
$$
Thus the radius $2\epsilon$ per real state component covers the whole input ball, including the downward rounding of $\sqrt3$ and $4/3$ by less than $2^{-132}$ each. The step proof may also enclose nonphysical states. Only trajectories satisfying the initial invariant are used for the conclusions.

## A certified flow step

Everything in this section is local to one step. In the formulas use real units. A stored integer $a$ represents $a/S$ where $S=2^{132}$, and $\eta=1/S$. Products and ratios have explicit rescalings. `//` and signed shifts round down, `up` rounds up and `isqrt` is the integer floor of the square root. The proposal in `step` has no role in validity beyond giving a positive dyadic length $h$. All bounds cover the closed interval $0\le\tau\le1$ with $s=s_0+h\tau$.

### The models

Take the incoming state as a centre $y$ plus $\xi$, with $|\xi_j|\le B_j$. Let $m=\sum B_j$. A scalar node $i$ has a polynomial
$$
P_i(\tau,\xi)=C_i(\tau)+L_i(\tau)\xi.
$$
`jets` starts the nine state components with $C(0)=y$, $L(0)=I$. For $k=0,\dots,N-1$, where $N=34$, it calculates coefficient $k$ of each field node and integrates that coefficient into the state by multiplying by $h/(k+1)$. The analogous linear calculation stops at $k=M-1$, $M=15$. Consequently the state degrees are $N,M$ and the operation node degrees are at most $N-1,M-1$. Each retained coefficient is rounded down once per operation with error at most $\eta$. The special inverse node is justified separately below.

Use the following bounds on coefficients and values.

* $A_i=\sum_k|C_{ik}|$.
* $W_{ik}\ge\sum_j|L_{ijk}|B_j$ rounds up and $T_i=\sum_k W_{ik}$. Thus $|L_i\xi|\le T_i$.
* $D_n(a,b)=\sum_{j+k\ge n}|a_j b_k|$ is `tail` in real units. This bounds all omitted product terms at once for $0\le\tau\le1$.

In `step_model` hypothesize whole-step state errors $|Y_i-P_i|\le R_i$ and propagate uniform errors $e_i$ for evaluating the field on $Y$. Start with $e_i=R_i$ on the state inputs. `defects` stores the part independent of the $R_i$. `enclosure` adds the dependent part. For addition and multiplication the combined effect of coefficient rounding at this node is at most $r_0=(N+Mm)\eta$.

* For a rational linear combination with coefficients $c_j$, use $r_0+\sum |c_j|e_j$.
* For a product of nodes $a,b$, the retained linear model omits the product of the two linear variations. Bounding this by $T_aT_b$ and expanding the errors gives
$$
\begin{aligned}
e_i \ \ge\ &r_0+D_N(C_a,C_b)+D_M(C_a,W_b)+D_M(C_b,W_a)+T_aT_b\\
&+(A_a+T_a+e_a)e_b+(A_b+T_b)e_a.
\end{aligned}
$$
Here and below the implementation rounds the displayed error budgets up.

### Inverse cube and its linear variation

At an inverse node let $q=C_a$ be the squared-distance model's centre, $q_0=q(0)>0$, $g=C_i$, and $F_0(x)=x^{-3/2}$. The centre lower bound test gives
$\ell=2q_0-A_a\ge q_0/2$, so $q\in[\ell,3q_0/2]$. The initial $g_0$ comes from `isqrt` with error at most $\eta$. For $1\le k<N$ the code solves for $g_k$ in the coefficient of $\tau^{k-1}$ of
$$
D=2qg'+3q'g,\qquad
D_{k-1}=2k q_0g_k+\sum_{j=1}^k(2k+j)q_jg_{k-j},
$$
where derivatives here are in $\tau$. Thus $|D_{k-1}|\le 2k q_0\eta$. For $k\ge N$, the sum of the absolute coefficients divided by $k$ is at most $3D_N(q,g)$. By $(q^{3/2}g)'=\sqrt q\,D/2$, integrating and dividing by $q^{3/2}$ gives
$$
|g-F_0(q)|\le c=
4(1+2N)\eta+6D_N(q,g)/q_0 .
$$
Indeed the initial factor is at most $2^{3/2}$ and the integral factor is at most $\sqrt{3q_0/2}/(2(q_0/2)^{3/2})<2/q_0$.

Write $U=L_a\xi$ and $Z=L_i\xi$. The linear recursion solves $2qZ+3gU=0$ through degree $M-1$. Its diagonal divisor is $2q_0$, so coefficient rounding leaves summed residual at most $2Mq_0m\eta$ before the high terms. Replacing $g$ by $F_0(q)$ gives
$$
|Z-F_0'(q)U|\le
\frac{2Mq_0m\eta+2D_M(q,W_i)+3D_M(g,W_a)+3cT_a}{2\ell}.
$$
The stored `c_err` and `l_err` sum to the defect. For the rest, set $l=\ell-T_a-e_a$. The code checks $l\ge q_0/2$ and $l>1/400$, hence both exterior distances exceed $1/20$. Let $G$ be the upward bound for $l^{-3/2}$. The mean value theorem for the error after $q+U$, and second-order Taylor estimation from $q$ to $q+U$, add at most
$$
G\left(\frac{3e_a}{2l}+\frac{15T_a^2}{8l^2}\right).
$$
These tests use the smooth regularized field even when the interior binary is allowed to collide.

### Closing the error bound

Let $j$ be the field node for state component $i$. The norm of the defect between $P_i'$ and $h$ times the actual field component on the proposed tube is at most
$$
d_i(R)=
\eta\left(\frac{N(N+1)}2+m\frac{M(M+1)}2\right)
+h\left(e_j+\sum_{k\ge N}|C_{jk}|+\sum_{k\ge M}W_{jk}\right).
$$
The first term covers differentiating the rounded integrated coefficients. The tails matter when the field reads a state node directly. The function `enclosure` returns outward bounds `need` for these numbers.

Acceptance requires $d_i(R)<R_i$ simultaneously in every component. The true local solution begins exactly on its model. Up to any first exit, integrating the defect gives $|Y_i-P_i|\le \tau d_i(R)<R_i$, excluding the exit. The field is smooth on a neighbourhood of this bounded tube by the exterior tests, so continuation gives the entire step. Thus `need` bounds the remainder at every time, including the endpoint. The iteration used to find $R$ need not converge in general. A failed test aborts certification.

`separated` evaluates each of the two centre components of $z$ by outward interval Horner on dyadic subintervals, bisecting if necessary. It deducts $T_i+d_i(R)$ from each absolute lower bound, clips at zero, squares and sums. For escape the resulting integer exceeds $\lfloor S^2/3000\rfloor$, so $|r|=|z|^2>1/3000$. For the collision family it proves positivity up to the start of the final test step. `clock` integrates the centre polynomial of the $\sigma$ node, allowing $N\eta$ for flooring its $N$ integrated terms. It adds the error in both directions using $T_\sigma+e_\sigma$ and multiplies by $h$. This encloses physical time without treating time as an input of future steps.

### Keeping the signed dependence

At a step boundary the new centre is $C(1)$, with deviation $L(1)\xi+\rho$ and $|\rho|\le d(R)$. For two successive blocks $(A,E)$ then $(B,F)$, compose their matrices and round down entrywise to $K$. If the original deviations have the already certified box $b$, the result has matrix $K$ and error bounded componentwise by
$$
F+|B|E+\eta\sum_j b_j.
$$
This is direct substitution. It holds for the true path, with no assumption of independence between errors. `act` uses absolute entries and rounds up. `extend` composes from the final end of the prefix, caching complete groups of 16. It recomputes a bound at each endpoint from the original inputs, using signed matrix products before taking absolute values. The returned `matrix` and `noise` bound the actual signed dependence and its additive remainder, which is also needed for the collision test.

## All subsequent physical times

`escape` stops at $s=89/2$. Write $X=|R|$ and $w=\dot X$. Using the terminal box, the code checks
$$
61.3<T<61.4,\qquad H(T)<-8.1,\qquad J(T)<-0.33,\qquad
X(T)>55/8,\qquad w(T)>2,\qquad
w(T)^2-\frac{24}{X(T)-5/8}>4.
$$
`product` expands the two factors about their centres with both linear errors and their product. The positive lower bound for $R\cdot V$ is divided by an upper bound for $X$. The last inequality uses a lower bound for $X$. The reference run takes 1,619 steps, puts $T$ in $[61.3488811465,61.3527852906]$ and gives $X(T)\ge6.9945$, $w(T)\ge2.8474$.

Continue while $H<-8$ and $w>2$. Then $\sigma<9/8$ and
$$
\sigma^2|\dot r|^2\le18\sigma-16\sigma^2\le81/16.
$$
The two arguments of $F$ and their joining segment stay at radius at least $X-5/8$. Hence
$\dot w\ge-|g|\ge-12/(X-5/8)^2$.
It follows that $w^2-24/(X-5/8)$ is nondecreasing, keeping $w$ strictly above 2.

The Euclidean operator norm of $DF(x)$ is $2/|x|^3$ by the radial and transverse eigenvalues. Thus $|f|\le6\sigma/(X-5/8)^3$. Since $\dot H=\dot r\cdot f$ and $\dot J=r\times f$, integrating with $dt\le dX/2$ and $D=X(T)-5/8>25/4$ gives
$$
|H-H(T)|\le\frac{6(9/4)}{4D^2}<0.1,\qquad
|J-J(T)|\le\frac{6(9/8)^2}{4D^2}<0.05 .
$$
This maintains the energy condition and gives $J<-0.28$. Now $18\sigma\ge J^2$ gives $\sigma>1/240$. Every pair stays separated, so accelerations are bounded and there is no finite-time obstruction to continuation. This proves the assertions about escape and boundedness, including at the exact data.

## A nearby right triangle with a first collision

Here the regularized flow is especially useful. The event has two conditions, $\Re z=\Im z=0$. We can solve for both an initial height and a time, working across $z=0$ in a smooth field. The numerical choices below came from tracking the signed angular momentum near a late minimum of $|r|$ and varying the height by a secant search. Their accuracy is tested by the proof.

With $\lfloor x\rfloor_S=\lfloor Sx\rfloor/S$, take
$$
\delta_*=\lfloor-62644051252769/10^{21}\rfloor_S,\quad
b_*=\lfloor10^{-17}\rfloor_S,\qquad
q_{1,y}(0)=3+\delta_*+b_*\lambda,\quad -1\le\lambda\le1 .
$$
Only input index 6 (zero based) varies. Indices 0 and 5 have one unit of uncertainty for $\sqrt3$ and $4/3$. Set
$$
s_*=\lfloor4155469416119678/10^{14}\rfloor_S,\quad h=2^{-20}.
$$
After 1,557 steps `integrate` reaches $s_*-h/2$, with all distances still positive for the whole family. Take one further step of length $h$ by `jets` and `step_model`. We still require both exterior distances above $1/20$ and validate the regularized solution on the full step. In this step we allow the interior separation to vanish. The clock is nondecreasing and the checked lower time at the left and upper time at the right put the entire step in the collision time interval stated above.

Let $K,E$ be the signed input matrix and additive error at the start of this last step. Put $\mu=2\tau-1$ and $x=(\lambda,\mu)\in[-1,1]^2$. For each of the two components $i=0,1$ of $z$ let $C_{ik},L_{ijk}$ refer to this step. Write the actual regularized position as $z(x)=Ax+e(x)$, with row
$$
A_{i,:}=(K_{i6} b_*, C_{i1}/2).
$$
Using $L(0)=I$ and the preceding error bounds, we have
$$
\begin{aligned}
|e_i(x)|\le\ &|C_{i0}+C_{i1}/2|+E_i+\eta(|K_{i0}|+|K_{i5}|)\\
&+\sum_{k\ge2}|C_{ik}|+\sum_j B_j\sum_{k\ge1}|L_{ijk}|+d_i(R),
\end{aligned}
$$
where $B$ is the incoming box at this step. This uses the signed dependence only in the constant-in-time part and charges all time-varying linear terms to the error. The code stores both slopes and the error bound in units $1/(2S^2)$.

For rows $(a,b),(c,d)$ and residual bounds $e_0,e_1$ in these common units, the two strict tests are
$$
30(|d|e_0+|b|e_1)<|ad-bc|,\qquad
10^5(|c|e_0+|a|e_1)<|ad-bc|.
$$
The determinant is nonzero. The continuous map $x\mapsto-A^{-1}e(x)$ therefore takes the square into itself, even into $|\lambda|<1/30$, $|\mu|<10^{-5}$. Continuity follows from ordinary smooth dependence for the regularized flow on the verified tube. Brouwer's fixed-point theorem gives a zero of $z$. In particular $d=-\delta_*-b_*\lambda$ has the stated accuracy, including grid rounding.

For that initial height take the **first** zero. It must lie in the final step. Up to it the physical clock is strictly increasing and we have the classical solution. The invariant forces $2|p|^2=9$ at the zero and $|r|\to0$ with both exterior distances positive. Thus it really is a binary collision in finite physical time. No continuation through a Newtonian collision is being assumed.

