# Global energy and stability of the Lennard–Jones octamer

For eight distinct points in three dimensions, with the uncut Lennard–Jones potential in reduced units, I obtain

$$E_8^*=-19.82148919215476063622914060124439904083\ldots$$

with the two exact endpoints in `claim.json` separated by $10^{-240}$. The argument below controls **every configuration in an energy sublevel**. It gives a lower bound on the energy of any competing stationary configuration and an energy barrier for leaving the vicinity of the minimizer.

Here are the precise statements. Distances between configurations use equilibrium units, so divide the original coordinates by $2^{1/6}$ first. Use the Frobenius distance $D$ minimized over translations, orthogonal transformations and permutations. Write $X_*$ for a minimizing configuration and $P$ for the rational reference given in `closure/slice.py` inside `run.py`.

1. The minimizer is unique up to the symmetries in $D$, with point group $C_s$. If $E(X)\le-19.821486$, then
   $$E(X)-E_8^*\ \ge\ \frac{35}{4}\,D(X,X_*)^2.$$
   The only stationary configurations at or below this level are copies of $X_*$. Every other stationary energy exceeds $E_8^*+0.00000319$.
2. At $D(X,P)=0.11$ one has $E(X)>E_8^*+0.026$. In particular every continuous path from a minimizer to any configuration with $D(X,P)\ge0.11$ reaches at least this energy. This bounds the cost of crossing a specific sphere. It does not locate a saddle or determine a minimax value.

The automated comparison tests the **energy enclosure**. The stability and uniqueness conclusions use the same numerical checks and the arguments below. They need mathematical review.

## 1. Provenance and execution

This code and proof adapt [#244105](https://github.com/lefttosolve2/open-math-agents/pull/244105) at `470ed7334489da0a3ca04a3888842d2dac10f329` and [#257145](https://github.com/lefttosolve2/open-math-agents/pull/257145) at `a0820bd795dd0dd5e6826a0cae8e5751cea47c15` under Apache License 2.0. The global trees, spectral relaxation, orbit reductions, seven-particle argument and alignment proof are due to that work. The 125-place reference and scale come from #257145. Sections 2–8 and 10 retain parts of the earlier exposition, with the hypotheses and estimates adapted here. The weighted Gram method builds on [X. Li](https://arxiv.org/abs/2611.37098). See also the graph approach for seven particles of [L. Shen](https://arxiv.org/abs/2611.09925). The original reference frame is based on Li's eight-particle local certificate.

The two earlier submissions already propose uniqueness and narrow enclosures. Simply inserting a higher energy threshold in their local argument leaves many boxes unresolved. This version uses a larger allowed Gram error, a different spectral shift, a quadratic bound using the sign of each change in squared distance over a much larger slice, and a small ball with stronger curvature. A dilation argument removes the scale stationarity hypothesis from the sublevel result. Desk notes 2567436, 2571616 and 2578983 motivated examining the extent of the local energy estimate.

Run `python3 -I run.py` with Python 3.12 and NumPy. The last stdout line is a JSON interval. No input files or network are used. The verifier unpacks the readable sources from `SOURCES` and certificate data from `DATA` into a fresh temporary directory, checking file hashes. In the driver, `verify` performs the local test, the seven-atom proof, then both eight-atom trees.

For reproducibility, the tree shapes are encoded as preorder pivot numbers and corrections to rounded midpoint cuts on a millionth grid. The reserved tree now has 15,771 initial leaves and 716 stored records, including subdivisions and additional witnesses near the new level. The other tree has 46,529 initial leaves and 64 stored records. Each record consists of 55 integers. For the other leaves NumPy proposes multipliers by a numerical search initialized using per-leaf hints. Failed proposals may be retried or split by the same orbit rule. The final trees are checked independently of all proposal decisions, including stored records. The exact pass checks coverage from the roots, both children of every split and every terminal inequality. It rejects leftover records and requires the full graph inventory. Rounding in a proposal can affect runtime, but cannot authorize an exclusion.

## 2. Setting and scale normalization

Write $X$ for a matrix of eight positions in equilibrium units. Put $q_{ij}=|X_i-X_j|^2$ and $\phi(q)=q^{-6}-2q^{-3}$. Then

$$
 E(X)=\sum_{i<j}\phi(q_{ij})=V(2^{1/6}X).
$$

The loss on each pair is $\ell(q)=(1-q^{-3})^2=\phi(q)+1$. Its sum over all pairs is $28+E$, and the sum on pairs incident to $i$ is $L_i$. We number pairs lexicographically with atoms 0 through 7. For a symmetric matrix, eigenvalues are in decreasing order and $x_+=\max(x,0)$.

**Existence.** For $N=1$ the minimum is attained. Inducting on $N$, for any nontrivial partition place minimizers for its parts far enough apart that all cross energies are negative. This gives strict binding. Take a minimizing sequence and a subsequence where every squared distance converges in $[0,\infty]$. No distance can tend to zero because all other pair energies are at least $-1$. Finite limiting distance is an equivalence relation. Several classes would contradict strict binding since cross terms would vanish. Thus after translation the sequence is bounded and a convergent subsequence gives a collision-free minimizer.

Set $T=19.821486$, $T_0=19.82148$ and $C=3.6839041681$. For any configuration $X$ put

$$
 A=\sum q_{ij}^{-6},\qquad B=\sum q_{ij}^{-3},\qquad
 s=(A/B)^{1/6},\qquad Y=sX.
$$

The scaled configuration minimizes over dilations. Its two sums are equal to $D_0=B^2/A=-E(Y)$, and

$$ E(X)-E(Y)=D_0(s^6-1)^2. $$

Call a configuration with equal sums normalized. Every stationary point is normalized by differentiating with respect to scale. It suffices for now to enclose all normalized configurations with $E\le -T$. We return to arbitrary $X$ in Section 9. The branch and bound in Sections 3–8 applies to any such normalized configuration.

## 3. Energy and incident budgets

The rational coordinates $P$ in `reference` have denominator $10^{125}$. With $\lambda$ given there, the checker tests $\lambda^{6}\le2<(\lambda+10^{-130})^6$ and evaluates the exact energy $V(\lambda P)$ of these rational conventional coordinates. This is below $-T$, so the sublevel contains a global minimizer.

For every configuration in this sublevel the total loss is at most $28-T<28-T_0$. Deleting any atom $i$ and using the seven-particle estimate of Section 10 gives

$$
 L_i=7+E-E_{-i}<7-T+16.50539<C.
$$

The code represents $C$ as $7+16.5053841681-T_0$. This is simply a rational identity. Only $E_7^*>-16.50539$ is needed. The slack in the comparison above is essential when changing $T$.

## 4. A compact domain

**Lemma 4.1.** In the normalized sublevel, every squared distance exceeds $0.699$. Call a pair *marked* when $q_{ij}>1.94$. There are at most ten marked pairs, of which at most four meet any one atom.

*Proof.* $\ell$ decreases on $(0,1]$ and increases on $[1,\infty)$. The exact inequalities
$\ell(0.699)>C$, $5\ell(1.94)>C$ and $11\ell(1.94)>28-T_0$ combine with the budgets in Section 3. ∎
*Checked by* `audit7.py` (`separation`, `degree`) and `glob6.graphs` (`allowed`).

**Lemma 4.2 (midpoint profile).** Let $p$ be the concave, nondecreasing, piecewise affine function
with knots $(2.83,0.693)$, $(3.15,0.806)$, $(3.80,0.910)$, initial slope $0.91$ and final slope
$0$. Then $\ell(x)+\ell(y)\ge p(x+y)$ for all $x,y>0$.

*Proof.* Raising an argument below $1$ up to $1$ lowers the left side and raises the right side,
so take $1\le x\le y$. $\ell$ is concave for $q^3\ge7/4$.
- *Knot tests.* At each knot $(m,c)$, check $\ell(x)+\ell(m-x)\ge c$ on $[1,m/2]$. At the first
  knot, also check $2(\ell(x)-0.91x)\ge c-0.91m$. Each test is a rational inequality, checked on
  1000 subintervals using monotonicity.
- Below the first knot, if both arguments are at most $2.83/2$, add the two separate first-line bounds. Otherwise fix $x$ and use concavity in $y$ from $2.83/2$ to $2.83-x$.
- Between knots $m,m'$, fix $x$. For $x\le m/2$ interpolate by concavity in $y$ between $m-x$ and $m'-x$. For $x\ge m/2$ interpolate from $y=x$ to $y=m'-x$. At the first of these endpoints the bound follows by concavity of $2\ell(x)$ between $m/2$ and $m'/2$.
- Beyond the last knot use monotonicity of the loss for arguments at least 1, reducing the sum of the two arguments to 3.80. ∎

*Checked by* `diameter6.profile`.

**Lemma 4.3 (diameter).** Throughout the normalized sublevel all $q_{ij}<7.6$.

*Proof.* Suppose $q_{12}\ge H=7.6$. Let $U$ be the loss of the 12 pairs joining the six other
atoms to atoms $1$ and $2$, and $V$ the loss of the 15 pairs among those six. The budgets give,
for every $r\in[0,1]$,

$$U+rV\le A+rL,\qquad A=2(C-\ell(H)),\qquad A+L=28-T_0-\ell(H).$$

Place the origin at the midpoint of atoms $1$ and $2$, and put $u_a=|x_a|^2$. Then
$q_{a1}+q_{a2}\ge H/2+2u_a$. Choose an active line $(s_a,b_a)$ of $p$ for each $a$. Lemma 4.2
and the identity

$$\sum_{a<b}s_as_bq_{ab}=W\sum_as_au_a-\Bigl|\sum_as_ax_a\Bigr|^2,\qquad W=\sum_a s_a,$$

give

$$U+rV\ge\sum_a\bigl(s_aH/2+b_a\bigr)+\sum_{a<b}\inf_{q>0}\bigl(w_{ab}q+r\ell(q)\bigr),\qquad w_{ab}=2s_as_b/W.$$

For $W=0$ put all the $w_{ab}$ equal to zero. For each of the 84 multisets of six lines, some $r\in\{0.03,0.05,0.07\}$ makes the right side
exceed $A+rL$. When $w=0$ the infimum is zero. Otherwise it is bracketed at the unique root of $wq^7+6r(q^3-1)$ in
$(0,1)$. ∎ *Checked by* `diameter6.cap`, called from `audit7.py`, which requires margin $>0$.

**Lemma 4.4 (edge caps).** For a marked pair $\{i,j\}$ let $k$ count the other atoms with exactly one marked spoke to $i,j$, and $d$ count those with two. Let $m$ count the marked pairs among the six remaining atoms. For each of the 98 admissible $(k,d,m)$ the check gives an integer $h_{k,d,m}\in[195,683]$ with $q_{ij}<h_{k,d,m}/100$.

*Proof.* Repeat Lemma 4.3 at the proposed cap. For choosing the line on two spoke arguments $x,y$ first raise each argument below 1 to 1. This only decreases their losses and increases every affine bound used, so the chosen line is safe on the original sum.

- With neither spoke marked use lines 0 and 1. The lower envelope of these two is checked on $[1,2.121]^2$ by adaptive rectangle subdivision in `short_profile`, bounding the loss at lower endpoints and the envelope at upper endpoints.
- With one marked spoke, the raised arguments sum to at least $1+1.94>2.83$. One of lines 1–3 is active.
- With both marked use the constant $2\ell(1.94)$.

A marked internal pair costs at least $w\cdot1.94+r\ell(1.94)$. Its surplus over the unrestricted infimum is nondecreasing in $w$, as the latter has a minimizing argument at most 1. The least surplus therefore occurs when the $m$ marked pairs have the smallest weights. Perform this ordering for the exact infima, then use lower bounds for the remaining unmarked terms. The code tries twelve rational values of $r$ for each line assignment. It verifies a positive margin with downward rounding at scale $10^9$. Bisection only selects the cap. The upper endpoint always passes every test. The tree allows a further $0.01$ of slack up to the diameter bound. ∎

## 5. Graph classes and the orbit split

By Lemma 4.1 the marked pairs of a normalized sublevel configuration form a graph on 8 vertices with maximum degree
$\le4$ and at most 10 edges. Up to isomorphism there are 1134 such graphs. By edge count they
number $1,1,2,5,11,23,52,103,188,310,438$. The routine `path_certificate.all_graphs` constructs all 12,346 types on eight vertices by canonical augmentation. Removing a vertex of minimum degree reverses an allowed augmentation, so every type occurs. Canonicalization only relabels the graph and uses identical adjacency rows after relabelling to identify types. Degree and neighbor colors restrict the search for canonical orders. Swaps of vertices with identical neighborhoods outside the pair preserve the graph. The filter in `glob6.graphs` uses the loss bounds. The checker compares the inventory with the trees including the reserved key.

Relabel the configuration to the representative. The root intervals are $[0.699,1.94]$ on unmarked pairs and $[1.94,\min(7.6,(h_{k,d,m}+1)/100)]$ on marked pairs.

The automorphism group of the graph preserves the root box, because the caps depend only on
$(k,d,m)$.

**Lemma 5.1 (orbit split).** Let $B$ be a box and $G$ a group of relabellings preserving $B$. Let
$e$ be a pair whose orbit $O=Ge$ carries a common interval $[l,h]$, with $l<m<h$, and let $F$ be
the stabiliser of $e$.
For an unmarked pivot, one child restricts only $e$ to $[l,m]$ and uses group $F$. The other restricts all of $O$ to $[m,h]$ and keeps $G$. For a marked pivot restrict all of $O$ to $[l,m]$ with $G$ or just $e$ to $[m,h]$ with $F$.

Each child is preserved by its group.

*Proof.* For an unmarked pivot, move the smallest value on $O$ to $e$. For a marked pivot, move
the largest. Relabelling preserves energy, the budgets and the box. ∎ *Checked by*
`orbit7.split`, which requires a common interval on the orbit.

Iterating from the root box with the full automorphism group gives a binary tree. Every normalized configuration in the sublevel
has a relabelling lying in some leaf box.

## 6. The exclusion inequality

Fix a leaf box $\prod[\underline q_{ij},\overline q_{ij}]$ and a test level $t\le T$. The
certificate supplies rational weights $d_i>0$, a rational hollow symmetric matrix $M$, a vector $u\in\mathbb Q^8$, a rational $\tau$ and rational $K>0$, $\beta\ge1$, $r_i\ge0$. Let $D$ in the matrix formulas denote $\operatorname{diag}(d)$, and let $Q$ denote the hollow squared distance matrix.

Put

$$a_i=d_i^2,\quad s=\sum a_i,\quad J=I-dd^{\mathsf T}/s,\quad G=-\tfrac12 JDQDJ,\quad G_0=-\tfrac12JDMDJ,\quad A=G-G_0 .$$

For a configuration, $G=(JDX)(JDX)^{\mathsf T}\succeq0$ has rank $\le3$, and $Ad=0$.

**Lemma 6.1.** $\sum_{i<j}a_ia_j(q_{ij}-M_{ij})^2=2\operatorname{tr}A^2+s\sum_iA_{ii}^2/a_i+(\operatorname{tr}A)^2$.

*Proof.* Since $J$ fixes $e_i/d_i-e_j/d_j$,
$q_{ij}-M_{ij}=A_{ii}/a_i+A_{jj}/a_j-2A_{ij}/(d_id_j)$. Square this and sum. The mixed terms cancel
because $Ad=0$. ∎

**Lemma 6.2 (rank-three relaxation).** Let $W=J\operatorname{diag}(u+\tau\mathbf 1)J$,
$B=G_0-W/2$ and $F_3(B)=\sum_{k\le3}\lambda_k(B)_+^2$. Then
$\sum a_ia_j(q_{ij}-M_{ij})^2\ge R:=R_0-2F_3(B)$, where
$R_0=2\operatorname{tr}(G_0^2-G_0W)-\sum_ia_iu_i^2/s-\tau^2$.

*Proof.* Bound the last two terms of Lemma 6.1 below by their tangents at $A_{ii}=a_iu_i/s$ and
$\operatorname{tr}A=\tau$. This leaves $R_0+2\operatorname{tr}G^2-4\operatorname{tr}(GB)$. Since
$G\succeq0$ has rank $\le3$, von Neumann's trace inequality gives
$\operatorname{tr}(GB)\le\sum_{k\le3}\gamma_k\lambda_k(B)$, where the $\gamma_k$ are the
eigenvalues of $G$. Finally $\min_{\gamma\ge0}(2\gamma^2-4\gamma\lambda)=-2\lambda_+^2$. ∎

**Proposition 6.3 (exclusion).** Let $\eta_{ij}=r_i+r_j$, and let $c_{ij}$ be a lower bound on
$[\underline q_{ij},\overline q_{ij}]$ for

$$\phi_{ij}(q)=(1+\eta_{ij})q^{-6}-(\beta+2\eta_{ij})q^{-3}+\eta_{ij}-Ka_ia_j(q-M_{ij})^2 .$$

If $(\beta-1)t-C\sum_ir_i+\sum_{i<j}c_{ij}+KR>0$, the box contains no normalized configuration with $E\le-T$.

*Proof.* For such a configuration, $E\le-T\le-t$ and $L_i<C$. By scale normalization,
$\sum_{i<j}[(1+\eta_{ij})q^{-6}-(\beta+2\eta_{ij})q^{-3}+\eta_{ij}]=(\beta-1)E+\sum_ir_iL_i$.
Hence

$$0\ge(\beta-1)(t+E)+\sum_ir_i(L_i-C)\ge(\beta-1)t-C\textstyle\sum r_i+\sum c_{ij}+K\sum a_ia_j(q_{ij}-M_{ij})^2,$$

and Lemma 6.2 bounds the last sum by $R$. ∎

**Exact comparison in `glob6.score`.** The weights are in twentieths and the other multipliers are in units of $10^{-5}$. Scalar bounds round down on the $10^{-9}$ grid. The sign of $q^8\phi_{ij}''(q)$ is controlled by a strictly decreasing polynomial $42A-12Bq^3-2K' q^8$ with positive $A,B,K'$ in the notation of the scaled scalar code. Thus any interior minimum lies in the convex portion. Endpoints suffice on the concave part except possibly at its junction with the convex part, which is covered by the tangent bound. If the derivative at the left is nonnegative, a derivative that first increases and then decreases allows no interior minimum. If convex up to the right with negative derivative there, use the right endpoint. Otherwise a Newton iterate proposes a tangent point. The code verifies convexity at the point and minimizes that tangent over the full interval as a bound for the convex portion, taking the minimum with both endpoint values. The fallback bounds the polynomial after clearing the positive denominator using rational Bernstein coefficients and subdivision.

For $F_3$, Jacobi iterations only propose upper bounds on the first three eigenvalues of an integer matrix. For each bound, fraction-free elimination on the shifted matrix counts eigenvalues above it by sign changes in leading minors starting with 1. Division remainders are checked. Zero pivots require a new proposal. The sum of squares of the nonnegative upper bounds gives the spectral estimate after undoing the common scale.

Use $t=T_0$ except on the reserved class `008030508cc4a872`, where $t=T$.

## 7. Localisation in the reserved class

In the reserved tree we must also handle configurations that remain possible at the new cutoff. Use the
reference $P$ from Section 3, in the graph order $(3,2,4,5,1,7,6,0)$, and put $Y=JDP$, $Z=YY^{\mathsf T}$,
$\alpha=1/50$ and $\delta=1/25$. The identity

$$2\operatorname{tr}G^2-4\operatorname{tr}(GB)=2\alpha\|G-Z\|_F^2-2\alpha\|Z\|_F^2+2(1-\alpha)\operatorname{tr}G^2-4\operatorname{tr}\bigl(G(B-\alpha Z)\bigr)$$

and the argument of Lemma 6.2 show the following. If $\|G-Z\|_F\ge\delta$, then $R$ may be
replaced in (6.3) by

$$R_{\rm far}=R_0+2\alpha(\delta^2-\|Z\|_F^2)-\tfrac{2}{1-\alpha}F_3(B-\alpha Z).$$

When the direct margin is nonpositive, `shift.Localizer` checks a positive margin using $R_{\rm far}$, verifies $Y^{\mathsf T}Y\succ (9/10)I_3$ by positive pivots, and requires $\min d_i\ge2/5$. For this second spectral estimate the shifted matrix is multiplied by $10^{12}$, rounded down entrywise and increased by $8I$. This dominates the scaled matrix in quadratic form since each entry error is below 1 and the matrix has size eight. The same eigenvalue checks then apply.

So any normalized sublevel configuration in such a box has $\|G-Z\|_F<1/25$.

## 8. From Gram error to alignment

**Lemma 8.1.** Let $m=\min d_i>0$, $Y=JDP$, $N=JDX$, $Y^{\mathsf T}Y\succeq LI$ and
$\|NN^{\mathsf T}-YY^{\mathsf T}\|_F<\varepsilon<L$. Then
$\min_{Q\in O(3),a}\|XQ+\mathbf 1a^{\mathsf T}-P\|_F^2<\varepsilon^2/(2m^2(L-\varepsilon))$.

*Proof.* Write $Y=US$ with $U^{\mathsf T}U=I$ and $S=(Y^{\mathsf T}Y)^{1/2}$. Choose $R\in O(3)$
with $H=U^{\mathsf T}NR\succeq0$, and put $B=NR-UH$, so that $U^{\mathsf T}B=0$. Then

$$\|NN^{\mathsf T}-YY^{\mathsf T}\|_F^2=\|H^2-S^2\|_F^2+2\|BH\|_F^2+\|B^{\mathsf T}B\|_F^2 .$$

With $h^2=L-\varepsilon$ we have $H,S\succeq hI$. Then
$\|H^2-S^2\|_F\ge2h\|H-S\|_F$, because $\langle H^2-S^2,H-S\rangle=\operatorname{tr}((H+S)(H-S)^2)$,
and $\|BH\|_F\ge h\|B\|_F$. So the left side is at least $2h^2\|NR-Y\|_F^2$. Finally
$JDA=D(A-\mathbf 1c(A))$ with $c(A)=\mathbf 1^{\mathsf T}D^2A/s$, and dividing by $m$ gives the
bound. ∎

Here $\varepsilon=1/25$, $L=9/10$ and $m\ge2/5$ give a squared error below $(2/25)^2$. Returning to the notation of Section 2, every normalized configuration $Y$ in the sublevel has $D(Y,P)<0.08$.

For any configuration choose a closest alignment to $P$. It exists since one can center the coordinates and optimize over a compact group and finitely many permutations. Write the aligned position as $P+V$. The first variations with respect to translations and rotations imply

$$ V\in\mathcal S=\{V:\mathbf1^{\mathsf T}V=0,\ P^{\mathsf T}V\text{ is symmetric}\}.$$

Indeed $\langle V,(P+V)\Omega\rangle=\langle V,P\Omega\rangle$ for skew $\Omega$. This is the fixed linear slice used below.

## 9. Energy away from the reference and local curvature

Two radii serve different purposes. The large ball is wide enough to include all alignments coming from the global certificate and yields an energy barrier. On the small ball a Hessian estimate gives strict convexity. Both are centered at the fixed rational $P$ of Section 3. In `closure/slice.py` the program verifies

$$\|\nabla E(P)\|<g=10^{-120}.$$

This is the full ambient gradient with pair force coefficient $f(q)=12(q^{-4}-q^{-7})$ multiplying the pair vector. Only exact rational arithmetic enters this test.

### 9.1. A quadratic estimate on radius 0.11

For $V\in\mathcal S$ with $\|V\|_F\le R_o=11/100$, the checked estimate is

$$
 E(P+V)\ge E(P)+\langle\nabla E(P),V\rangle+\frac{54}{25}\|V\|_F^2.
$$

**One pair.** Put $v=P_i-P_j$, $h=V_i-V_j$, $q=|v|^2$, $H=|h|^2$ and $t=2v\cdot h+H$. We have $H\le u=2R_o^2$. Take $w$ rounded up with $w^2>4qu$, so $-w\le t\le w+u$ and the checker ensures $q-w>0$. Bound the second divided difference separately on each half of this interval, obtaining $c_-,c_+$ with

$$
 \phi(q+t)-\phi(q)-\phi'(q)t\ \ge\ c_{\pm}t^2
$$

on the corresponding side of zero.

Here is the exact check in `secants`. The polynomial
$$1-2(q+t)^3-(\phi(q)+\phi'(q)t)(q+t)^6$$
has zero constant and linear terms. Divide by $t^2$ and denote the result by $N(t)$. For each endpoint $b=-w,w+u$ substitute $t=bx/(1+x)$ and multiply the numerator $N(t)$ and denominator $(q+t)^6$ by $(1+x)^6$. The denominator now has positive coefficients $\binom6i q^{6-i}(q+b)^i$. The smallest ratio of corresponding coefficients, rounded down at scale $10^{10}$, bounds the fraction below for all $x\ge0$. This covers the endpoint by continuity and the original inequality holds also at zero.

Choose $a=\min(c_-,c_+)-10^{-10}$. Take $b_*=c_-$ for $a\ge0$ and $b_*=c_+$ for $a<0$. Choose $k$ by rounding $ab_* /(b_*-a)$ upward. The routine checks $k\ge0$ and $k\ge a$. Then
$$
 c_{\pm}t^2\ \ge\ a(t-H)^2-kH^2 .
$$
Indeed the difference is $(c_{\pm}-a)t^2+2atH+(k-a)H^2$. For $at\ge0$ all terms are nonnegative. On the opposite half the symmetric two by two form is positive semidefinite by $(b_*-a)(k-a)\ge a^2$. This use of the sign of $t$ permits a smaller quartic penalty than always using the worse coefficient.

Subtract the linear term $2\phi'(q)v\cdot h$. The pair contributes at least

$$
 \phi'(q)|h|^2+4a(v\cdot h)^2-k|h|^4 .
$$

The checker rounds the slope down and the penalty up on the $10^{-10}$ grid.

**Sum over the 28 pairs.** Let $s_i=|V_i|^2$. The pair penalty is at most $2k(s_i+s_j)|V_i-V_j|^2$. Thus, for $V\ne0$, the total penalty is bounded above by a convex combination with weights $s_i/\|V\|_F^2$ of the eight quadratic forms
$$
 2 R_o^2\sum_{j\ne i}k_{ij}|V_i-V_j|^2.
$$

Subtract each of these forms in turn from the common sum of the positive and signed quadratic terms. All eight resulting forms are strictly above $(54/25)I$ on the slice, as verified by `barrier`. This proves the estimate, including $V=0$ by equality.

**Matrix tests.** Write $Z$ for the six rows representing infinitesimal translations and rotations at $P$. Then $\mathcal S=\ker Z$. For a desired lower bound $\mu$ on a symmetric matrix $M$ restricted to this slice, prove positivity of $M+100Z^{\mathsf T}Z-\mu I$ on the full space. Multiply by $10^{10}$, floor entrywise, then subtract $24I$. This is a lower matrix bound at that scale since the error has operator norm at most 24 by the Frobenius norm. Bareiss elimination checks positivity of every leading minor and exact divisibility at each step. This test applies also to Section 9.3.

### 9.2. Returning from normalized configurations

The rational checks imply $E_8^*>-T-0.0000032$ by the local lower bound in Section 9.4. To avoid any circularity, first apply the following argument to **a global minimizer only**, for which $D(Y,P)<0.08$ and $E(Y)\le E(P)$. Section 9.1 immediately gives $D(Y,P)\le g/(54/25)$, inside the convex ball. This suffices for the energy enclosure in Section 9.4. We can now use that enclosure for arbitrary points of the sublevel.

For $E(X)\le-T$, the normalized $Y=sX$ of Section 2 satisfies $D(Y,P)<0.08$ and $D_0=-E(Y)\ge T$. Thus
$$
 D_0(s^6-1)^2=E(X)-E(Y)<0.0000032.
$$
In particular $|s^6-1|<1/2000$, hence $|s-1|<1/2000$ and $|1/s-1|<1/1999$. After centering, $\|Y\|_F^2=\sum q_{ij}(Y)/8<28(7.6)/8<36$. Undoing the dilation about the centroid gives
$$D(X,P)<0.08+6/1999<0.11.$$
Write $d=D(X,P)$. Now
$$
 (54/25)d^2-gd\le E(X)-E(P)<0.0000032 .
$$
At $R=1/800$ the quadratic exceeds this threshold and is increasing thereafter. Therefore $d<R$ for **every** such $X$.

At $d=0.11$ the same quadratic exceeds 0.026. The distance to the orbit of $P$ is continuous as a distance to a fixed set. This proves the stated barrier for paths, since $E(P)\ge E_8^*$.

### 9.3. Curvature on radius 1/800

For $\|V\|_F\le R$, the pair displacement has norm at most $\sqrt2 R<d_1=0.0018$. With $v,q$ as before, write $w'$ for the displaced pair vector. Its squared length $q'$ lies in $q\pm\rho$ with $\rho=d_1(1+q)+d_1^2$, by $2\sqrt q\le1+q$. The pair Hessian on a difference of variations is
$$ f(q')I+j(q')w'{w'}^{\mathsf T},\qquad
 j(z)=24(7z^{-8}-4z^{-5}).$$
Lower bounds $l,c$ for $f,j$ follow by checking endpoints. The signs of their derivatives are the signs of $7-4z^3$ and $20z^3-56$ respectively, verified constant on each interval.

For $c\ge0$ use the matrix lower bound
$$
 (l-249c d_1^2)I+(249/250)c vv^{\mathsf T},
$$
from $(x+y)^2\ge(249/250)x^2-249y^2$. For $c<0$ use $(l+c\rho)I+c vv^{\mathsf T}$ since $\|w'{w'}^{\mathsf T}-vv^{\mathsf T}\|\le\rho$. Sum after pulling each form back by the difference of the two atom variations. The test in Section 9.1 proves $D^2E>(35/2)I$ on $\mathcal S$ throughout this ball.

### 9.4. Conclusions

A minimizer aligns into this ball by the first argument of Section 9.2. Taylor's formula with the gradient bound and curvature therefore gives
$$
 E(P)-g^2/35\ \le\ E_8^*\ \le\ V(\lambda P).
$$
The code evaluates both rational bounds and checks that they are strictly inside adjacent multiples of $10^{-240}$. This establishes the interval used in the rest of Section 9.2.

Strict convexity gives a unique minimizing representative in the slice ball, denoted $X_*$. Since its gradient vanishes, every other representative $P+V$ in the ball has energy at least $E_8^*+(35/4)\|P+V-X_*\|_F^2$. This implies the claimed estimate using the minimum distance over all symmetries. A stationary point there would also be stationary on the slice, forcing the same representative. The rational upper endpoint is strictly below $-T-0.00000319$. Thus all stationary configurations outside the minimizing orbit have energy strictly above $E_8^*+0.00000319$.

The exact reflection in the third coordinate combined with label swap $(4\ 5)(6\ 7)$ fixes $P$, preserves the slice and hence fixes $X_*$. The distance intervals preserve the marked graph in the small ball. Exhaustion of its $8!$ permutations leaves precisely the identity and this swap. The reference vectors from atom 0 to atoms 1, 2 and 7 form a triangular matrix with diagonal entries above $4/5$ and each vector has norm below 2. Their determinant changes by at most $(2+d_1)^3-8<(4/5)^3$ by multilinearity. Thus the configuration retains full affine span, so the group action on labels is faithful. This proves the point group assertion.

## 10. The seven-particle estimate used in Section 3

For completeness, `seven/check7.py` uses a separate tree to prove $E_7^*>-16.50539$. If the contrary holds there is a normalized minimizing configuration by Section 2, with total loss at most $C_7=21-16.50539$. This also bounds each incident loss. Since $\ell(0.68)>C_7$ and $6\ell(1.97)>C_7$, squared distances exceed $0.68$ and there are at most five pairs above $1.97$. The midpoint calculation with five other vertices, $r=1$ and all 56 line multisets gives diameter squared below $4.23$. The checker regenerates all 40 possible graph classes, uses the orbit split of Section 5 and tests every one of the 391 leaves by the exclusion inequality in Section 6 with the seven-atom parameters. Each margin is strictly positive. This contradicts the assumed minimizer.

The search and proof adaptation used Codex (`gpt-6.3-astra`), Python and NumPy. Floating-point trials selected the radii, matrix bounds and candidate records. The checker verifies those choices with integer and rational comparisons.
