# Eight vortices and the splitting of the 19 classes

**Proposed answer** $V_8=19$. There are 595,440 labeled configurations modulo translation, rotation and positive scale. Identifying reflections and relabelings gives the 19 rows of `PHYSICAL` in `run.py`. Normalize two ordered sites to 0 and 1. Each row lists the other six positions as real and imaginary parts with denominator $10^{40}$. Each such box of coordinate radius $10^{-23}$ contains exactly one normalized solution.

The checker prints the exact interval `[19,19]`. The project’s `tools/physics_merge.py` and `tools/physics_record.py` require strictly increasing endpoints for a recorded bound. Accordingly `claim.json` uses the integer enclosure `[18,19]` to record the upper bound. The proof below also establishes the matching lower bound.

The same computation gives information for **unequal** circulations. With $\Gamma_i$ within $1/60000$ of one, all 595,440 labeled solutions persist. For instance, seven identical circulations and one different one give at least 77 classes, and eight distinct ones give at least 307,800. For each multiplicity pattern these bounds are exact in some neighborhood of equal circulation. Only existence and separation of the stated branches are claimed on the explicit perturbation boxes. Section 6 gives the 22 counts.

## How this relates to the earlier proofs

[stalkermustang #222750](https://github.com/lefttosolve2/open-math-agents/pull/222750) and [ipt01titus #249465](https://github.com/lefttosolve2/open-math-agents/pull/249465) already propose the exact endpoint 19. My proof uses the **whole family of logarithmic weights** to prove finiteness and exhaustion together. This removes the need to assume isolation of a hypothetical extra solution or to classify all possible degenerations of a curve. The finite tests are new simultaneous projective equations, orbit certificates with 598 nonphysical seeds, and uniform neighborhoods for changes of circulation. The last calculation treats the circulations as physical parameters, distinct from the auxiliary complex weights in the proof of completeness.

I used Codex with gpt-6.3-astra, Python, NumPy, SciPy and mpmath. I used the following work and data.

* [magnusbjorklof #218342](https://github.com/lefttosolve2/open-math-agents/pull/218342) (`59524eb`) supplied physical starting points and the two limiting partitions used here. [Dirksen and Aref](https://backend.orbit.dtu.dk/ws/files/6247997/46B8Ed01.pdf) give background on the numerical catalogue.
* The degree argument, boundary charts, and seed data for the finite roots come from [#222750](https://github.com/lefttosolve2/open-math-agents/pull/222750) (`e8b87e1`). I read its three numerical arrays, identified orbits using interchange and conjugation, chose new anchors and refined the retained points at high precision. These data are adapted under Apache-2.0.
* The inner cubics come from [#249465](https://github.com/lefttosolve2/open-math-agents/pull/249465) (`7f9cf0e`). [zebramaster #284611](https://github.com/lefttosolve2/open-math-agents/pull/284611) (`52a1d1b`) found the useful split prime 773. [7fff-zip #294627](https://github.com/lefttosolve2/open-math-agents/pull/294627) also uses moment separation in a different orbit count. See the independent degree calculation in team note 2516310 and the physical audits in 2161812 and 2343655.

Run `python3 -I run.py` with NumPy, assertions on. The checker has no root search. It reads the fixed seeds, verifies local inequalities in integers, counts the degree combinatorially and verifies the boundary orders. The proofs connecting these checks are given below.

## 1. A way to exclude even nonisolated solutions

Let $V$ be the centered hyperplane of $\mathbb C^8$. Write $D(x)=\prod_{i<j}(x_i-x_j)$ and $B=x\cdot y$ (bilinear without conjugation). Use

$$U=\{([x],[y])\in\mathbf P(V)^2:D(x)D(y)B\ne0\}.$$

This is smooth, irreducible and of dimension 12. Let $W$ consist of two arrays of complex edge weights $a,b$ each with sum 28. The logarithmic forms on $U$ are

$$\omega_{a,b}=\sum_{i<j}a_{ij}\,d\log(x_i-x_j)+\sum_{i<j}b_{ij}\,d\log(y_i-y_j)-28\,d\log B.$$

Use symmetric edge subscripts. Write $f^a_i(x)=\sum_{j\ne i}a_{ij}/(x_i-x_j)$. A zero satisfies $f^a(x)=28y/B$, $f^b(y)=28x/B$ since the gradients are centered and the radial equations are automatic. The point of $W$ with all weights one is denoted $w_0$. At $w_0$ the physical points are precisely $[y]=[\bar x]$. Indeed choosing $y=\bar x$ gives the physical equation after complex conjugation, with positive multiplier $28/\sum|x_i|^2$.

### Generic count

In each projective factor divide the 28 differences by the difference on edge 07, omitting the resulting constant. Adjoin $B$ divided by the two normalizing differences. This is a closed embedding of $U$ into a 55-dimensional torus. The differences satisfy linear consistency relations, recover the centered representatives in these charts, and the last coordinate is the graph of a polynomial. All these coordinates are required to be nonzero.

By [June Huh, Theorem 1](https://arxiv.org/pdf/1207.0553), generic logarithmic differentials of torus coordinates have $\chi(U)$ simple zeros (dimension even). The generic count applies over complex coefficient space. Indeed the property of having the stated number of distinct zeros and no singular zero is constructible by [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K), using tuples of distinct points to express lower bounds. The sufficiently general integral exponents in the theorem are Zariski dense, so the property contains a dense open. Scaling coefficients to set the last one to $-28$ preserves it. The other 54 coefficients are free, with the two omitted weights recovered by summing to 28, so the property holds on a dense Zariski open of $W$.

### Why reaching the generic count suffices

The incidence variety
$$I=\{(z,w)\in U\times W:\omega_w(z)=0\}$$
is an affine bundle over $U$. In fact the available variations in the first 54 coefficients span the cotangent space at every point. Already the six free anchored coordinates on each factor are among the normalized differences up to sign and are nonzero. Thus the equations in the weights have constant rank 12 and can be solved locally for 12 coefficients. In particular $I$ is smooth and irreducible. Its projection to $W$ is dominant by the positive generic count.

We will exhibit the following points, counted with labels and **without** identifying the projective factors.

| Location | Count |
| --- | ---: |
| Near physical simple zeros at $w_0$ | 595,440 |
| Near other simple zeros at $w_0$ | 66,749,760 |
| In explicit charts tending to the boundary | 3,386,880 |
| Total | 70,732,080 |

The neighborhoods of the finite simple zeros can be arbitrarily small. The last line of contributions holds for **every sufficiently close generic weight** after deleting finitely many hyperplanes. All three contributions are disjoint and fill the generic count.

Suppose any additional zero $z$ existed at $w_0$. Give it a small neighborhood with closure in $U$ disjoint from all the chosen finite neighborhoods. The inverse image in $I$ of the allowed Zariski open of $W$ is nonempty and Zariski open, hence dense also in the ordinary topology of the smooth irreducible $I$. Thus $(z,w_0)$ is approached by points of $I$ at generic weights. These points eventually miss the boundary charts' escaping zeros as well, since those tend out of $U$. This exceeds the generic count. The argument works unchanged if $z$ lies on a positive-dimensional component. A count along just one parameter line would not by itself give this density argument.

## 2. Computing the degree

For a set partition $P$ of eight labels let $\mu(P)=\prod_{A\in P}(-1)^{|A|-1}(|A|-1)!$. Inclusion-exclusion of the equal-coordinate diagonals gives these weights. For example the signed sum over permutations with prescribed cycle blocks gives $\mu$, and summing over all permutations inside any nonsingleton collision block gives zero. With $M(P,Q)_{ij}=|P_i\cap Q_j|$ the formula is

$$\chi(U)=\sum_{P,Q}\mu(P)\mu(Q)(\operatorname{rank}M(P,Q)-1).$$

On the two block-constant spaces the pairing has matrix $M$. Centering removes one rank since the constant directions pair nondegenerately and split off. Project onto the first projective space. The condition $B\ne0$ gives an affine space of Euler characteristic one in the second factor except over the left radical, where the fiber is empty. Subtracting projectivized radical from projective space gives the centered rank. This also yields zero for empty cases. One can use compactly supported Euler characteristics for additivity, equal here to ordinary Euler characteristics on the smooth complex strata.

`degree` enumerates the 4,140 partitions by choosing the block of the least remaining label, using integer elimination for rank. Simultaneous permutation of the labels allows grouping the first partition by its 22 size patterns, keeping the full signed weights. The sum is 70,732,080.

## 3. Exhibiting enough escaping zeros

Choose representatives with $B=28$. The critical points are stationary points of

$$S=x\cdot y-\sum a_{ij}\log(x_i-x_j)-\sum b_{ij}\log(y_i-y_j)$$

on a slice for $(x,y)\mapsto(tx,y/t)$ in the two centered vector spaces, summing over unordered pairs. Here $B=28$ follows at stationarity by varying the scale of one factor alone. The action is locally invariant along the reciprocal scaling by the two weight sums, so stationarity on a transverse slice gives the full equations.

### Constructed charts

Take two rows of sizes 2 and 6, two columns of sizes 4 and 4, with one small-row label in each column. Fix as first column the one containing the smaller label of the small row. Let $A$ take row values $3/4,-1/4$ and $C$ column values $1/2,-1/2$. Set

$$x=A+h u,\qquad y=C/h+v,$$

where $u$ sums to zero within each row and $v$ sums to zero within each column. The difference of row means of $x$ is fixed to one. For $h\ne0$ these are coordinates on this slice with $h$ the reciprocal difference of column means of $y$. Since $A\cdot C=0$, in local logarithm branches

$$S=L(w)\log h+J(h,u,v,w),\qquad
 L(w)=\sum_{\text{different columns}} b_{ij}-\sum_{\text{same row}} a_{ij}.$$

Here $J$ is analytic up to $h=0$ whenever the inner sites in each block are distinct. The two sums defining $L$ have 16 terms each. Hence $L(w_0)=0$ and $L$ is nonconstant on $W$. We also use all exchanged charts with the roles of the factors and their weights reversed.

At $h=0,w=w_0$ the inner action, up to a constant, is

$$C\cdot u+A\cdot v-\sum_{\text{same row}}\log(u_i-u_j)-\sum_{\text{same column}}\log(v_i-v_j).$$

Each block thus needs the reciprocal forces to equal the prescribed loads on it. Below are explicit real solutions. Their centered Hessians are nonsingular even over $\mathbb C$, since on real centered vectors the quadratic form is the positive definite sum of squared differences divided by squared gaps.

### Inner points

* In the small row use $+1,-1$ in column order.
* In each column put 6 at the small-row label. Give the other three labels the roots of $c(t)=t^3+6t^2-36t-24$. The polynomial identity $2(t-6)c''+4c'+(t-6)c'=3c$ gives load $-1/4$ at its roots by the logarithmic derivative formula for the other two sites. Cancellation gives $3/4$ at 6.
* In the large row put the three roots of $P(t)=t^3-15t^2+D t-E$ in the first column and their negatives in the second, where
$$D=(45\pm15\sqrt{129})/4,\qquad E=9D-450.$$
With $Q(t)=-P(-t)$, the remainder of $P''Q+2P'Q'-P'Q$ modulo $P$ is
$$(54D-6E-2700)t^2+2D^2-2DE-60E=0.$$
Thus the roots have force $1/2$ from the other five sites. Sign reversal gives the other loads.

The sums in the respective blocks vanish. `boundary` uses sign changes in disjoint open unit intervals, checking signs of the two row cubics exactly in $\mathbb Q(\sqrt{129})$. The brackets also separate each triple from its negative. These explicit branches suffice regardless of any other inner solutions.

### Orders and persistence in the full weight space

Solve the twelve inner stationarity equations for $u,v$ near each such point by the implicit function theorem. Write $J_*(h,w)$ after this substitution. The remaining scalar equation is

$$L(w)+h\,\partial_h J_*(h,w)=0.$$

At $w_0$, $\partial_h J_*(0,w_0)=u\cdot v$ since each sum of first-order cross-block log terms cancels by the block means. For the second derivative write $H$ for the centered inner Hessian and $g$ for the inner differential of $u\cdot v$. Implicit differentiation gives

$$\partial_h^2 J_*(0,w_0)=
\sum_{\text{different rows}}(u_i-u_j)^2+
\sum_{\text{different columns}}(v_i-v_j)^2-g^T H^{-1}g.$$

Indeed the first two sums are the fixed-site second derivative (outer gaps have absolute value one) and the derivative of the inner solution is $-H^{-1}g$.

Order the six-row sites as the first triple followed by their matched negatives. For each sign of $D$ and each pair of column permutations the following check is exact.

1. Reduce in a splitting field at a prime above 773. The denominators of the defining monic equations are units there. The roots of $16D^2-360D-27000$ reduce to 84 and 325. For each residue the three row roots split distinctly in the prime field, as do the column roots. `boundary` verifies the lists. All required gaps remain units.
2. A relabeling allows the first triple to appear in the displayed residue order with the negatives matched. For the two column assignments the checker uses all $6^2$ ordered permutation pairs. In 60 of the resulting 72 cases $u\cdot v$ is nonzero modulo 773. In the other 12 the assignments coincide across opposite sites. Equality of the reduced ranks here implies equality of the actual corresponding column roots by distinct reduction. Therefore $u\cdot v=0$ exactly by pairing.
3. In the 12 cases compute the second derivative modulo 773. In each block use the basis $e_i-e_{\rm last}$, with Hessian entries from the weighted graph form above. Modular elimination succeeds with nonzero pivots, and the second derivative is nonzero in all 12 cases. This proves nonvanishing in characteristic zero.

Thus the scalar zero at $h=0$ has order one or two respectively. On a sufficiently small circle its number of zeros inside, counted with multiplicity, persists for all nearby $w$ by Rouché's theorem. Off $L(w)=0$ none lies at zero. For generic weights these are distinct simple points. To see the local correspondence, reciprocal scaling removes one direction, and the extra relative scale of representatives over a projective pair is fixed by $B=28$ with nonzero scale derivative. Eliminating that variable in $S$ gives the negative of the projective logarithmic form upon differentiation. Thus nondegeneracy passes to the slice, and then to the scalar equation by the nonsingular inner block. These points tend to $h=0$ as $w\to w_0$.

There are $2\binom82\binom63=1120$ choices including exchange. Their limiting projective pairs $([A],[C])$ are distinct and outside $U$. For one choice each of the 72 cases has $(3!)^2$ ways to assign the positive-load and negative-load row triples to labels. Distinct inner points use disjoint neighborhoods in the slice coordinates. The lower count of escaping zeros is consequently $1120\cdot36\cdot(60+2\cdot12)=3,386,880$. Only finitely many neighborhoods and hyperplane exclusions were used.

## 4. Finite roots in a paired projective chart

In each centered projective factor use the differences from site 0 divided by the difference from 0 to 7. In these coordinates $x_0=y_0=0$, $x_7=y_7=1$. At equal weights put $f_i(x)=\sum_{j\ne i}1/(x_i-x_j)$ and solve the twelve complex equations
$$G_i(x,y)=f_i(x)-f_0(x)-(f_7(x)-f_0(x))y_i=0,\qquad i=1,\ldots,6,$$
together with their exchanges. These imply the equations of Section 1. In fact the corresponding equations at 0 and 7 are identities. Centering gives $f(x)=p(y-\operatorname{mean} y)$ with $p=f_7-f_0$. Pairing with $x$ gives $pB=28$, using the centered pairing. Thus $B\ne0$ and the scalar is correct, also after exchange. The same argument works at weights $a,b$ using the edge forces since their totals are 28.

`unpack` reads coordinates of the first factor. On the physical list use the conjugate center for the second. Otherwise `verify_pair` chooses its center by taking the anchored force differences on the first, rounded to a fixed grid. This only proposes a point. Both factors are free variables of the test.

### Arithmetic bounds

All point coordinates, approximate forces, differentials and preconditioners are integers in units of $1/K$, $K=10^{56}$. The only floating operation needed is a proposed inverse, rounded to integers and made complex linear by copying the real block structure. Its quality is checked exactly. Matrices use Python integers, including NumPy object arrays. We use the real maximum norm on the 24 coordinates and its row-sum norm on matrices.

All center moduli are at most 4 and every pair gap in each factor exceeds $1/256$. Throughout the box of radius $r=10^{-23}$ the moduli are below 5 and the gaps exceed $1/260$.

* Flooring each component of a complex quotient costs less than $2/K$ in complex modulus. The reciprocal error is at most $2/K$ and the squared reciprocal error is below $1100/K$ including flooring. The site force has error at most $14/K$. Thus an entry of $G$ has error below $(28+4\cdot28+2)/K<200/K$.
* The force differential has off-diagonal entries $1/(x_i-x_j)^2$ and diagonal minus their row sum. An entry costs at most $7700/K$ in error. For a row of the differential of $G$ the two row differences, product with a site and extra diagonal term in the opposite factor cost less than $10^8/K$ in **total** real row error. For example each of the six complex first-factor entries costs at most $(2\cdot7700\cdot5+2)/K$, and the opposite entry at most $28/K$. Real row sums cost at most twice the complex absolute sums.
* Each site moves at most $2r$ in complex modulus. On a segment the changes of a reciprocal and its square are bounded by $4r\cdot260^2$ and $8r\cdot260^3$. Write $b=7\cdot260^2$, $c=7\cdot260^3$. A complex entry in the first-factor block changes by at most $(12\cdot8c+4b)r$, by differencing rows and allowing the change in the multiplier $y_i$. The opposite entry changes by at most $8br$. The real row norm change is therefore below $10^{12}r$.

Write $F,J$ for the integer approximations to $KG,KDG$ at the center and $M$ for the integer preconditioner. The code computes $Y=MF$ and $L=K^2 I-MJ$ and verifies, with $m=\|M\|_\infty$, $t=10^{-29}$,

$$2(\|Y\|_\infty+200m)<K^2t,\qquad
2(\|L\|_\infty+m(10^8+10^{12}Kr))<K^2.$$

So $z\mapsto z-(M/K)G(z)$ moves the center less than $t/2$ and has derivative norm less than $1/2$ throughout the box. It contracts into the box, $M$ and the true Jacobian are nonsingular, and the unique root is within $t$ of the center. In particular it persists under arbitrary small changes in $W$. On physical rows, conjugation with exchange preserves the box and equations, so uniqueness gives $y=\bar x$. On the other rows a center discrepancy $|y_i-\bar x_i|>4t$ rules this out.

## 5. Counting each root with its labels

For an anchored list $x$ put $u_i=8x_i-\sum_jx_j$, $A=\sum|u_i|^2$, $P=\sum u_i^2$. Use four real invariants of complex affine equivalence and relabeling,

$$\frac{\sum|u_i|^4}{A^2},\quad
\frac{\sum|u_i|^6}{A^3},\quad
\frac{|P|^2}{A^2},\quad
\frac{\operatorname{Im}(\bar P\sum|u_i|^2u_i^2)}{A^3}.$$

`invariant` floors each center value times $10^{14}$. Each resulting integer is within two of the scaled true value. Indeed each $u_i$ changes by at most $32t$, its modulus stays below 65 and $A\ge32$ by the anchor difference 8. For a numerator of degree $d$ use at most 64 terms and derivative bound $64d\cdot65^{d-1}\cdot32t$ along the segment, with $|A'|\le16\cdot65\cdot32t$. Each normalized value has modulus at most one by the triangle inequality. The total change is bounded by the numerator bound divided by $32^{d/2}$ plus $(d/2)|A'|/32$, below $10^{-14}$ for both degrees. `separate` requires a difference greater than four in some coordinate.

### Nonphysical

The four bits of each mask select some of $x,\bar x,y,\bar y$ as first factor of new solutions by conjugation and exchange. All remain nonphysical and the four invariants separate every selected first factor from every other one. Thus 598 seed boxes supply 1,671 different permutation orbits. To bound a stabilizer, any affine automorphism acts after centering by a scalar $\alpha$. It is determined by that scalar since all points are distinct. If $\sum u_i^k\ne0$ then $\alpha^k=1$. The checker detects nonvanishing using the center and error $8k\cdot65^{k-1}\cdot32t$, taking the gcd of the certified orders for $2\le k\le8$. This gives caps one on 1,640 orbits and two on 31. The labeled contribution is at least
$$1640\cdot8!+31\cdot8!/2=66,749,760.$$

### Physical

The first two invariants also survive reflection and distinguish all 19 rows. `symmetries` tries all ordered anchor images $i,j$ with and without conjugation $S$. For site $k$ a candidate image $l$ must satisfy at the centers
$$|x_i+(x_j-x_i)S(x_k)-x_l|\le64t.$$
An exact symmetry passes since the possible change is at most $(2+4\cdot5+2\cdot8+2)t$. Gaps give at most one image. Conversely, if a full permutation passes, its true residuals are below $128t$. Normalizing by $x_j-x_i$ and applying $S$ moves the permuted solution to within $260\cdot128t$ of the original one, hence within $r$ of the center. The other factor is its conjugate. Uniqueness proves the symmetry.

A row with $a$ rotations and $b$ reflections contributes $2\cdot8!/(a+b)$ labeled projective solutions by orbit-stabilizer, including both mirror images when distinct. The counts of rows for $(a,b)=(1,1),(1,0),(2,2),(4,4),(7,7),(8,8)$ are respectively $10,1,4,2,1,1$. Their sum with these multiplicities is 595,440. This completes the equality in Section 1 and gives the exact physical list.

## 6. Changing the circulations

Now change the physical circulations to $\Gamma_j=1+\lambda_j>0$ with the strengths attached to the sites. In the paired chart replace $f_i(x)$ by
$$f_{\Gamma,i}(x)=\sum_{j\ne i}\frac{\Gamma_j}{x_i-x_j}.$$
These are the physical equations on $y=\bar x$. In fact the centered form now uses $c_\Gamma=\sum\Gamma_i x_i/\sum\Gamma_i$ by weighted cancellation, and the multiplier is positive by
$$p\sum\Gamma_i|x_i-c_\Gamma|^2=\sum_{i<j}\Gamma_i\Gamma_j.$$

### Explicit continuation boxes

In each physical chart `TUBES` gives $1/\delta$ followed by twelve real coordinate radii in units $10^{-11}$, repeated on the other factor. Call this 24-vector of radii $w$. We allow $|\lambda_j|\le\delta$ independently. We use $\delta=1/60000$ for row 3 (one-based), $1/5000$ for the other 18 rows.

Let $h_i$ bound the complex modulus of the displacement at site $i$, using the rounded-up Euclidean length of each pair of radii, with both anchors fixed. The two factors have conjugate centers and identical radius lists. For an edge use a rounded-down center length $d$, and $q=h_i+h_j<d$. The full change of the force at site $i$ is bounded in modulus by $W_i$, and its remainder after subtracting all terms linear in either displacement or circulation change by $E_i$, where the sums run over incident edges,

$$W_i=\sum\frac{q/d+\delta}{d-q},\qquad
 E_i=\sum\frac{q^2/d^2+\delta q/d}{d-q}.$$

These follow by expanding $(1+\lambda_j)/(z+\Delta)$ with $|z|\ge d$ and $|\Delta|\le q$. Consequently the remainder for the $i$th equation, with $v$ the center in the other factor, is bounded by
$$N_i=E_i+|1-v_i|E_0+|v_i|E_7+h_i(W_0+W_7).$$
The last term pays for the product of the displaced multiplier and the changed force difference. Round these bounds up, using the same cost for real and imaginary parts and both factors.

At the center let $P$ approximate $K$ times the real derivative in the eight circulations. Each column uses just the reciprocal of the edge leading to that circulation, or zero for the same site. Its component error is below 200 by the same bounds as for $F$. `continuation` checks the following strict vector inequality with entrywise absolute values and $\mathbf1$ the all-ones vector of the appropriate length,

$$|Y|+|L|w+\delta |MP|\mathbf1+
 |M|\left(\lceil K N\rceil+(2000+10^8\max w)\mathbf1\right)<K^2 w.$$

Here $2000$ covers the center and all eight circulation columns, and $10^8\max w$ is the rounding error of the linear part. Therefore the holomorphic fixed point map $z\mapsto z-(M/K)G_\Gamma(z)$ takes the whole closed box strictly inside it.

For clarity, strict inclusion proves uniqueness and nonsingularity here. Join a constant map at the center to this map by convex interpolation. At any fixed point of any interpolated map, dilate the image slightly about that point, still inside the box by compactness. The dilated map has bounded iterates. Cauchy's estimate on a small polydisk about the fixed point bounds the derivatives of all its iterates there, so the spectral radius of the dilated derivative is at most one. Before dilation it is strictly less than one. Thus every fixed point is simple. Their number stays locally constant through the interpolation by the implicit function theorem and compactness, with none on the boundary. It begins at one. Since $M$ is invertible the solution is unique, and conjugation with exchange makes it physical.

All labeled solutions obtained this way remain distinct. If two continuation branches agreed modulo rotation and scaling, re-anchor them on the same two labels. Local uniqueness would make agreement open along the straight path from equal circulations. It is closed as well by continuity and distinctness of sites. Therefore agreement is exactly the agreement at the equal endpoint. This applies also after transporting labels and reflecting, whenever the strengths match at the endpoint, because matching persists along that path. In particular symmetry splitting is determined by the action on the original labels.

### Exhaustion sufficiently near equality

There can be no sequence of additional physical solutions as all circulations approach one. Normalize to weighted center zero and multiplier one. The weighted virial bounds all coordinates uniformly. Take a convergent subsequence. If a cluster of at least two sites tends to the same point, take the full set tending there and call its weighted center $c$. Multiply the physical force equations inside the cluster by $\Gamma_i(x_i-c)$ in the reciprocal form and sum. The bounded exterior forces and the right hand sides give terms tending to zero, but the internal sum is the sum of $\Gamma_i\Gamma_j$ over cluster pairs, tending to a positive integer. Thus the limit is collision-free. It is one of the certified labeled solutions after normalization, contradicting local uniqueness. This compactness argument supplies no numerical radius of exhaustion.

### Counts by multiplicity

Give sites with identical circulation the same color. For each of the 19 shapes, the distinct assignments of these colors up to its rotations and reflections count exactly the corresponding continuations up to physical equivalence. A symmetry fixes a coloring precisely when every cycle has constant color. `pattern_counts` assigns the cycles to colors with the specified remaining multiplicities and averages by the group order. Group elements with the same permutation are counted with their full multiplicity. This includes the reflection fixing the collinear set pointwise.

The middle column is exact sufficiently close to equality and a lower bound for $|\Gamma_i-1|\le1/60000$. The last is a lower bound for $|\Gamma_i-1|\le1/5000$ from the 18 rows other than row 3. The digits specify the sizes of the equal-strength groups. Colors of the same size with different strengths are still distinct.

| Multiplicities | All 19 branches | Other 18 branches |
| --- | ---: | ---: |
| 8 | 19 | 18 |
| 71 | 77 | 74 |
| 62 | 259 | 248 |
| 611 | 453 | 436 |
| 53 | 476 | 459 |
| 521 | 1345 | 1298 |
| 5111 | 2607 | 2517 |
| 44 | 606 | 582 |
| 431 | 2210 | 2133 |
| 422 | 3364 | 3245 |
| 4211 | 6519 | 6300 |
| 41111 | 12927 | 12501 |
| 332 | 4402 | 4252 |
| 3311 | 8634 | 8342 |
| 3221 | 13000 | 12566 |
| 32111 | 25794 | 24942 |
| 311111 | 51480 | 49800 |
| 2222 | 19587 | 18927 |
| 22211 | 38718 | 37440 |
| 221111 | 77154 | 74622 |
| 2111111 | 154080 | 149040 |
| 11111111 | 307800 | 297720 |
