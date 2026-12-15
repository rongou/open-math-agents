# Monostable solids, thirteen-face exclusions and the cost of cyclic symmetry

For the [unrestricted homogeneous problem](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron) my claim is
$$
  13 \le F_{\min}\le 14 .
$$
I retain both endpoints of [#273321](https://github.com/lefttosolve2/open-math-agents/pull/273321) and [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308). Whether thirteen faces suffice remains open. The lower proof tests all possible rooted blocking relations on twelve faces, a cover independent of the combinatorial type of the boundary. Padding covers every smaller solid. The upper proof checks [Reshetov's 2014 example](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces) from its fourteen planes.

## Results added here

* **Thirteen faces.** Of the 394 remaining rooted trees in #287308, this rules out a further **263**, leaving **131 out of 12,486**. The number of remaining choices of a tree together with an opposite face falls from 2,303 to 610. These are necessary conditions only. A single solid can have several blocking trees.
* **Fourfold rotation.** A rational example has **257 faces**, 509 vertices and exactly one stable face. It gives $F_4\le257$ for the minimum under this symmetry. There is no claim of sharpness.
* **Large rotation orders.** For symmetry of order $n$ the minimum is
$$
 F_n=\frac{24}{\pi^2}n^3+\Theta(n^{5/2}\log n)
$$
with a positive correction. The two-sided order of the difference strengthens the leading equivalent in #287308. This part is an analytic argument for review.

Run `python3 -I run.py` with standard Python 3.12. It checks the unrestricted interval, the additional tree exclusions and the fourfold witness. The final line gives only the interval for $F_{\min}$. All geometric acceptance tests use integers and rational inequalities. Any floating-point suggestions for tangent indices in the inherited code are validated before use. The construction search needs no replay.

[Thirteen faces](#testing-an-additional-face) · [Fourfold example](#a-quarter-turn-example) · [Asymptotic proof](#a-second-term-for-cyclic-symmetry) · [Earlier certificates and provenance](#unrestricted-certificate-and-attribution) · [Numerical records](#record-map-for-this-replay)

## Testing an additional face

Translate the uniform volume centroid to zero. Write a plane as $a_i\cdot X\le1$. Its perpendicular foot is $a_i/|a_i|^2$. Every nonstable face has at least one strictly violated inequality at that foot, by nondegeneracy. Pick the corresponding label as parent. Strictly increasing norms toward the parent give a rooted tree with the stable face at the root. Normalize its normal $e$ to unit length. A **mark** is any label with $-e\cdot a_i\ge1/3$. At least one exists since the polar hull contains $-e/3$ by the divergence identities below. The cosine product bound forces its depth $d$ to be at least four.

On a path to a mark denote the polar vertices by $a_0=e,a_1,\ldots,a_d$. At depth $k$ put
$$
 r_k=|a_k|,\qquad z_k=e\cdot a_k,\qquad t_k=z_k/r_k .
$$
We have $1/3\le r_k\le1$ and $z_1>r_1^2\ge1/9$. The tests of #273321 enclose $a_k$ by a box in its angle and length. Each row proves an implication. Given lower bounds on earlier $z_i$ (mode zero) or $t_i$ (other modes, using $z_1$ at the first step), the current value **exceeds** the indicated cutoff. Indeed the row rules out the whole region at or below that cutoff. Its proof uses a necessary reach test for the mark, the blocker inequalities on the path, and constraints on projections and second moments imposed by the rest of the body. Details are in the [path calculations](#bounds-along-a-path) and [angular tests](#angular-thresholds-and-branches) below.

### Checking larger profiles on the same subdivisions

For a prescribed path down to $k$, describe an off-path label by $(i,j)$ if it leaves the path at level $i$ and then takes $j>0$ edges. This includes descendants of the last path vertex. The projection estimates use the pair, and the multiplicity matters. Duplicating even a short branch can change the top three bounds on a ray or the maximum attainable by all but two selected labels. A comparison with twelve-label profiles alone can therefore fail.

The table `EXTRA` contains 386 new **thirteen-label** profiles. Each key identifies a row of the existing box traversal by mode, the original height parameter, $k$ and the cutoff at level two in units $2^{-22}$. Each entry gives a maximum marked depth $D$ and all off-path occurrences. The verifier adds exactly one path vertex for each level $0$ through $k$. The result need not encode a unique tree. It suffices that every application uses a valid covering profile. A reach test for $D$ is valid for every $k\le d\le D$, by adjoining zero turns. The height parameter in the row selects which probes to try and imposes no extra height restriction on the new tree.

For a compact, stand-alone verifier, `ADDED` stores only numerical choices. It is a Base85-encoded XZ stream whose decoded length is 3,276 bytes. Each of the 41 blocks starts with five bytes giving mode, $m$, $k$, the cutoff in whole percent and the number of profiles. Multiply the percent by $2^{22}/100$ and round down to recover the key. Each profile has one byte for $D$ and $12-k$ bytes for the tags, each byte $16i+j$. All tags have $0\le i\le k$ and $1\le j\le12-i$. The program rejects malformed lengths, duplicate keys and unused blocks. The original 57-record stream is separate and unchanged.

For each row I send the added profiles through the same complete subdivision as the original ones. All tests take the actual list of occurrences. A profile may disappear only by its own reach bound, a path infeasibility, an opposite-projection inequality or a section-moment inequality. If the original list runs out inside a box, the extra profiles may still be live. The new function `terminal` then uses the finest prefix bounds, the positive-side witnesses where available, both families of cap probes and the five two-label probes on what remains. These tests can reject different profiles. **Any survivor at this point aborts the proof.** The code also rejects unread traversal data and unresolved boxes at the subdivision limit. None of the new cases is accepted on the strength of the smaller list vanishing.

To find useful profiles I took the remaining marked paths, grouped their tag multisets by crossing level and tried them against several rows. I varied the permitted reach, dropped unsuccessful proposals and removed redundant tests. I then removed entries one at a time whenever the same exclusions still followed from the remaining entries. The stored table is rechecked from the start. The [three-place comparison](#reusing-paths-with-one-extra-label) applies to the resulting profiles just as to the original ones. It uses one slot for each of at most three simultaneous projection extrema and preserves the fixed assignment needed in the two-label integral. No geometric inference relies on the search for the table.

### Coupling axial and angular cutoffs

Instead of committing the entire path to one mode, `coupled_routes` propagates both kinds of bound. Start with $z_1\ge1/9$, $t_1\ge1/3$. At step $k$, use every verified implication whose earlier hypotheses are met and whose profile covers this path. Keep the strongest cutoff of each kind, or $-1$ if none applies. A cutoff of one is impossible since the implication is strict. At the mark a nonnegative cutoff of either kind is impossible.

If either bound is nonnegative, so are both coordinates and $t_k\ge z_k$. Let $Z,T$ be the two current bounds. To sharpen them use the prefix and suffix together. For $t_k\in[l,u]\subset[0,1]$ the cosine product bounds give
$$
 r_k\le T_k(u)\le R,\qquad 1/3\le r_k T_{d-k+1}(-t_k)\le r_k P,
$$
where $P$ is an upper bound for $T_{d-k+1}(-l)$. Here $T_j(x)=\cos^j(\arccos(x)/j)$ for $j\ge2$ and $T_1(x)=\max(0,x)$. A bin requires $uR\ge Z$ and $3RP\ge1$. Scan closed bins of width at most $1/2048$ from $\max(Z,T)$ to one. If there is a first passing bin, **every** remaining cosine is at least its $l$. Since $T_{d-k+1}(-t)$ decreases, its $P$ also applies to all later bins. Consequently $t_k\ge l$ and $z_k\ge l/(3P)$. If no bin passes, the proposed mark is excluded.

The implementation takes upper tangents as in the path verifier, clamps these upper estimates at one and rounds new lower bounds down in units $2^{-22}$. It keeps both bounds for all subsequent rows. With neither cutoff it simply continues with $-1$. Induction along the path proves validity, even if some levels admit no useful test. Only the original 394 trees and their still possible marks enter this step. A tree disappears only when **all** its marks have been ruled out. After the direct test below the final indices are printed in the original zero-based recursive order to make further work reproducible.

### Direct test of shallow marks

I tested thirteen further choices of a marked face at depth four. The entries of `FOURTH` are the zero-based tree index and the label of the proposed mark in the recursive parent list. For each, the verifier recovers the marked path and checks its depth. Take $k=2$ and cutoffs $(1,\lfloor S/10\rfloor/S,1)$ with $S=2^{22}$. Every such path has $z_1>1/9$ and $z_2\le1$, so this single implication suffices. The mark has exactly two more steps to make after the anchor.

The function `depth_four` starts from the entire angle interval $[0,\pi]$ and radius $[\lfloor S/3\rfloor/S,1]$. It checks the reach inequality and uses the prefix, projection and two-label section tests directly. The fixed selector arguments 8 and 16 in `check_code` select the list of tilts and a fan with parameter 23. They impose no geometric restrictions. If any profiles remain it bisects into two closed boxes and requires both checks. Failure at subdivision depth 14 would stop the computation. This part needs no stored subdivision choices.

The 386 extra profiles and coupled cutoffs leave 135 trees with 623 possible pairs of tree and mark. The direct test removes 13 more marks, including the last mark in each of trees 4309, 8237, 8962 and 11249. This leaves 131 trees and 610 pairs. In all, 12,355 trees on thirteen labels are excluded.

## A quarter-turn example

`QUARTER` lists integer vectors $a$ for planes $a\cdot X\le H$, $H=10^{10}$. Keep the first vector once. Include each of the other 64 with its rotations by $90,180,270$ degrees about the vertical axis. The origin satisfies all inequalities strictly. The top plane and a nonaxial orbit with negative vertical component bound the height since the four horizontal components sum to zero. That same orbit bounds the two independent horizontal coordinates in the resulting slab. The constraints thus define a bounded convex solid.

In each representative plane eliminate the coordinate of largest absolute coefficient. The other two coordinates give a bijective affine chart. Clip the square $[-4,4]^2$ by every half-plane in this chart. A vertex is represented by $(x,y,w)$ with $w>0$, meaning $(x/w,y/w)$. Slacks are homogeneous linear expressions after clearing the pivot with its sign. For two endpoints of opposite strict signs the sum of their homogeneous vectors weighted by the absolute slack at the **other** endpoint gives the intersection. Endpoints on the line are kept directly. The final polygon has positive area and is strictly inside the square. By convexity a point of the plane section outside the square would force contact with its boundary. Thus the full polygon has been recovered. The program checks the resulting vertex hull, positivity of the triangles and distinctness of all 257 planes.

Rotate the vertices to obtain the complete set. For the volume computation each oriented triangle with vertices $b,c,d$ cones to the origin with weight $\det(b,c,d)>0$, six times its tetrahedral volume. Its center has height $(b_z+c_z+d_z)/4$. The weighted average, including the four copies for every nonroot face, is the exact centroid height. The other coordinates vanish by rotation. The program checks $|G_z|<10^{-8}$ but uses the full fraction.

Write $h_a=H-a\cdot G>0$. The foot from $G$ is $G+h_a a/|a|^2$. At the top plane every other $b$ satisfies $h_a(a\cdot b)<h_b|a|^2$. For every other representative the checker finds $b$ with
$$
 h_a(a\cdot b)>(1+3/10^6)h_b|a|^2 .
$$
Rotating gives strict exclusion of every other foot and proves nondegeneracy. The margin refers to this dimensionless test only.

For discovery I used the secant-distance idea of the threefold construction in #287308. I searched numerically over trees and normal angles, integrating the axial moment on clipped polygons. A moving plane with unit normal $v$ and distance $d$ contributes $\int_{\rm face} z(\delta d-X\cdot\delta v)\,dA$ to the first variation. I propagated the distance derivatives up the tree, moved subtrees, fitted the common strict factor for zero axial moment and rounded scaled polar normals. This exploratory work used C++, NumPy and SciPy. The verified example depends only on its integers.

## A second term for cyclic symmetry

Let $F_n$ be the least face count with a rotational symmetry of order $n$ (the order can divide a larger one). I obtain, for absolute $0<c<C$ and all sufficiently large $n$,
$$
 c\,n^{5/2}\log n
 \ \le\ F_n-\frac{24}{\pi^2}n^3
 \ \le\ C\,n^{5/2}\log n .
$$
In particular the correction is positive and has the displayed order. No limiting coefficient is claimed. I build on the meridian and extra-plane construction in [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), which proposes the leading equivalent. The lower estimate below uses disjoint portions of blocker paths to account for the leading term. The remaining labels have to reach directions in the gaps at a range of scales. For the upper estimate I use a branching family of planes to cover these same scales.

### The meridian and the cost of a path

The following proof uses radians. Normalize the volume centroid to zero by translation. Write a genuine face as $v\cdot X\le d$ with unit outward $v$ and $d>0$. A nonstable face has a blocker, a second inequality strictly violated at $dv$. Its distance is strictly less. Fix one such parent per nonstable orbit, transporting by rotation. The unique stable face is invariant and its outward normal gives the north pole. It is the only axial face since any axial face contains the axial foot in its relative interior by averaging the orbit of a relative interior point. Write $1+nm$ for the face count. The $m$ nonroot orbit labels together with the root form a rooted tree. Along each edge going away from the root the log distance increases by at least
$$
 \log\sec\gamma\ \ge\ \tfrac12\gamma^2,
$$
where $\gamma<\pi/2$ is the spherical distance of the two selected normals. In particular this also holds for their quotient distance, the minimum spherical distance after rotating one of the normals by multiples of $2\pi/n$.

Intersect all rotations of the solid about the axis. Its radial function $R(t)$ at colatitude $t$ satisfies
$$
 \frac1{R(t)}=\max_i\frac{\cos(t-\alpha_i)}{d_i},
$$
where $\alpha_i$ are normal colatitudes. Write $f=\log R$. This function is nondecreasing. In fact the maximum on the right cannot have an interior local maximum, since any attaining term would itself have one there, necessarily at its own colatitude. In the nonroot case its blocker strictly beats it there, since aligning azimuths only increases the blocker projection. The north term itself has no interior maximum. There is no south axial face. Thus $\max_i\alpha_i<\pi$, and every term is strictly decreasing on $(\max_i\alpha_i,\pi)$. Any increase of the continuous envelope from $u$ to $v>u$ would force a maximum in the interior of $[u,\pi]$, since neither endpoint could maximize there. This proves monotonicity. Use a common dilation to set $f(\pi/2)=0$.

At each interior height the horizontal section of the rotated intersection is the largest concentric disk in the polygonal section of the original. Their height ranges agree because a nonempty section contains its axial center by rotation averaging. For $n\ge3$ the original section is inside the circumscribed regular $n$-gon from any closest nonaxial orbit at that height. Thus the area ratio is bounded above by $C_n=n\tan(\pi/n)/\pi$. Write
$$
 A=\int_0^{\pi/2}\sin(2t) R(t)^4\,dt,\quad
 B=\int_{\pi/2}^\pi (-\sin(2t))R(t)^4\,dt .
$$
In units of $\pi/4$ these are the positive and absolute negative axial first moments of the inner body by spherical integration. If $Q$ is the radial function of the original, put
$$
 E=\int_{\pi/2}^\pi(-\sin(2t))\operatorname{avg}_\phi
 (Q(t,\phi)^4-R(t)^4)\,dt .
$$
This is the excess of the absolute negative moment in those units. Centering and integration by parts give
$$
 D+E\le(C_n-1)A\le C_n-1=\frac{\pi^2}{3 n^2}+O(n^{-4}),
 \qquad D=B-A=\int_0^\pi\sin^2t\,d(R^4).
$$

Partition $[0,\pi]$ into $J=\lceil\sqrt n\rceil$ equal intervals $[a,b]$ of length $h$. Discard the two end intervals. On all remaining intervals $R^4\ge1-O(1/n)$, since to the north of the equator $1-R(t)^4\le D/\sin^2t$. In each remaining interval take a meridian minimizer at $b$, meaning a label attaining $1/R(b)$. Its colatitude is at most $b$, since otherwise its term would be increasing to the right. Append a formal last step from that normal to $b$ costing $\log\sec(b-\alpha)$, so the terminal log distance is exactly $f(b)$.

At its own colatitude each normal has $\log d_i\ge f(\alpha_i)$ by the same envelope formula. Take the final part of this root-to-terminal path after its last crossing from below $a$. Count its actual labels with colatitudes in $[a,b)$, omitting any terminal label at $b$. No earlier label can have colatitude at least $b$ since its log distance would be at least $f(b)$, impossible by strict increase. Let $m_{ab}$ be the number counted. These lists are disjoint by colatitude. Then
$$
 f(b)-f(a)\ \ge\ \frac{h^2}{2(m_{ab}+1)} .
$$
Indeed if the entering step is from $\beta<a$ to $\alpha\ge a$, its parent's log distance is at least $f(a)-\log\sec(a-\beta)$ by the envelope formula. Subtracting this cost from $\log\sec(\alpha-\beta)$ still leaves at least $(\alpha-a)^2/2$ by integrating the tangent. This works also when the entering step is the formal one. For subsequent steps use half the squared colatitude differences. Cauchy–Schwarz applies to the at most $m_{ab}+1$ signed differences totaling $h$, counting the final step if nonzero. A normal exactly at $b$ would in fact lose to its blocker for the same reason as above. The argument also shows that **the sum of squared quotient distances on edges joining consecutive counted labels in the interval is at most $2(f(b)-f(a))$**.

Call the counted labels reserved and write $m_*=\sum m_{ab}$. With $s_{ab}=\min_{[a,b]}\sin t$, the identity $d(R^4)=4R^4 df$ gives
$$
 D\ge 2(1-O(n^{-1}))\sum\frac{(h s_{ab})^2}{m_{ab}+1}
 \ge \frac{8-O(n^{-1/2})}{m_*+J}.
$$
Here $\sum h s_{ab}=2-O(n^{-1/2})$ by the Lipschitz bound on sine. In particular $m_*\ge (24/\pi^2)n^2-O(n^{3/2})$.

### The number of additional labels

Let $\varepsilon=(\log n)/\sqrt n$. If the claimed lower bound fails, the preceding estimate gives a sequence tending to infinity along which
$$
 m=(24/\pi^2)n^2+o(\varepsilon n^2).
$$
Consequently $m-m_*=o(\varepsilon n^2)$ and $E=o(\varepsilon/n^2)$ by the lower bound on $D$. Work on the unit sphere modulo the order-$n$ rotation. Its area measure is ordinary spherical area on a single sector. A quotient ball of radius $r$ has area at most $\pi r^2$ since it is the image of a spherical cap.

Use a fixed closed belt of positive width strictly inside the southern hemisphere away from the pole, for instance $[2\pi/3,3\pi/4]$ in colatitude. Enlarge it slightly twice, still staying in that open hemisphere away from the pole. On the largest belt the total variation of $f$ is $O(n^{-2})$ by the bound on $D$. Connect consecutive reserved labels of each interval meeting the middle belt by shortest quotient arcs. The intervals in question lie in the largest belt for large $n$. The resulting at most $J$ paths, including singletons, have total length $O(1)$ by the squared length bound and Cauchy–Schwarz since $m=O(n^2)$.

Fix $r_0=\eta/n$ for a sufficiently small absolute $\eta>0$. The area within $r_0$ of these paths is $O(r_0+J r_0^2)$ by covering them at arclength spacing $r_0$ with balls of radius $2r_0$. Thus at least half the original belt, which has quotient area a positive constant divided by $n$, stays more than $r_0$ from every reserved label. Labels of the other intervals are too far in colatitude to affect this.

There is a measurable set $G$ of area at least $c_1/n$ in this remainder on which, with $r=\sqrt\varepsilon/n$,
$$
 \log Q(t,\phi)-f(t)\le r^2,\qquad f(t+r_0)-f(t-r_0)\le r^2 .
$$
For the first inequality use $Q\ge R\ge1$ in the south and the estimate on $E$. The moment weight is bounded away from zero on the belt and azimuthal averaging is integration over one sector divided by its width. Since $Q^4-R^4\ge4(\log Q-\log R)$ on this belt, the first exceptional set has area $o(1/n)$. For the second, the integral in $t$ of the increment is $O(r_0/n^2)$ by monotonicity and the variation bound on the larger belt. Division by $r^2$ tends to zero. The second exceptional set also has area $o(1/n)$.

For each $x\in G$ append a last step to $x$ from a face giving $Q(x)$, using any fixed tie rule. Its exact cost is the log secant of the actual angle. Take the last edge of its path whose parent lies outside the open quotient ball of radius $r_0$ about $x$ and whose child lies inside it. Count the formal step as an edge for this choice. Such an entry exists because the root is outside. The total of the squared lengths of the full steps after that entry, including the formal last one, is at most $4r^2$, and the first endpoint inside is at distance at least $r_0-2r$ from $x$.

For detail, draw the entering step as a spherical arc from the chosen parent to the chosen child, using the actual angle in the blocking inequality, or the final angle for the formal step. Take the last point $y$ on it at quotient distance $r_0$ from $x$. If the arc length before $y$ is $a$ and after it $b$, the parent's log distance is at least $f(t_y)-\log\sec a$, by evaluating its plane at $y$. Since $\log\sec(a+b)-\log\sec a\ge b^2/2$, the endpoint log distance is at least $f(t)-r^2+b^2/2$. The final log distance is at most $f(t)+r^2$. This proves both assertions, using the triangle inequality for the endpoint distance. In particular the first endpoint inside is an actual label for large $n$.

Set $R_*=4r$. On the rest of the path the last actual label has distance at most $2r$ from $x$. For each full tree edge $e$ after entry let $v_e$ be its child in the quotient, and $\ell_e$ its fixed quotient length. Let $G_e$ be the set of $x$ using it after entry. These child labels are unreserved since they are inside the respective balls. Along each such path,
$$
 \log\frac{r_0-2r}{R_*}
 \le 2\sum_{e:x\in G_e}\frac{\ell_e}{\max(R_*,\operatorname{dist}(x,v_e))}.
$$
Indeed telescope the logarithm of the distance truncated from below at $R_*$. Each edge has length at most $2r=R_*/2$ and changes the distance by at most its length, giving the stated bound even if distances sometimes increase. The choices defining $G_e$ are measurable by the finite plane and distance comparisons.

For any measurable $S$ of area $a$, the integral of $1/\operatorname{dist}(x,v)$ over $S$ is at most $2\sqrt{\pi a}$, by integrating $\min(a,\pi/t^2)$ over $t>0$. This estimate uses the actual area routed through each edge. Integrating the telescoping inequality and applying Cauchy–Schwarz gives
$$
 |G|\log\frac{r_0-2r}{R_*}
 \le 4\sqrt\pi\sum_e\ell_e\sqrt{|G_e|}
 \le 4\sqrt{\pi(m-m_*)\sum_e\ell_e^2|G_e|}.
$$
The last sum is at most $4r^2 |G|$ by the path energy bound. Here $r/r_0=\sqrt\varepsilon/\eta\to0$. Since the logarithm is asymptotic to $(\log n)/4$, this forces
$$
 m-m_*\ \ge\ c_2\,\frac{n(\log n)^2}{\varepsilon}=c_2\varepsilon n^2
$$
for a positive absolute $c_2$, a contradiction.

### A construction with matching order

Write $a=24/\pi^2$, $\varepsilon=(\log n)/\sqrt n$ as before. Take
$$
 M=\lceil (a+K\varepsilon)n^2\rceil ,
 \qquad 0=t_0<t_1<\cdots<t_M=\pi
$$
with equal mass in each interval for density $\sin t+n^{-1/2}$. Here $K>0$ is a sufficiently large absolute constant chosen at the end. Bounds below can be made uniform for $an^2\le M\le 2an^2$.

Start with the north plane at distance one. At each $t_i$ for $1\le i<M$ place an orbit of $n$ planes at azimuths $2\pi j/n$. With $h_i=t_{i+1}-t_i$, the distance at $t_{i+1}$ is the preceding distance times $\sec h_i(1+n^{-6})$. Each new plane has its foot strictly blocked by the preceding plane on the same meridian, starting from the pole. These primary planes enclose a bounded solid since every unit direction has a plane normal within $O(1/n)$. Any additional plane used below will have the same strict blocking property.

For comparison omit the strict factors and fill in every azimuth at these colatitudes. The resulting meridian $R_0$ equals $d_i^0\sec(t-t_i)$ on $[t_i,t_{i+1}]$ for the corresponding ideal distances. Indeed successive support terms exchange dominance at $t_{i+1}$, the sign of their difference being that of $\sin(t_{i+1}-t)$ for $0<t<\pi$. Adjacent comparisons give the full envelope. We have
$$
 \max h_i=O(n^{-3/2}),\quad \sum h_i^2=O(n^{-3/2}),\quad
 1\le R_0\le 1+O(n^{-3/2}),\quad \operatorname{Lip}(R_0)=O(n^{-3/2})
$$
by the density floor, the total length, $\log\sec h=O(h^2)$ and the piecewise formula. The accumulated strict factors change the radii by only $O(n^{-4})$. Denote the moments of $R_0$ by $A_0,B_0$. We have
$$
\begin{aligned}
 B_0-A_0
 &=\sum_i\int_{t_i}^{t_{i+1}}4\sin^2t\,R_0^4\tan(t-t_i)\,dt\\
 &=2\sum_i\left(\int_{t_i}^{t_{i+1}}\sin t\,dt\right)^2+O(n^{-3})\\
 &\le \frac{2(2+\pi n^{-1/2})^2}{M}+O(n^{-3}) .
\end{aligned}
$$
The middle line follows by estimating both expressions on each interval by $2h_i^2\sin^2t_i$ with error $O(h_i^3+n^{-3/2}h_i^2)$, summable as asserted. The equal-mass choice gives the last line. Since $8/a=\pi^2/3$ and $A_0\ge1$, for some absolute $c_3>0$ and each fixed $K>0$ this implies
$$
 C_n A_0-B_0\ \ge\ c_3 K\varepsilon/n^2
$$
for sufficiently large $n$.

The primary solid has regular horizontal sections, so its positive moment in the same units is $C_n A_0+O(n^{-4})$. Its net moment is strictly negative. The monotonicity argument applies about zero even before centering, using just the unique axial plane and the strict blockers. In fact the primary solid multiplies both moments of its own rotational intersection by $C_n$, and that intersection has increasing, nonconstant meridian radius by the strict blocking argument.

**Branching on the southern hemisphere.** In one azimuthal sector of width $2\pi/n$, split the colatitude interval $[\pi/2,\pi]$ into $n$ equal intervals. This gives $n$ rectangles of diameter $O(1/n)$ in the angular coordinates. For each take a primary plane on the starting meridian nearest its central colatitude, choosing one on the southern side. It will be the parent for a tree in this rectangle. The $O(n^{-3/2})$ colatitude spacing suffices. Rotate all additions into every sector.

Repeatedly divide each rectangle in four by bisecting both coordinates. Take
$$
 L=\left\lceil\log_4(1/\varepsilon)\right\rceil
$$
levels. At level $j=1,\ldots,L$, go from each parent to each child center by a chain of
$$
 k_j=\left\lceil\frac{L}{\varepsilon 4^j}\right\rceil
$$
equally spaced steps in angular coordinates. The first parents are the chosen primary planes. Subsequent parents are planes at the preceding centers. Each step puts in a plane, using as distance the preceding one times $\sec\gamma(1+n^{-6})$, where $\gamma$ is the actual spherical angle of the step. This gives strict blocking. Each chain has angular length $O(1/(n2^j))$, also for the initial chains after enlarging the absolute constant. Thus the total log distance increase on any ancestral path starting at the primary plane is at most
$$
 O\left(\sum_{j=1}^L\frac1{n^2 4^j k_j}+n^{-6}\sum_{j=1}^L k_j\right)=O(\varepsilon/n^2).
$$
Here spherical distance is bounded by coordinate distance. The count of added orbit labels is at most
$$
 n\sum_{j=1}^L4^j k_j=O(n L^2/\varepsilon)=O(\varepsilon n^2).
$$
Every southern direction has a final center within $O(\sqrt\varepsilon/n)$. That plane's distance is at most $R_0(t)+O(\varepsilon/n^2)$ at the target colatitude $t$ by the preceding cost and the Lipschitz estimate over an $O(1/n)$ change of colatitude. Evaluating at the target adds a secant factor $1+O(\varepsilon/n^2)$. Consequently the absolute negative moment is at most $B_0+O(\varepsilon/n^2)$.

All added normals are southern and their planes have distances at least one. The primary solid has radius at most $1+O(n^{-3/2})$ everywhere by the primary angular covering and distance bounds. In the north only a strip of colatitude width $O(n^{-3/4})$ near the equator can therefore be affected, by the quadratic growth of the secant. The strip has integrated moment weight $O(n^{-3/2})$ because $\sin(2t)$ vanishes there. The loss in positive moment is $O(n^{-3})$. Hence the net moment is positive for a sufficiently large fixed $K$, using uniformity of the error estimates.

**Centering and genuine faces.** Deform all added angular coordinates linearly from those of the relevant primary ancestor to the specified positions, retaining the rule for distances with the actual angles at every stage. Work in the stated sector before rotating the copies. At the start all additions are redundant. The reciprocal radius is a finite maximum of continuous functions, uniformly positive by the primary covering. Continuity gives a parameter with zero axial moment and rotation gives zero transverse moment. The origin is then the uniform volume centroid. Every plane other than the root has distance strictly greater than one and a predecessor that excludes its foot, whether or not that predecessor defines a genuine facet. The root foot has strict slack against all other planes, so is interior to a genuine facet. Removing redundant inequalities leaves a nondegenerate monostable solid with at most $1+n(M-1)+O(\varepsilon n^3)$ faces. This proves the upper estimate. For smaller orders one can take a sufficiently large multiple of the specified order, since the symmetry group then contains the required rotation.

## Unrestricted certificate and attribution

The rest of this file adapts the earlier proofs so the interval can be checked together with the new results. The language, algorithms, record data and constants in these appendices are substantially those of the following submissions under the repository's [Apache licence](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE).

* [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), revision `226a54c50e389d6e18e93dc790a9f2e14a65a8b4`, supplies the common tree classifier, height and diameter estimates, profile comparison, sibling tests, accelerated verifier and data for the fourteen-plane example. That contribution reports use of OpenAI Codex with GPT-6.3 Astra.
* [Gavin Lewis, #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321), revision `830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5`, supplies the twelve-label proof, its numerical witnesses and the detailed arm and path arguments. It likewise reports use of OpenAI Codex with GPT-6.3 Astra. Original acknowledgments appear below.

I have combined and edited those derivations, retained the records needed by the accelerated classifier and omitted other examples and supplementary computations. I replaced the earlier triple enumeration with the same exact clipping routine used for the larger solid. The new table, extra checks, coupled cutoffs, fourfold example and asymptotic proof are described before these appendices. This contribution used OpenAI Codex with GPT-6.3 Astra. For the background on symmetry see [Lángi's paper](https://arxiv.org/abs/2008.02090). The rotation estimates in this submission use the argument given here.

### Notation and three inputs

With centroid zero, write $P=\{X:a_i\cdot X\le1\}$, $K=\operatorname{conv}\{a_i\}$. An unstable label $i$ has a blocking parent $j$ for which its foot $a_i/|a_i|^2$ lies strictly outside $a_j\cdot X\le1$. Thus $a_i\cdot a_j>|a_i|^2$, which strictly increases norm toward the parent. Choices of parents form a tree rooted at the stable face. Distinct **weakly** blocked labels ($\ge$) still strictly increase in norm toward the parent. The root is often denoted by $e$ and normalized to have unit norm.

Three facts proved in the [appendix](#appendix-the-twelve-label-certificate) will be used. The polar satisfies $-K/3\subseteq K$, equivalently $-P/3\subseteq P$. On any plane through the centroid, the two squared moments of any linear height on the positive and negative parts of the section differ by at most a factor eight. Finally, for a unit vector $w$ a descendant $b$ at distance $k-1$ from $a$ satisfies $w\cdot b\le |a|T_k(w\cdot a/|a|)$ with $T_k(t)=\cos^k(\arccos(t)/k)$ for $k\ge2$ and $T_1(t)=\max(t,0)$. These facts concern volume centering. Replacing the solid by point masses at the vertices would change the problem.

## The fourteen-face upper endpoint

The unrestricted upper endpoint is [Reshetov's 14-face example](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces). We check the fourteen perpendicular feet $n_i$ of Appendix A as integer planes $n_i\cdot X\le n_i\cdot n_i$. The original foot coordinates are with respect to the construction origin. The test uses the computed volume centroid, which is different. The result is 24 vertices and a single stable face, number 11 in the author's one-based order.

### How the integer checks work

To use the same chart routine as in [the quarter-turn check](#a-quarter-turn-example), take $H$ to be the least common multiple of the fourteen squared norms, and set $a_i=H n_i/|n_i|^2$. The new planes $a_i\cdot X\le H$ are the original inequalities multiplied by positive scalars. Four normals with alternating signed minors all of one strict sign give a positive dependence and span three-space, so no nonzero recession direction is possible. The origin is strictly interior.

Clip each of the fourteen planes in its own two free coordinates. For this elongated example initialize the square with half-width $2^{20}$. As above require strict clearance from the square, a genuine polygon for every plane and positive oriented tetrahedral volumes throughout the triangulation. Use all three coordinates in the volume-weighted tetrahedral centroid formula, with no symmetry assumption. Put $h_i=H-a_i\cdot G>0$. For the eleventh face $h_j|a_i|^2-h_i(a_i\cdot a_j)$ is strictly positive for every other $j$, while each remaining face has a strictly negative value for some $j$. This establishes stability and nondegeneracy in exact arithmetic.

## Every blocker tree has diameter at least nine

**In any homogeneous monostable solid as above, every choice of blocking parents gives a tree of undirected diameter at least nine.** Distances count edges. In particular every such tree has height at least five. This theorem uses no restriction on the number of labels. Its proof uses the chain bound, $-K/3\subseteq K$ and the central section inequality. The function `diameter_nine` checks the finite inequalities below by integer arithmetic, with no stored subdivision data.

### Cutting a deepest path

Assume the diameter is at most eight. Pick a deepest leaf. If its depth is at least four, let $v$ be the ancestor four edges back. Otherwise take $v$ to be the root. Write $W,A,B,C$ for the successive ancestors of $v$ when present, in that order. There are at most four. If $W$ is absent put $W=v$, and if $A$ is absent put $A=W$. Do not introduce any missing $B$ or $C$.

Every label in the subtree at $v$ is within four edges of $v$. All other labels can be grouped under $W,A,B,C$ at distances at most $3,2,1,0$ respectively, counting each ancestor in its own group. Indeed a side branch of length $j$ starting $i\ge1$ edges above $v$ ends at distance $4+i+j$ from the chosen leaf. This also shows that $C$, if present, has only one child.

### Comparing the two second moments

On a central plane take two independent support forms $a,b$, with $d=|\det(a,b)|$ in orthonormal coordinates. Use $H=(1-\lambda)a+\lambda b$, $0<\lambda<1$, and write $M_\pm=\int_Q(\pm H)_+^2$. The section inequality requires $M_-\le8M_+$. The constraints $a,b\le1$ give
$$
 12 M_+\le\frac{1}{\lambda(1-\lambda)d}.
$$
Indeed in coordinates $y=(1-\lambda)(1-a)$ and $z=\lambda(1-b)$ the positive part lies inside $y,z\ge0,\ y+z\le1$, where $H=1-y-z$.

For an integer $n$ take rays $(i,|i|-n)$ for $-n\le i<n$, followed by their negatives. Consecutive determinants are $n$. Given positive upper support bounds $B_j$ on these rays $w_j$, the points $w_j/B_j$ belong to the section. The triangles from zero to consecutive points have disjoint interiors and lie in the section. If $u_j,u_{j+1}$ are nonnegative lower bounds for $-H$ on the two rays, the contribution to $12M_-$ is at least
$$
 n\frac{(u_j B_{j+1})^2+u_j B_{j+1}u_{j+1}B_j+(u_{j+1}B_j)^2}
 {(B_j B_{j+1})^3}.
$$
This follows by integrating the squared linear interpolant on a triangle. Omit a sector if either lower bound is negative. The resulting sum can contradict $M_-\le8M_+$ even though the bounding polygons depend on the section and on the chosen pair.

### Three bounds on the outer ancestors

For each of three pairs $(X,Y)$ temporarily scale all normals so that $|X|=1$. Write $Y=R N$ with $N$ unit, and put $c=X\cdot N$, $s=\sqrt{1-c^2}$, $P=Rc$, $Q=Rs$. We prove the following bounds whenever the pair exists.

| Pair | $P$ | $Q$ | $m$ | Fan size parameter $n$ |
|---|---|---|---|---|
| $(B,C)$ | $[1,1.60]$ | $[0,1]$ | 8 | 32 |
| $(A,B)$ | $[1,1.45]$ | $[0,0.72]$ | 7 | 64 |
| $(A,C)$ | $[0.84,1.60]$ | $[0,0.80]$ | 7 | 48 |

In each case the descendants of $X$, including itself, give support at most $r T_m(X\cdot w/r)$ on a ray $w$ of length $r$. In the plane of $X,Y$ put $w=(z,x)$ with the positive second coordinate toward $Y$, $f=N\cdot w=cz+sx$, $g=|cx-sz|$. For the labels outside the group at $X$, the following are upper bounds after division by $R$.

* For $(B,C)$ use $\max(0,f)$ since only $C$ remains.
* For $(A,B)$ use $\max((r+f)/2,\max(f,1.60f)+g)$. The first term bounds the group at $B$ by $T_2$. The second bounds $C$ using the first row of the table.
* For $(A,C)$ use $r T_3(f/r)$. Every remaining label is within two edges below $C$.

Set $t=\tan(\arccos(c)/2)$. In each row
$$
 1+t^2\le R\le3T_m(-c)\le3.
$$
The lower bound follows from $1\le RT_2(c)$ by the chain of at most two edges. In the first two rows blocking further gives $P\ge1$. The upper bound follows by testing $-Y/3\in K$ on $-N$. The outside bounds there are strictly below $R/3$, so the group at $X$ must supply at least $R/3$.

The routine `paircheck` covers $0\le t\le3/2$, $1\le R\le3$, tightening these inequalities on every box. In the first two rows it verifies the stated upper bound on $Q$. In the last row it verifies both coordinates. A box entirely inside the target bounds can be dropped. Otherwise the routine tries the moment contradiction above for $a=X$, $b=Y$, $d=Rs$, with $\lambda$ an integer multiple of $1/32$ between $1/2$ and $3/4$. Only a positive lower bound on $d$ can certify a contradiction. A box without a successful test is subdivided. There are respectively 13, 29 and 345 boxes certified by the moment test.

It remains to justify the upper bounds on $P$ for the first two rows. Test $-Y/3$ on $-X$. In the first row only $C$ is outside the subtree at $B$, giving $P\le3T_8(-1)<1.60$. In the second row the group at $B$ gives at most $(R-P)/2=Q^2/(2(R+P))\le0.72^2/4$. The optional $C$ gives at most $-P+Q<0$. These are both below $P/3$, so $P\le3T_7(-1)<1.45$. This proves the rows successively.

### A support bound for all three outer groups

From now on normalize $|v|=1$. Write $A=R N$ with $|N|=1$, $c=v\cdot N$, $s=\sqrt{1-c^2}$, $p=Rc$, $q=Rs$. Write $u=v\cdot W$ and $b=|W-uv|$. Blocking gives $u\ge1$ and $A\cdot W\ge|W|^2$. These inequalities include the cases of repeated ancestors.

For a ray $w$ set $r=|w|$, $f=N\cdot w$ and $g=\sqrt{r^2-f^2}$. The three groups at $A,B,C$ give support at most $R E(r,f,g)$ where
$$
 E(r,f,g)=\max\left(
 \max(0.84f,1.60f)+0.80g,\quad
 \frac{\max(1.25r+f,1.62r+1.45f)+0.72g}{2}
 \right).
$$
The first term follows for $C$ from the last row. For $B$ and its children use the middle row and $T_2$. With $P$ the axial coefficient of $B$ relative to $A$, this gives at most
$(\sqrt{P^2+0.72^2}\,r+P f+0.72g)/2$
after division by $R$. By convexity it suffices to bound the expression at $1$ and $1.45$, giving the second term.

For the group at $A$ the same term bounds $rT_3(f/r)$. With $y=\cos(\arccos(f/r)/3)$ one has $1/2\le y\le1$, $f/r=4y^3-3y$ and $g/r=(4y^2-1)\sqrt{1-y^2}$. The required $2r y^3\le1.25r+f+0.72g$ follows by factoring twice the difference divided by $r$ as
$$
 (2y-1)\left(2y^2+y-2.5+1.44(2y+1)\sqrt{1-y^2}\right).
$$
For $y\ge0.9$ the quadratic inside is nonnegative. On $[0.5,0.9]$ it is at least $-1.5$ and the other term exceeds $1.5$ by log concavity and the endpoint values.

The bound increases in each of $r,f,g$. Given upper bounds $D,F$ for $r,f$ we can use $g\le\sqrt{D^2-\min(F,0)^2}$. The routine `outer` implements this estimate. Both arguments can be rescaled together by positive homogeneity. The two remaining groups at $v,W$ always have respective bounds $rT_5(v\cdot w/r)$ and $|W|r T_4(W\cdot w/(|W|r))$.

### Bounding the radius by a tilted ray

Take $e$ unit perpendicular to $N$ in the direction of the transverse component of $W$, arbitrary if that component is zero. Use $w=-N-(2/25)e$. The length $r$ satisfies $1\le r\le1.004$. The outer estimate is strictly below $R/3$, as checked by `controls`. Put $x=N\cdot W/|W|$. Then $0\le x\le1$, $|W|\le Rx$, and the $W$ group, divided by $R$, gives at most
$$
 x\,rT_4\left(\frac{-x-(2/25)\sqrt{1-x^2}}r\right)<1/3 .
$$
For this strict inequality the routine splits $[0,1]$ into 2048 equal intervals, taking the upper endpoint outside $T_4$, the lower endpoint in $-x$ and the upper endpoint under the square root. It uses $1.004$ for the length. The expression $rT_4(f/r)=(3r+f+2\sqrt{2r(r+f)})/8$ increases in $r,f$.

Since $-A/3$ gives $R/3$ on this ray, the $v$ group must attain that much. As $v\cdot w\le-c+0.08s$ and $t=\tan(\arccos(c)/2)$, we obtain
$$
 1+t^2\le R\le 3rT_5(v\cdot w/r)\le3.012 .
$$
The lower bound again uses the path of at most two edges. In `radius_bound` use the upper bound $-c+0.08s$ divided by $1.004$ if negative, otherwise by 1, clamping above at 1. In particular $0\le t\le3/2$ covers every case.

### The nearly axial case

Suppose $q\le0.282p$ and $b\le0.274u$. On $-v$ the outer estimate is strictly below $p/3$ and the $W$ bound is strictly below $u/3$. Indeed $R/p\le1.040$ and $|W|/u\le1.037$, and `controls` checks the two bounds after dividing by $p,u$ respectively. Testing $-A/3,-W/3,-v/3$ thus gives a label in the $v$ group with projection at least $\max(p,u,1)/3$ on $-v$. In particular $p,u\le3T_5(-1)<26/25$.

Take the first child $d$ on the path from $v$ to that label. In their plane write $v=(1,0)$ and $d=\rho(C,S)$, $C=\cos\alpha$, $S=\sin\alpha\ge0$. Use $a_0=\sin(\alpha/2)$. Blocking and the at most three remaining steps give
$$
 \frac{4}{3(1+a_0)^2}\le\rho\le C=1-2a_0^2,
 \qquad S=2a_0\sqrt{1-a_0^2},
$$
since $1/3\le\rho T_4(-C)$. The function $3(1-2a_0^2)(1+a_0)^2$ is at least four. Its derivative has the sign of $1-2a_0-4a_0^2$. The endpoint checks therefore imply $1/5<a_0<2/5$, so the plane is defined.

Use the pair $v,d$ with determinant $\rho S$. For rays $(z,x)$ with $z\le0$, separate the four possible sign choices of the second coordinates of the projected $A,W$. For $A/p$, use norm at most $1.040$ and projection at most $z+0.282|x|$ when the sign agrees with $x$, otherwise at most $z$. For $W/u$ use $1.037$ and $0.274$ in the corresponding estimates. Multiply the resulting nonnegative support bounds by $26/25$ to cover the actual factors $p,u$. This common scaling is valid even for negative axial coordinates on the ray. The `near_axis` routine uses $n=80$ and bisects the interval for $a_0$. Omitting $z>0$ leaves one artificial adjacent pair on $z=0$, with opposite signs of $H$, so that sector contributes nothing. There are 14, 27, 12 and 8 successful moment tests respectively.

### Two planes and the remaining boxes

The main calculation covers $0\le t\le3/2$, $1\le R,u\le4$ and $0\le b\le4$, tightening the radius bounds on each box. The inequality $A\cdot W\ge|W|^2$ implies
$$
 (2u-p)^2+(2b-q)^2\le R^2,
 \qquad J=u^2+b^2-pu\le bq .
$$
The program clips the ranges for $u,b$ by the disk inequality. For a lower bound on $J$ it minimizes $u^2-p_{\rm high}u$ on the allowed interval and adds the lower bound on $b^2$. The integer minimizer rounded down before clipping costs at most one unit in squared fixed-point coordinates. Drop the box if the support bound on $-v$ is below $\max(p,u)/3$ or if the nearly axial test covers it. For the $W$ term on $-v$ the program uses $u\cdot[(|W|/u)T_4(-u/|W|)]$ with $|W|/u=\sqrt{1+(b/u)^2}$.

Try the following two central planes. Both use $v=(1,0)$ and rays $(z,x)$ with $n=12$.

* In the plane of $v,A$ write $A=(p,q)$. The second coordinate $\delta$ of the projected $W$ satisfies $\max(-b,J/q)\le\delta\le b$. Thus for $x<0$ one may bound $W\cdot w$ from above using this lower endpoint. For $E$ use $f=cz+sx$ and $g=|cx-sz|$ bounded over the rectangle of $c,s$. The determinant for the pair $v,A$ is $q$.
* In the plane of $v,W$ write $W=(u,b)$. The second coordinate of the projected $A$ lies in $[\max(-q,J/b),q]$. Divide by $R$ to bound the projection of $N$, and use `outer` with that bound and the length of the ray. The determinant for $v,W$ is $b$.

The signed lower endpoints follow from the same scalar product $A\cdot W\ge |W|^2$. Only planes with determinant bounded below by $1/5$ are tried. An upper projection smaller than the negative product of upper lengths proves a box empty.

A third constraint can sharpen the positive moment bound in the first plane. When $\delta>0$ and $p<1$ put $\beta=\delta/q$, $\alpha=u-p\beta$. The third form there is $W=\alpha v+\beta A$. The corner $v=A=1$ violates its constraint by
$$
 e=\alpha+\beta-1=u-1+(1-p)\beta>0 .
$$
In the coordinates $y,z$ used for $M_+$, the triangle at the origin with axis intercepts
$$
 X=\min(1,e(1-\lambda)/\alpha),\qquad Y=\min(1,e\lambda/\beta)
$$
is removed up to its boundary. Take $X=1$ if $\alpha\le0$. Indeed on this triangle $\alpha y/(1-\lambda)+\beta z/\lambda\le e$. The same holds for any smaller nonnegative intercepts, so lower bounds on $e$ and upper bounds on $\alpha,\beta$ suffice. Integrating $(1-y-z)^2$ on that smaller triangle shows that the previous upper bound on $12M_+$ can be multiplied by
$$
 1-XY\bigl(6-4(X+Y)+X^2+XY+Y^2\bigr).
$$
The calculation uses this factor only when its hypotheses hold throughout the box.

Every accepted moment test uses a strict inequality. If neither candidate plane proves one, the box is split at the midpoint of a coordinate and both closed children are checked. The program fails at an unresolved precision limit. The final tally counts 308 boxes handled by the nearly axial case, 2,823 by the opposite projection test and 37,508 and 9,729 by the two moment tests. The tally omits boxes removed by the feasibility inequalities. This exhausts the possibilities under the assumption of diameter at most eight.

### Arithmetic of the verification

In `diameter_nine` the fixed-point unit is $1/U$ with $U=15\cdot2^{18}$. Upper bounds use ceiling division and upper square roots via integer square root plus one. The cosine and sine of the angle parametrized by $t$ are $(1-t^2)/(1+t^2)$ and $2t/(1+t^2)$. The bounds include the sine maximum at $t=1$ when necessary.

The increasing branch of the Chebyshev polynomial $\cos(k\arccos y)$ starts at $\cos(\pi/k)$. For $k=5,7,8$ the search starts just above it at $0.809017,0.900969,0.923880$ rounded upward. For 5 and 8 these bounds follow by squaring the usual radical formulas. For 7 use the largest root of $8y^3-4y^2-4y+1$, which increases for $y\ge0.9$ and is positive at $0.900969$. Binary search with the integer Chebyshev recurrence returns an upper bound on the required cosine. Raising to the power $k$ gives the bound on $T_k$. For $k=3$ use $4y^3-3y$ from $1/2$ on a grid of step $1/8192$. Using an upper radius for $rT_3(f/r)$ at fixed $f$ is valid since the derivative with respect to $r$ is $\cos^2(\theta/3)\sin(2\theta/3)/\sin\theta$ for $\theta=\arccos(f/r)$, with endpoints handled by continuity. In the fixed fan, to bound $z/r$ use the lower length for $z\ge0$ and upper otherwise. The triangle contributions are rounded down individually, so `fan_sum` returns a lower bound on $12U M_-$.

## A height-five subtree and its initial path

There is a second obstruction using a root change and two cuts from opposite corners of the positive triangle. Let $v$ be at depth $j\le3$ in the original tree, with a subtree of height five. Suppose each label outside the subtree is an ancestor of $v$, an immediate child of the original root, or an immediate child of the parent of $v$. Then **the depth-five labels measured from $v$ cannot all descend from a single depth-two label measured from $v$**. In particular with $j=0$ this concerns trees of height five, with no bound on multiplicities. All labels, including any ancestors, remain constraints on the same body.

### Bounding the extra labels

Normalize $|v|=1$. If $j>0$, write the old root as $E=RN$, with $|N|=1$, $c=N\cdot v$, $p=Rc$ and $q=R\sqrt{1-c^2}$. The routine `stem5` proves
$$
 0.85\le p\le1.27,\qquad 0\le q\le0.55 .
$$
Let $W$ be the parent of $v$. All extra labels are covered by $E,W$ and their immediate children. We have
$$
 W\cdot v\ge1,\qquad E\cdot W\ge0.84|W|^2 .
$$
For $j=1$ the second inequality follows from $W=E$, and for $j=2$ it follows by blocking. For $j=3$ use the third row of the previous pair table with $(X,Y)=(W,E)$. The path has two edges, the subtree at $W$ has height six, and every remaining label is within two edges below $E$. These are all the hypotheses used in that row.

For the pair $v,E$ use the same moment comparison with $n=32$. The path has length at most three, and $-E/3$ tested on $-N$ gives
$$
 1/T_3(c)\le R\le3T_6(-c)\le3,
$$
since the labels outside the subtree are within three steps below $E$, giving at most $R T_4(-1)=R/4$. As $T_3(-4/5)<1/3$, the half-angle parameter up to 3 suffices. In the plane of $v,E$, take $v=(1,0)$ and $E=(p,q)$. For the projected $W=(u,d)$ use $1\le u\le R$ and $|d|\le\sqrt{R^2-1}$. Also
$$
 qd\ge 0.84(u^2+d^2)-pu\ge 0.84d^2+J,
 \qquad J=\min_{u\ge1}(0.84u^2-p_{\rm high}u).
$$
Here $J=0.84-p_{\rm high}$ if $p_{\rm high}\le1.68$ and $J=-p_{\rm high}^2/3.36$ otherwise. For $J>0$ the coordinate $d$ must be positive, so take the upper $q$ and check the discriminant of the resulting quadratic. For $J\le0$ only negative $d$ need to be bounded from below, so take the lower $q$. In either case use the smaller root as a lower bound.

On a ray $(z,x)$ of length $r$, the support bound for $E$ and its children is $(Rr+pz+qx)/2$. For $W$ and its children use $(Rr+uz+dx)/2$. Use the maximum of these bounds and $r T_6(z/r)$. The first pass of `stem5` verifies $0.85\le p\le1.55$ and $q\le0.55$ with 75 successful moment tests. Hence $R\le1.65$. On $-v$ the group at $E$ gives at most $(R-p)/2\le0.55^2/(4\cdot0.85)$, and the group at $W$ gives at most $(R-1)/2\le0.325$. These are below $T_6(-1)$. Thus $p\le3T_6(-1)<1.27$.

In any plane containing $v$, the group at $E$ now has the uniform support bound
$$
 \frac{\max(1.02r+0.85z,\ 1.39r+1.27z)+0.55|x|}{2}.
$$
This uses convexity in $p$ as in the previous outer estimate. The second pass of `stem5` uses this bound and repeats the pair test for $v,W$ with $1\le|W|\le R\le1.39$, $v\cdot W\ge1$, and the ordinary $T_2$ estimate for $W$ and its children. The five successful moment tests give a transverse component of length at most $0.55$. Testing $-W/3$ on $-v$ gives $v\cdot W\le3T_6(-1)<1.27$ as before. Thus the same uniform support bound covers both groups and is strictly below $1/3$ on $-v$.

### Choosing an anchor

Measure depths from $v$. Suppose all labels at depth five descend from a single depth-two label. We use a depth-two anchor $A=r(c,s)$ in its meridian, with $s\ge0$, $v=(1,0)$. There are two cases.

1. If any depth-five label projects at least $0.322$ on $-v$, take the common anchor. Then $r T_4(-c)\ge0.322$. The subtree at $A$ has support at most $rD T_4((cz+sx)/D)$ on $(z,x)$ of length $D$. Every other label under $v$ has depth at most four.
2. Otherwise $-v/3\in K$ requires a depth-four label with projection at least $1/3$ on $-v$, since the depth-three bound is only $1/4$. Choose its depth-two ancestor as $A$, so $rT_3(-c)\ge1/3$. For labels at depth five use $DT_6(z/D)$, also applying
$$
 0.546|x|-0.322z\qquad\text{when}\qquad 10|x|\le-7z .
$$
Indeed on $(-1,\pm0.7)$ the $T_6$ bound is at most $0.7042$, checked in `single5`. Interpolating with the bound $0.322$ at $(-1,0)$ gives this linear estimate.

Both cases have $r\le(1+c)/2$ and $r\ge0.322$. Hence the parameter $\tan(\arccos(c)/2)$ is at most $3/2$. For labels of depth at most four use the common support bound $DT_5(z/D)$. We next give a way to improve either the negative or the positive moment bound.

### A threshold for the first generation

Write $p=rc$, $q=rs$ for the coordinates of $A$ in this calculation. Use $H=(1-\lambda)v+\lambda A$ with $0<\lambda<1$. Consider the restrictions of all children of $v$ to this plane. Let their coordinates be $(P,-L)$. Use constants $h=6/5$ and $T=11/5$. The low case means every child satisfies $P+TL\le h$.

In this case for $x<0$ a further upper bound applies to each label of positive depth at most $k$, for $k=4,5$. Since blocking gives squared child norm at most $P$, bound the support by
$$
 \max_{0\le P\le1}
 \sqrt P\, D T_k\left(\frac{zP-x\min(\sqrt{P-P^2},(h-P)/T)}{\sqrt P\,D}\right).
$$
Here a zero norm gives zero. The expression $R T_k(f/R)$ is increasing in both arguments for $k\ge2$ by the same derivative formula as before with $k$ replacing 3. The routine `from_child` takes 512 intervals for $P$, using the maximum of $P-P^2$ on each, and clips the upper projection to the upper norm product. For the depth-four bound include $v$ itself separately if needed. Its projection is $z$, and the displayed maximum already dominates $z$ by the choice $P=1$.

In the high case some child satisfies $P+TL>h$, hence $L>0$. Put
$$
 \delta=\frac{1-\lambda+\lambda p}{\lambda q},
 \qquad D_0=P+\delta L .
$$
Only use the next cut when $\delta>T$. Write $y=(1-\lambda)(1-v)$, $w=\lambda(1-A)$, so $H=1-y-w$. The child form in the coordinates $y,H$ is
$$
 D_0-\frac{D_0}{1-\lambda}y-\frac{L}{\lambda q}H .
$$
It removes a triangle at $y=H=0$ with intercepts $Y=(1-\lambda)(D_0-1)/D_0$ in $y$ and $X=\lambda q(D_0-1)/L$ in $H$. Both are at most one since $P\le1$ and $p\le1$. The fraction removed from the original upper integral of $H^2$ is $YX^3$. Since $D_0-h>(\delta-T)L$, it is at least
$$
 (1-\lambda)\bigl(1-\lambda+\lambda(p-Tq)\bigr)^3
 \frac{2000}{2187}.
$$
Indeed the minimum of $(D-1)^4/(D(D-h)^3)$ for $D>h$ is $2000/2187$, attained at $D=3$ by differentiation. Equivalently the formula works unconditionally using the positive part before cubing in the high case.

### A cut from the other corner

The parent of $A$ is $(v+V)/2$ with $|V|\le1$. Resolve the projection of $V$ along $(c,s)$ and $(-s,c)$ as $(\zeta,\xi)$. By blocking, $\zeta\ge\eta=2r-c$. Use this cut only if $r>c$. Then $\eta>|c|$, $|\xi|\le b=\sqrt{1-\eta^2}<s$. The parent's projected form is $\alpha v+\beta A$, where
$$
 \alpha=(1-\xi/s)/2,\qquad \beta=(s\zeta+c\xi)/(2rs).
$$
Both are positive. With $e=\alpha+\beta-1$ we have
$$
 \frac e\alpha\ge1-\frac cr,\qquad
 \frac e\beta\ge\frac{(r-c)(s-b)}{s\eta+cb}.
$$
For the first inequality replace $\zeta$ by $\eta$ and simplify. For the second, $e/\beta=1-r(s+\xi)/(s\zeta+c\xi)$ is smallest with $\zeta=\eta$ and $\xi=b$.

These ratios give lower bounds for the intercepts $(1-\lambda)e/\alpha$ and $\lambda e/\beta$, clipped at 1, for the removed triangle at $y=w=0$. Use the same polynomial integral as in the diameter test. The two cuts have disjoint interiors. Indeed the parent has positive second coordinate while the child in the high case has negative second coordinate. Both have first coordinate in $[0,1]$ by blocking, and the original axial coordinate on the positive triangle is at most one. A violation of each constraint requires the corresponding strict sign of the second coordinate.

The routine `single5` uses $n=20$ and closed subdivisions in the half-angle parameter and $r$. It applies both valid cuts, rounds each removed fraction down and tries multiples of $1/32$ for $\lambda$. The four counts of successful boxes are 33, 24 at depth four and 99, 482 at depth five, with the low case first in each pair. The bounds also allow the first case of the extension below. In these tests the Chebyshev bound for $T_6$ uses the upper starting value $0.866026>\sqrt3/2$. The contradictions exhaust the two possible choices of anchor and prove the obstruction.

### A second side step

With $j=1$ and just one depth-five label below $v$, allow depth two outside that subtree from the old root $E$. Use pair test 4 for $v,E$ as for $A,C$ above with $m=6$, $n=32$, $p\ge1$. It gives $q\le.50$. On $-v$ the outside group gives at most $p\sqrt{1.25}T_3(-1/\sqrt{1.25})<.277p$. Thus $p\le3(.422)<1.27$ and the three largest projections are bounded by $.422,.352,.352$. The coefficient cap gives $p\le1.14$.

In the single-anchor test, on each hundredth of $[1,1.14]$ also bound the outside group by $RT_3(F/R)$ with $R=D\sqrt{p^2+.25}$ and $F=pz+E_x x$, rounding both up. If $E_x<-.10$ use the high case since $(1,-.10)$ meets its threshold. If $E_x>.10$ also try the opposite cut from $(1,.10)$ with intercepts $(1-\lambda)\min(1,(1-p_A)/(10q_A-p_A)),\lambda(1-p_A)$ for anchor $(p_A,q_A)$, using 1 for a nonpositive denominator. Keep the larger parent or substitute cut. Both substitutes are valid on their removed triangles since $z\ge0$ there and the horizontal sign agrees. Accordingly bound $E_x x$ by $.50|x|$ for the second case on $x>0$ or otherwise in the high case on $x<0$, and $.10|x|$ elsewhere.

More precisely, $E_x\le.10$ uses `single5()`, imposing the high case whenever $E_x<-.10$. For $E_x>.10$ use `single5(True)`, with counts 32, 18, 66, 100 in the same order. The transverse bound in pair test 4 uses 20 boxes. Here $.277p<1/3$ after the bound $p\le1.14$, so the mark in the depth-four choice still comes from under $v$. This extension excludes tree 5809.

### Two depth-two anchors

There is a stronger exclusion when every label at depths four and five lies below one of two depth-two labels. Here $v$ still denotes the unit local root. Allow further labels outside its subtree if their support on every meridian is at most
$$
 \max(0.85z,1.27z)+0.55|x|.
$$
In particular, allow $j=0,1,2$ steps to $v$ with no side branches along this initial path. The earlier estimates for $E,W$ cover all outside labels in those cases. The case of no depth-five label reaching $0.322$ on $-v$ was handled by the preceding depth-four choice. That argument did not require a common depth-two ancestor.

Choose as $A=r(c,s)$ the one of the two depth-two labels with the larger value $M=rT_4(-c)$. Use its meridian and write $p=rc$, $q=rs$. We have
$$
 0.322\le M\le T_6(-1)=27/64,\qquad
 r\le(1+c)/2,\qquad q>0 .
$$
For the upper bound concatenate the first two turns with four equal remaining turns toward $-v$ and apply the cosine-product bound. For $s=0$ the two possibilities $c=1,-1$ give at most $1/4$. Write the projection of the other anchor $B$ as $(a,-u)$ and its full norm as $R$.

### A bound for either anchor

For an anchor of norm $R$ and vertical component $a$,
$$
 -1/8\le a\le1,\qquad
 R\le S(a)=\min\left(\frac{1+\sqrt{1+8a}}4,\,
 24m-a-\sqrt{512m^2-64ma}\right)
$$
whenever $m$ is an upper bound on $M$ in $[0.322,0.423]$. Indeed $2R^2\le R+a$ gives the first bound. The inequality $R T_4(-a/R)\le m$ gives
$$
 3R-a+2\sqrt{2R(R-a)}\le8m .
$$
Squaring after isolating the radical gives a quadratic with larger root above one and smaller root as displayed. Both upper bounds are increasing in $a$, by differentiation.

For a ray $(z,x)$ of length $D$, the subtrees at $A$ and $B$ have support at most
$$
 rD T_4((cz+sx)/D),\qquad RD T_4((az-ux)/(RD)).
$$
The background bound is the larger of $DT_4(z/D)$ for depths up to three and the allowed support outside the subtree of $v$. Define a weak bound for one of the two anchor subtrees on a half-plane where its horizontal projection contributes nonpositively. Use $S(a)$ for the norm and $az$ for the scalar product in the second expression, maximizing over $a$. A strong bound here means allowing either sign by using $az+\sqrt{S(a)^2-a^2}|x|$. In both cases also take the maximum with the background. The names refer to the allowed horizontal projections.

### Separating the two section tests

Use fixed height $F=z+d x$ with $d>0$ and $q>dp$. In the preceding positive triangle put $L=q+d(1-p)$ and $\lambda=d/L$, so that $F=(L/q)H$. The upper bound on **twelve times** the positive squared moment, before either corner is cut, is
$$
 P_d=\frac{L^4}{d q^3(q-dp)} .
$$
Apply the same corner cut from the parent of $A$, further clipping the intercept on $w$ to $\min(\lambda,\lambda(1-p))$. Write $P_d(A)$ for the remaining upper bound.

If $u>0$ and $J=a+u/d>1$, the opposite corner is cut by $B$. As in the previous triangle calculation the intercepts in $y,H$ are $(1-\lambda)(J-1)/J$ and $\lambda q(J-1)/u$. The first is at most $1-\lambda$ and the second at most $1-\lambda(1-p)$. Our extra clipping therefore keeps the two triangles disjoint since $w=1-y-H$. Multiplying the removed fraction by $P_d$ gives
$$
 C_d(B)=\frac{d^2(J-1)^4}{J u^3}.
$$
Set $C_d(B)=0$ otherwise. This quantity is independent of $A$. It is increasing in $a$ and $u$ on $u\ge0$. In the positive formula the derivative in $u$ has the sign of $(4-3a)J-a>0$.

Use the same fan lower bound on twelve times the negative squared moment, **divided by eight**, separately on $x\ge0$ and $x\le0$. Call the results $N_+$ and $N_-$. For $u\le0$ we use the strong bound for both anchors on $x\ge0$ and the weak one on $x\le0$. The program verifies
$$
 P_d(A)<N_++N_- .
$$
For $u\ge0$ use the actual $A$ bound together with the weak bound on $x\ge0$. On $x\le0$ use the actual $B$ bound together with the weak bound. Thus $N_+$ now depends only on $A$ and $N_-$ only on $B$ once the upper cutoff $m$ is fixed. With a rational budget $b$ verify separately
$$
 P_d(A)<N_+(A)+b,\qquad N_-(B)+C_d(B)>b.
$$
This contradicts the section inequality in both cases. The separation avoids a simultaneous search over both anchors.

### Rational checks

The function `two5` covers $0.322\le M\le0.422$ by eleven closed intervals. The rows give endpoints in thousandths, slopes $d$ for opposite and same sides respectively in hundredths, and $b$ in hundredths. The weak and strong bounds use 512 intervals for $a$. The subdivision for $B$ uses $a\in[-1/8,1]$ and $u\in[0,1]$. Bound $R$ by $S$ at the upper endpoint and discard boxes incompatible with $a^2+u^2\le R^2$. Products with $z$ use the appropriate endpoint according to its sign. For $z>0$ the weak bound is already covered by $DT_4(z/D)$ since $a\le1$ and $R\le1$. The strong one is then unused since $F>0$ on $x\ge0$. At the common pole both halves use the upper bound $m$. Each half-fan uses $n=26$ with integer rays $(j,\pm(n-|j|))$, $-n\le j\le n$. The closing edge between the poles contributes zero.

For $A$ subdivide $\tan(\arccos(c)/2)\in[0,3/2]$ and $1-(2r-c)\in[0,2]$, intersecting the resulting bounds on $r$ with those from the interval for $M$. The upper approximation for $U T_4$ at integer arguments has error less than two units, so subtracting two gives a lower bound when needed. For the upper moment use the smallest allowed $q$ and the worse endpoint for $p$. Indeed $P_d$ decreases in $q$, and its derivative in $p$ has the sign of $d(1+3p)-3q$, so there is no interior maximum. The parent cut uses lower bounds on both intercepts, rounding down the removed fraction. All subdivisions use the same integer scale as the preceding tests.

### Siblings of the local root

The same two-anchor exclusion holds for $j=1,2$ with additional children of $W$, the parent of $v$, and no other side branches on the initial path. The earlier estimates for the depth-four choice already allow these. For the depth-five choice include $W$ and its children in the background by the blocker-ball bound
$$
 (1.39D+\max(z,1.27z)+0.55|x|)/2,
$$
since $1\le W_z\le1.27$ and $|W|\le1.39$. The code keeps the previous background bound too. This addition leaves the common pole bound unchanged.

Only on $x\le0$ in the opposite-side test do we need a refinement. If $W_x\ge-0.20$, replace $0.55$ in this added bound by $0.20$ on that side. Otherwise $(1,-0.20)$ can replace $B$ in the opposite corner cut. Indeed the removed triangle has $y\le1-\lambda$, so $z\ge0$, and violation of the substitute constraint requires $x<0$. There $W$ gives at least the same projection. The resulting cut is $0.20/(d(d+0.20))$. The code checks that this cut plus $N_-$ exceeds $b$, using the full background and the strong bound for both anchors, bounded also by the ray length for $z>0$. The ordinary $B$ cut is not added in this case.

This refinement applies in particular to tree 4677. Its root has one leaf and one other child, at which there are two simple five-edge arms. The counts in the shared classifier and the path comparison below precede the extra tests for 4677, 5809 and 10887.

## Reusing geometric exclusions on thirteen labels

The same function `common` now tests rooted parent lists on twelve and thirteen labels. It first checks the height and diameter theorem. For the other cases it uses the verified `SINGLE11`, `PAIR12`, `GAP12` and first eight `PATH8` descriptors. Their tests concern the indicated groups of normals. There is no assumption on the total number of labels in the geometric inequalities. The implementation uses each descriptor only with the stated maximum depths, residual restrictions and hypotheses about the first and second parents.

A few details of the extension matter.

* In an arm with multiplicity code zero and depth limit $m$, the three highest required upper estimates correspond to depths $m,m-1,m-2$. It suffices that at most one label has depth $m$ and at most two have depth at least $m-1$. Indeed the barycentric test sees only the top three values. If two labels have depth $m-1$ and none has depth $m$, assign one of the two to the depth-$m$ slot in this test. The one-label improvement uses only the fact that at most one label can exceed the second bound. When the deepest slot is absent the excess term in that improvement may be zero. For a residual depth-four group the analogous condition is the existing $4,3,2$ rule. Codes one, two and three retain their original meaning. This relaxation concerns only the indicated geometric tests. In particular it is not applied to the separable loss calculation, which counts individual labels.
* For a shift by one or two steps in the `SINGLE11` block, require a unique child at each step and use only descriptors allowing deleted ancestors. In the later `PAIR12` and `GAP12` block the possible extra children of deleted labels are exactly the ones covered by the signed residual bounds. The root shifts are coordinate changes on the original body.
* There is a special residual check for the shifted $6+3$ pair. In the long arm, require that all vertices of depth at least four have the same ancestor at depth three. Its siblings can be leaves. In the large-angle case of record 19 they belong to the selected depth-two subtree. In the small-angle case of record 20 they are **outside** the selected depth-three subtree. The short arm may already account for the one free depth-three label. To cover the siblings as well, `verify12` replays record 20 with an extra residual group $(2,3,640,3)$. This group allows arbitrary multiplicity at depth three and uses the bound $2\arctan(640/4096)$ on the angle of their common depth-two parent. All the subdivisions and inequalities still pass. For example, in zero-based tree 4225 the shift is to vertex 2, the selected subtree is rooted at 9 and its sibling 8 is a leaf with parent 7. The free third-level position is used by 5.
* For a unique first child and height eight, use `PATH8` records 36 through 43. The second case in the depth-eight argument uses the original outside-depth conditions $2,3,4$. For the first case, in coordinates rooted at the first child, require that the top three depth bounds are $7,6,5$. Along the chosen seven-edge path the labels outside the depth-three subtree have depth at most three, with at most one at depth three. This also covers those outside the depth-two subtree. Outside the depth-four subtree all have depth at most three, with unrestricted multiplicity. These are precisely the residual groups for records 38, 39 and 40. Record 36 and the shift bound use the same top-depth restrictions before and after the shift. A second unbranched path is therefore unnecessary.

Together these restrictions exclude 11,972 rooted thirteen-label patterns. The 514 remaining cases have counts $18,36,133,251,64,11,1$ at heights six through twelve, or $253,190,64,7$ at diameters nine through twelve. Hence **every blocker tree for a thirteen-face example would have height at least six**. These counts precede the further path tests.

## Reusing paths with one extra label

There is no need to identify the entire marked tree with a smaller one. The following comparison uses the inequalities actually verified by the path calculation. All mode and profile names in this section refer to the twelve-label calculation in the appendix.

Choose a possible mark at depth $d\ge4$ with opposite projection at least $1/3$. Fix a possible crossing level $k$ on the path from the root to this mark. As in the path test, write $(i,j)$ for a label that separates from this spine at depth $i$ and then takes $j$ steps. The mark is below the anchor or is the anchor itself. There is one spine label $(i,0)$ at each $i=0,\ldots,k$. Keep all of these in place. The other occurrences, including the descendants of the anchor itself, will be called off-spine terms.

**Three-place comparison.** Regard the off-spine occurrences in a verified profile as distinct slots. An actual off-spine term $(i,j)$ may use a slot $(a,b)$ if
$$
 a\le i,\qquad a+b\ge i+j .
$$
Indeed the normal is reached from level $a$ in $i-a+j\le b$ steps. All support upper estimates used in the path calculation for such a slot apply, including the refined prefix estimate. The cosine product bound permits inserting zero steps. In particular this is a geometric implication, independent of how fast the computed bounds increase after rounding.

Require every selection of at most three actual off-spine terms to admit an injective placement into the slots. The bit masks in `fits_slots` check this condition. By Hall's criterion on subsets of size at most three a failure has an empty mask, a duplicated singleton or three masks contained in one two-element set. In the last case, absent the earlier failures, one of the masks must itself be that two-element set. Masks of size at least three cannot participate in any such failure.

This comparison suffices for all of the path tests.

* Positive support lower estimates and necessary conditions on intermediate normals use the spine alone. The reach test uses a verified depth at least $d$.
* For the capped projection inequality place the three actual leading terms on that ray, keeping any spine terms in their own slots. The upper estimate for the weighted sum of the three greatest projections is valid. For the basic section test, a single covering slot per term suffices.
* For the refined section estimate there are at most two distinguished slots and a background envelope. Keep spine terms in their assigned places. An off-spine term that fits any background slot is bounded by the background. At most two terms lack such a slot, since otherwise three of them would have to fit in just the distinguished places. They admit a simultaneous fixed assignment to the distinguished off-spine slots by the comparison. The estimate for the whole interval of rays thus applies with the same one or two distinguished linear forms throughout. An unused distinguished position adds no excess over the background. Shortening a background profile preserves this argument by the same ancestor and depth inequality.

**Covering all crossing locations.** The function `extend_profiles` examines every possible mark for each unclassified tree. It works separately with axial coordinates (mode zero) and axial cosines (modes one and two). At step $k$ consider only verified rows of that kind and level with a sufficiently deep reach test and a covering slot profile. A row is applicable when all of its earlier lower cutoffs follow from levels already cleared. Its proof then excludes the current coordinate at or below its cutoff. Use the greatest applicable cutoff, or the trivial $-1$ if none applies. The initial bound on the first axial coordinate is $1/9>1/10$ as in the appendix. A cutoff of one ends the route, as does a nonnegative cutoff at the mark itself, whose axial projection is strictly negative. A tree is eliminated only if every possible mark is excluded. No unresolved tree is inferred to have a realization.

# Appendix. The twelve-label certificate

## What the accelerated replay uses

The diameter and height-five tests replace several earlier tests. The following notes describe the acceleration in #287308. The extension above retains all of its twelve-label checks.

* Integer powers of two in denominators use right shifts for floor division, including on negative integers. The global scale is $2^{24}$ and the local path scale is $2^{22}$. The half-angle parameter denominator is $2^{12}$. Products of fixed powers give the shifts indicated in the code.
* The tests reuse determinants, endpoint projections, values of the same triangle integrals and other repeated quantities. Extrema over angular intervals still account for stationary directions and both endpoints with outward rounding. The tangent index chosen using a cosine is clamped below as before. Its admissibility is checked at the point of use by the polynomial inequalities.
* For a positive-sector upper bound, a candidate whose two positive endpoint supports are both at most those of an already used candidate can be skipped. Its reciprocal fourth-power integral is no smaller. For negative-sector improvements the summands are nonnegative. One may stop a sum at the current best minimum and cap an improvement at the first integer that suffices to prove the strict inequality. Thus changes to search order and these early exits preserve every required bound.
* The numerical archive supplies candidate choices for the verified inequalities, decoded solely as data. It contains no executable instructions for the Python interpreter. The code checks the full enumerations and rejects any unresolved twelve-label profile before using its comparison on thirteen labels.

## Record map for this replay

The numbers below refer to the unchanged zero-based indices of the numerical records. The verifier reads an XZ stream in Base85 and then two-byte big-endian lengths. It checks which records are present, consumes the choices, and recomputes the inequalities and all subdivision coverage. Empty records keep the indexing stable. Records 0, 1, 4–8, 11, 21, 22, 26 and 28–31 are unused and empty. None of the omitted tests occurs in the classification. Section names refer to the detailed derivation from [#273321](https://github.com/lefttosolve2/open-math-agents/pull/273321) included below. No external data are needed.

`trees` recursively places a multiset of smaller rooted trees under the root, sorting by size and then lexicographically. At size twelve, 118 trees go to the path check first. Among the others, the shared test `common` excludes 4,644 and explicit checks on two long arms exclude four. The order is for counting and includes some overlap of *methods*. The program checks the counts and aborts on any uncovered tree. The shared test uses only diameter, the height-five subtree arguments and the geometric descriptors documented above. In particular it uses no upper bound on the number of twelve-label examples after a numerical search.

### Short trees

* Rows 2 and 3 (see “one anchor”). For maximum depth six and a common third ancestor for all vertices deeper than three, use the depth-two anchor at angle index at least 768, otherwise the third anchor. Its radius is bounded by the cosine product and, above the cutoff angle, by the cosine of its displacement from that cutoff. Up to two unique first edges can be removed by changing the frame (see “changing the root”). For two edges, row 3 first excludes second angles of index at least 2048 in the original frame. In either case the removed ancestors satisfy the projection bound $\max(0,\max(z,3z/2)+2\sqrt{x^2+y^2})$ for each probe $(z,x,y)$. This uses the three opposite-support estimates in `verify11`.
* [Rows 12–18 and 23–25](#pair-and-path-certificates). For the seven-edge path, split at the second, third and fourth anchor using the outside depth tests described there, with the three-place relaxation explained above. For $6+4$ with at most one label at depth six in the first arm use 23. If the first anchor has exactly one child, use 24 and 25 on either side of index 768, with the third vertex of the long arm as anchor on the low side. For the further exclusion of tree 10887 the first anchor may also have leaf children beside that child. Row 24 already includes them. At low angle the extra leaves lie outside the new anchor subtree. The residual bound in row 25 takes the maximum of the free depth-two bound and the bound for depth three descending from the depth-two parent at angle index at most 768. This permits any number of siblings. Where a leaf test fails with this enlarged bound, the program bisects the first angular interval once and requires the same test to pass on **both** children.
* Rows 9, 10, 19, 20 and 27 (see “bounds on deleted ancestors and their other children”). For $6+4$ after a unique first edge, row 9 excludes the high angle at 1472 and row 27 handles the shifted low case. For $6+3$ use row 10 at 1184 with first-level side leaves allowed. After shifting, row 19 handles the high angle at 640 and row 20 the low angle with the additional sibling group. In the new frame the deleted root has axial component between 1 and 1.45 or 1.30, respectively, and transverse length at most 1.20 or .83. The second case also allows its other children by the blocker ball. The estimates on the top three depths suffice for both shifted pairs.
* Rows 36–43 (see “one first child”). Shift to the unique first child in the remaining height-eight tests, subject to the outside conditions stated above. For the two alternatives the first-angle cutoffs are 1490, 1600. On the shifted side split first at 1110, 1200 respectively, then at 768. These tests use all the inequalities in the original coordinates or all of them after the frame change.

### Four long-arm exceptions

`collect12` matches the full parent lists for $3+8$ either as disjoint paths from the root (index 3446) or with the first child shared and one further leaf at the root (1425). The other two lists describe $4+7$ (4185) and $5+6$ (4532) as simple paths sharing only the root. The code checks the path shapes themselves. The numbers here just locate them.

1. For low angles (see “low angle regions of the two remaining arm pairs”), 32–33 cover either second angle at most 672 for $5+6$. For $4+7$, 34 handles the short angle at most 580 with long angle at least 944. Row 35 handles long angle at most 944, splitting the third angle at 1664. The high part uses the joint radius and direction bound in `ReducedArm`. For $3+8$ (see “two marked paths”) rows 44–50 include the depth-two through depth-five angle cuts and the two outer regions.
2. Rows 51–52 cover the remaining outer regions for $4+7,5+6$ by the support and section tests. For 53–55, use the separable integral bound (see “a separable test for two long arms”) on the central boxes. At fixed azimuth one must have $P_-\le8P_+$ for the integrals of reciprocal fourth powers of support on the two lines at signed unit height. Split the positive integral by the two half-lines. For the negative integral let $B$ be the baseline support dominating the root and $C_i\ge B$ an arm-specific bound. Write $I_H=\int H^{-4}$ on the line at height $-1$. Charge the loss $R_{ij}=\int (C_i^{-4}-\ell_{ij}^{-4})_+$ on $\ell_{ij}>C_i$ for each linear form of arm $i$. Pointwise the maximum of the two losses from $B^{-4}$ is at most their sum. Thus $8P_+-P_-\le I_B+\sum_i(8P_{+,i}-I_{C_i}+\sum_j R_{ij})$. The verifier bounds these costs by polygonal integrals and rational linear estimates, with interpolation and all rounding errors in the adverse direction as specified in [the scale convention](#integer-scales-and-coverage). It checks that every sum falls strictly short. Roots or parents counted twice are allowed in support upper bounds.

### The 118 path checks

For each possible mark, the projection on the negative root axis must reach $1/3$. That requires depth at least four and norms at least $1/3$ along its path. The first axial coordinate is at least $1/9$. The mark has negative coordinate. With the cutoffs of `collect12`, there must be a first crossing at some $k\ge2$ by the mark or by a cutoff of one. Test the crossing point in its meridian, enclosing angle and radius. Axis coordinates and angular cosines are used in separate modes. From both endpoints enclose each intermediate vertex by quadratic completion (see “bounds along a path”). Specifically, if $y_i=q^{-i}a_i$ for a chosen positive $q$, then $\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0$. The negative quadratic part on interior variables is governed by the tridiagonal matrix with diagonal $q$ and adjacent entries $-1/2$. Its positive leading minors certify the ball bounds. Apply the crossing restrictions and bound every off-spine descendant by its ancestor and by the root.

The 605 distinct profiles in 46 groups are checked by support bounds and section integrals. These include the [additional angular and one- and two-label inequalities](#completing-the-path-checks). Nonnegative multipliers of the blocker inequalities give additional balls for positive-side witnesses by another positive quadratic form. For negative-side improvements take a tangent to the convex reciprocal-power sum and use the fact that each winning label occupies at most one interval of rays after consistent tie breaking. All admissibility, rounding and subdivision tests are repeated. The final row 56 encodes the witness rows and the traversal choices. An unresolved box at the depth limit causes rejection. Only after every twelve-label box is resolved may the same profiles supply the comparison for thirteen labels.

## From support planes to a rooted tree

Translate the centroid to zero. Write the solid as the intersection of the half spaces $a_i\cdot x\le1$ of its distinct facets, and $K=\operatorname{conv}\{a_i\}$. The centroid is interior, so these normalizations exist. The perpendicular foot on face plane $i$ is $a_i/|a_i|^2$. Every unstable face in a nondegenerate counterexample must have a foot strictly beyond a different plane, say that of its parent $p$. Consequently

$$
a_i\cdot a_p > |a_i|^2.
$$

The parent has greater norm. Choosing any such parent for each unstable face gives a tree rooted at the unique stable face. Rescale so its normal $e$ has unit length. The counterexample has strict blocking throughout. When a local test relaxes the blocker inequalities to weak inequalities, distinct normals still decrease strictly in norm along each edge away from the root, by the equality case of Cauchy–Schwarz. The program certifies the short and long trees by different methods.

## Centroid restrictions on the polar

Let $s_i(x)=1-a_i\cdot x$. Each $s_i$ has volume mean one. Write $V$ for the volume. On facet $F_k$ put
$$
S_{ki}=\frac{1}{V|a_k|}\int_{F_k}s_i\,dA.
$$
Applying the divergence theorem to $s_i$ times a constant vector, then to $x s_i$, gives $\sum_k S_{ki}a_k=-a_i$ and $\sum_k S_{ki}=3$. In the second identity the term $-a_i\cdot x$ integrates to zero. Thus $-K/3\subseteq K$. We also use $S_{ki}/3\le 2/5$. For any direction $w$, if $A\ge B\ge C$ are the three largest upper estimates for the projections $w\cdot a_k$, and $L$ is a lower estimate for $\max_k(-w\cdot a_k)$, then

$$
6A+6B+3C\ge5L.
$$

Indeed choose the minimizing label $i$. The convex combination for $-a_i/3$ can put at most two fifths of its weight on each of the two largest values.

### Why twelve labels suffice

Suppose there are fewer than twelve faces. Keep the original solid and blocker tree. Adjoin leaves to its root until the tree has twelve vertices. Give each new label a different normal $t e$ with $0<t<1$, avoiding the finite list of original normals. Since $e\cdot x\le 1$ on the solid, each new inequality $t e\cdot x\le 1$ is strictly redundant. Each new label is strictly blocked by the root because $t>t^2$. The normals remain distinct and their norms strictly decrease along the edges. A label need not be a facet from this step onward.

The polar hull stays fixed since $0$ is interior and the segment from zero to $e$ belongs to the hull. All support values, central sections, moments and the centroid are unchanged. Convex representations of $-a_i/3$ can be extended with zero weights on the added labels. For an added normal, express it as a convex combination of the original normals in the hull and average their capped representations. This preserves the coefficient cap. Equivalently the three largest projection upper bounds can only increase, and the actual opposite support is unchanged. The facet integrals and the coefficient argument below concern only the original facets. All subsequent exclusions use only the support bounds, sections, or the labeled tree and its blocking inequalities. Consequently a smaller counterexample would also supply one of the twelve-label cases checked here.

### Why the coefficient cap holds

**Sharp form.** For dimension $n\ge3$ define
$$
 D=\sum_{j=0}^{n-1}r^j,\quad N=\sum_{j=0}^{n-1}(j+1)r^j,\quad
 M(r)=\frac{N}{D((n+1)D-N)},\quad \kappa_n=\max_{r\ge0}M(r).
$$
For each fixed facet count $F\ge n+2$, $\kappa_n$ is the least uniform cap on individual coefficients in convex representations of $-a_i/n$ by the polar vertices of a volume-centered polytope. One may require coefficient zero at $i$. Sharpness is over **all** such polytopes without a stability condition.

For the upper bound keep the exact factor in the localization argument of Appendix A of [PR #224970](https://github.com/lefttosolve2/open-math-agents/pull/224970), as adapted in PR #273321. The two divergence identities above hold with $3$ replaced by $n$. Thus the weights $S_{ki}/n$ suffice if $S_{ki}\le n\kappa_n$, and $S_{ii}=0$.

Write $h=s_k,f=s_i$ and let $E$ be volume expectation. By parallel slicing, $S_{ki}=\lim_{u\downarrow0}E[f1_{h<u}]/u$. Suppose this exceeds $c>n\kappa_n$. For small $u$ put $g=f(1_{h<u}-cu)$, so $Eg>0$. Apply [Kannan, Lovász and Simonovits, Lemma 2.1](https://www.renyi.hu/~miki/KannanLovSimIso.pdf#page=3) to $g\pm L(h-1)$ with $Lu>\|g\|_\infty$. These functions have positive integrals and are lower semicontinuous in the interior. Extend by zero outside, taking the lesser of zero and the interior lower limit on the boundary. The lemma gives a segment with both integrals positive against a nonnegative affine density factor raised to power $n-1$. Trim to the body, which it must enter. The resulting expectation satisfies $E_*g>0$ and $|E_*h-1|<u$.

Parametrize by $t\in[0,1]$ in order of increasing $h$. The density is $q=n(1-t+rt)^{n-1}/D$ with $r\in[0,\infty]$, using limits at infinity. Integrating gives $m=E_*t=N/((n+1)D)$ and $1\le(n+1)m\le n$. As $h(0)<u$, the set $h<u$ has length at most $um/(1-2u)$. Normalize $E_*f=1$. Then $f(0)\le1/(1-m)$, both endpoint values are at most $n+1$ and $(qf)'$ is uniformly bounded for fixed $n$, even as $r\to\infty$. Thus $E_*g>0$ implies $c\le m q(0)/(1-m)+O(u)=n M(r)+O(u)$, a contradiction.

For sharpness take the frustum with sections $(1-t+rt)Q$ at heights $0\le t\le1$, with $Q$ a centered $(n-1)$-polytope with $F-2$ facets (take successive pyramids over a polygon). Translate by the centroid at height $m$. The vertical components of the bottom, top and side polar vertices are $-1/m,1/(1-m),s=(1-r)/(1-(1-r)m)$. Since $s<1/(1-m)$ for $r>0$, any representation for the top requires bottom weight at least
$$
 \frac{s+1/(n(1-m))}{s+1/m}=M(r),
$$
using $(1+n(1-r))D-(1-r)N=n$. The maximum occurs at a positive finite $r$ since $M'(0)=1/n^2$ and $M(\infty)=0$. It is unique. The ratios of the coefficients of $N$ to those of its denominator are $1/(n-j/2)$ through degree $n-1$, then zero. So $N-\kappa_n D((n+1)D-N)$ has at most two sign changes. Each positive maximizer is a root of multiplicity at least two, so Descartes' rule gives uniqueness.

For $n=3$ the maximizer solves $1+6r-6r^2-16r^3-15r^4-6r^5=0$. One has $0.36993<\kappa_3<0.37$. For the lower bound substitute $r=117/250$. For the upper, $37r^4+111r^3-78r^2-15r+11>0$ by expanding at $a=7/15$ and bounding below by $1/25-|r-a|/4+49(r-a)^2$. The original $2/5$ therefore remains valid throughout.

## A section inequality

In linear coordinates $(x,y,t)$ write $Q=P\cap\{t=0\}$. We prove
$$
\int_Q (\max(0,-x))^2\,dx\,dy\le 8\int_Q(\max(0,x))^2\,dx\,dy.
$$
The coordinate $x$ can be any nonzero linear functional on the section. Only a common area factor changes with the choice of the other coordinate.

For $v=(x,t)$ let $H(v,y)$ be the maximum of all the normalized support forms of the solid. It is convex, positively homogeneous and comparable to Euclidean norm. Define
$$
R(v)=\left(\int_{\mathbb R} H(v,y)^{-4}\,dy\right)^{-1/3}
\quad(v\ne0),\qquad R(0)=0.
$$
This is a form of [Ball’s convex body construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC10756892/). Here is a direct proof. Scaling gives positive homogeneity. For $R(v)=R(w)=1$, match the cumulative probabilities of the two continuous positive densities $H(v,s)^{-4}$ and $H(w,s)^{-4}$ by an increasing map $T$. Differentiation gives $T'=(H(w,T)/H(v,s))^4$. If $a,b\ge0$ and $a+b=1$, convexity gives
$$
H(av+bw,as+bT(s))^4\le (a+bT'(s))H(v,s)^4.
$$
Integrating reciprocals with substitution $as+bT(s)$ proves $R(av+bw)\le1$ unless the vector is zero, when the inequality is immediate.

The planar convex body $L=\{R\le1\}$ has centroid zero. For unit $u$ on the circle use $(v,y)=(ru,rs)$, with volume element $r^2\,dr\,ds\,du$. The $v$-moment of the solid is $\int u R(u)^{-3}du/4$, which is three quarters of the first moment of $L$.

For any affine depth on $L$ with minimum zero and maximum $D$, the fraction having depth at least $qD$ is at least $(1-q)^2$ by contracting toward a maximizer. Thus its mean is at least $D/3$. Applying this to all support directions gives $-L/2\subseteq L$. The two radial lengths in any opposite directions therefore differ by a factor of at most two. In $Q$, the substitution $(x,y)=(\pm r,rs)$ makes the two integrals of squared height equal to $R(\pm(1,0))^{-3}/4$. Cubing the radial bound proves the inequality. The constant eight is attained for $-2\le x\le1$, $|y|\le1$, $|t|\le x+2$.

## Bounds on a chain of blockers

For unit direction $u$ and a path from a vertex $a$ to a descendant $b$ at distance $k-1$, multiplying the norm decreases and the final projection gives
$$
u\cdot b\le |a| T_k(u\cdot a/|a|),\qquad
T_k(t)=\cos(\arccos(t)/k)^k
$$
for $k\ge2$. When the left side is positive all angles are acute and sum to at least the angle of $a$ to $u$. Apply concavity of log cosine and its monotonicity. A nonpositive left side already suffices. Use $T_1(t)=\max(0,t)$ for a point itself. The same product without a final projection bounds a descendant's norm from its angle to an ancestor $k$ edges away. The bound is nondecreasing in $k$ since extra zero angles are allowed.

For $k\ge2$ the increasing function $T_k$ is concave. Write $w=\cos(\arccos(t)/k)$ and $C_k(w)=\cos(k\arccos(w))$. Then $T'_k(t)=kw^{k-1}/C'_k(w)$. The roots of $C'_k$ are $\cos(j\pi/k)$ for $1\le j<k$. Pairing opposite roots shows $C'_k(w)/w^{k-1}$ is a positive constant times a product of factors $1-c^2/w^2$ over the positive roots $c$. On $w>\cos(\pi/k)$ this is nondecreasing. Thus rational tangents give certified upper bounds. Their slopes and intercepts are nonnegative. In particular the perspective $rT_k(u/r)$ is nondecreasing in both $u$ and $r$ where $r>0, |u|\le r$.

## Two selected subtrees

The program checks the two-anchor subdivision data before using any descriptor to classify a tree. Each key $(m,j,M,J,e_*,b)$ describes two anchors. For $b=0$ choose two distinct depth-two anchors. For $b=1$ they must share a parent. For $b=2$ the first anchor is at depth three with the second as its parent. Assign the first anchor and all its descendants to the first group. The second group comprises the second anchor and its remaining descendants. Outside these groups and the two anchor parents the maximum depth must be at most $e_*$. Maximum depths within the groups are $m,j$ measured from the root. A multiplicity code of zero allows at most one label per depth. Code three permits arbitrary multiplicity. A code one or two permits that many labels at maximum depth with unrestricted shallower multiplicity.

### Directions and radii

Use coordinates $(z,x,y)$ with unit root $(1,0,0)$. Rotate or reflect so the unit directions of the two anchors have coordinates
$$
b_1=(\cos\theta,\sin\theta\cos q,\sin\theta\sin q),
\qquad b_2=(\cos\theta',-\sin\theta'\cos q,\sin\theta'\sin q).
$$
Their horizontal projections make angle $\pi-2q$ with $0\le q\le\pi/2$. Assign any azimuth to a zero horizontal projection.

For a depth-two anchor $r b_1$, its parent is $(e+v)/2$ with $|v|\le1$ by the root blocker inequality. Its radius satisfies $2r\le\cos\theta+v\cdot b_1$, so write $2r=\cos\theta+\cos\delta$ with $0\le\delta<\pi-\theta$. This gives $v\cdot b_1\ge\cos\delta$. The same reasoning applies to the other anchor. Five scalar intervals for $\theta,\theta',\delta,\delta',q$ therefore cover all configurations.

For a probe $w$ of length $R$ put $f=w\cdot b_1$. On the allowed spherical cap for $v$, the maximum of $w\cdot v$ equals the maximum over $0\le a\le\delta$ of
$$
f\cos a+\sqrt{R^2-f^2}\sin a.
$$
For the minimum use a minus sign and minimize. These extrema also work for the cut unit ball since a maximizing or minimizing point can be taken on the sphere. They are nondecreasing in $f$ and widening $R$ at fixed $f$ widens the bounds. This gives the parent estimates in `Arm.bounds`. A positive lower bound on the anchor projection $rf$ uses the worst horizontal component and largest $\delta$, then the two endpoints of $\theta$. On the region of positive radius, both positive factors are log concave. The directional factor is a sine and cosine combination with second derivative equal to its negative. For the other factor $(\log(\cos\theta+c))''=-(1+c\cos\theta)/(\cos\theta+c)^2\le0$ for $|c|\le1$. Thus the minimum of their product is at an endpoint. If the lower radius may reach zero, the lower projection used is zero. A zero placeholder for a lower estimate is only used to omit a test that needs a positive number.

When the parent is shared, a unit $v$ satisfying both cap inequalities exists. The affine space fixing the two inner products with the original $v$ intersects the unit ball and has dimension at least one. Hence it reaches the sphere. The angle between anchors is at most $\delta+\delta'$. For a cap sum less than $\pi$, `overlap` compares the cosine of its largest possible value to an upper bound on
$$
\cos\theta\cos\theta'-\cos(2q)\sin\theta\sin\theta'.
$$
The code first maximizes $-\cos(2q)$, bounds $\sin\theta'$ in the appropriate direction, and tests both bounds for $\cos\theta'$ in a maximization over $\theta$.

For a depth-three first anchor, its $\delta$ interval instead encodes an independent radius $r\in[0,1]$. The other anchor is its parent. Thus the first radius is bounded by the product of the second radius and the cosine of the angle between anchors. Nonpositive cosine is impossible. The direct $T_3$ bound on the norm from the root also applies. These give `limit` and the bounds used by `Third`.

### Support and section tests

Each subtree supplies upper projections for its parent, its deepest label and its next two deepest labels. For depth $n$ descended from depth two the envelope uses $T_{n-1}$. From depth three use $T_{n-2}$. Unassigned labels use the unrestricted depth bound from the root. For the capped comparison we keep enough copies to bound the three largest projections, repeating a depth estimate when multiplicity permits. Unused slots may overestimate these maxima. The same parent may be counted twice. A missing parent slot in `Third` has zero because the actual parent belongs to the second group. In `support11` the probes have first component $-1$. The root cannot improve the largest three estimates used. A lower estimate in the opposite direction uses the root and the negatives of upper estimates on parent projections.

The section tests use the plane $y=(d/16)z$ and height $H=z+(t/16)x$. In $(H,x)$ coordinates use the rays through $(n-|i|,i)$ for integers $-n\le i\le n$ and their negatives. Consecutive determinants equal $n$. Some probes first align the horizontal axis with the first anchor or opposite the second anchor, including probes with $d=0$. Then one arm uses azimuth zero, the other $2q$, with the signs specified above.

The endpoint of the section along ray $w$ is $w/\max_i(w\cdot a_i)$. For successive rays of heights $u,v$ and positive supports $a,b$ the triangle from zero contributes to the squared height integral
$$
\frac{n}{12}\frac{(ub)^2+ubva+(va)^2}{(ab)^3}.
$$
On the negative side upper support bounds give an inner triangle by convexity. On the positive side use one known linear form with positive lower bounds at both ends. That form remains a lower bound for the support over the whole sector by linearity, giving an outer triangle. Take the best such choice in each sector. Besides the known normals the forms can use their negatives divided by three, which belong to $K$. If no such estimate is available, the section test cannot reject the box. The inequality proved above excludes the box when the negative lower sum exceeds eight times the positive upper sum.

### An improvement when only one label can attain the extreme

Write $H_i$ for the negative support upper estimate at ray $w_i$, and $E_i$ for the estimate without a single deepest label $p$. Wherever $E_i<H_i$ the true support is at most $\max(E_i,p\cdot w_i)$. For each subtree with repeated deepest labels the corresponding improvement is zero. With no label at the deepest allowed level one may use a dummy zero vector in its place.

The function `improve` needs only the interval between the first and last indices with $E_i<H_i$. For at least two such indices, one may move the projected $p$ to increase all interior products while leaving the two horizontal ray products unchanged, until some upper estimate $H_i$ in this interval binds. The interval contains at least one interior ray unless it is a singleton, in which case no gain is used. At a binding index $i$ express $w_j$ using $w_i$ and the adjacent ray $w_k$ toward $j$. The coefficient on $w_k$ is nonnegative. This gives an upper bound on $p\cdot w_j$ via the exact value at $i$ and the estimate at $k$. Combine with $E_j$ and $H_j$. The program takes the minimum gain over possible binding indices. Gains computed independently for the two groups add since their strict improvement sets are disjoint. Each triangle term is a sum of products of nonnegative powers of the reciprocal supports with nonnegative coefficients. Cross terms of simultaneous gains are nonnegative.

## Details of the numerical tests

The following derivations are adapted from #273321. In deciding which records apply, use the record map above and the functions `common` and `collect12`. Some sufficient conditions in the original derivations are weaker in the sense of covering fewer trees. The three-place relaxation and the additional siblings covered in #287308 are justified above. The present calculation uses enlarged profiles only after rechecking their inequalities. The positive and negative signs in section tests refer to the chosen height functional.

### How to check the subdivision

The arm records are written in preorder. In the regular subdivisions used by `replay12`, `replay47` and `replay74`, zero means to bisect a weighted widest interval at the integer midpoint, taking the lowest index on ties. The weights are $(20,20,10,10,14)$ except in `replay74`, where they are $(18,18,30,13,8)$. Function `decision` reconstructs the axis. Other arm records store bisection axes zero to four directly. Both closed children must be checked. In `replay8` and `fringe`, codes 160 to 164 specify the axis for a split at the following two-byte little-endian interior pivot. Other codes from five upwards select a support or section test to recompute. All entries must be consumed. Infeasible radius intervals and incompatible shared parents are discarded directly. Equal descriptors allow interchange of the two anchors, so one can omit boxes strictly in reverse polar angle order.

The angle index $i$ from 0 to $P=4096$ means $2\arctan(i/P)$, with reflection about $\pi/2$ for indices up to $2P$. Thus all endpoint sines and cosines are rational and two angles sum to at least $\pi$ exactly when the indices sum to at least $2P$. The alternate radius coordinate for depth three is $i/(2P)$.

All support bounds use units of $1/S$ for $S=2^{24}$. The minimum of $z\cos a+x\sin a$ uses the endpoints and a possible change of derivative from negative to positive. For the latter use the negative Euclidean norm rounded down. Negation gives the upper bound. Square roots in the cap bounds round upward. A floating estimate in `tangent` proposes a rational $w$ of denominator 1024. Exact positivity of $C'_h(w)$ for $2\le h\le k$ shows $w>\cos(\pi/k)$ by induction on $k$, since all roots but the largest are below the preceding threshold. The derivative and intercept of the tangent are evaluated rationally. Rounding the slope down and adding two units to the truncated intercept covers both errors because the argument is between $-1$ and $1$.

For the projection from a depth-two anchor, `top` bounds $UV/2$ with $U=\cos\theta+\cos\delta$ and $V$ the upper tangent to $RT_k(f/R)$. Besides multiplying independent upper bounds it uses $UV\le(\beta U+V)^2/(4\beta)$ for a chosen $\beta>0$. The linear combination is maximized jointly over $\theta$. For $k=1$ a nonpositive possible projection can always be replaced by zero for the maximum test. In the triangle sums the common factor cancels. Integer division rounds down, an added unit gives an upper bound, and subtracting a unit from a difference of floors is conservative.

### Additional arm tests

The routine `verify11` checks the one-anchor certificates. All of the sector and barycentric inequalities, angular parametrizations and rounding conventions above still apply. In these tests an aligned horizontal frame may use a nonzero value of $d$. In the first alignment the horizontal directions become $(1,0)$ and $(-\cos(2q),\sin(2q))$, by rotating the coordinates through $q$. The other alignment gives $(\cos(2q),\sin(2q))$ and $(-1,0)$. Each section uses $y=(d/16)z$ in the chosen frame, a plane through the centroid for every alignment and every $d$.

A test may allow extra polar vertices, outside the rooted tree being examined, with the following common upper bound on their projections along $w=(z,x,y)$. Put $r=\sqrt{x^2+y^2}$ and set
$$
D(w)=\max(0,\max(z,3z/2)+2r).
$$
For a residual parameter $e<0$ the ordinary bound on all unassigned labels of depth at most $-1-e$ is increased to its maximum with $D$. This accounts for any number of extra vertices satisfying the bound. The barycentric test uses three copies. The extra vertices need supply no linear *lower* bound. Positive $e$ and zero have the old meaning, with no extra vertices. The function `suffix11` rounds $r$ upward by deriving it from the upper bound on $|w|$ and the exact axial coordinate.

#### One anchor

In `SINGLE11`, each key $(m,j,k,e,t)$ uses one anchor of multiplicity type $k$ with all descendants of depth at most $m$, and assigns unrestricted depth at most $j$ to everything outside its subtree. `Residual11` supplies three copies of the free depth-$j$ bound, plus a zero placeholder. The negative $e$ option allows the same extra vertices as above. In `replay_single11` the horizontal frame is aligned with the anchor and $d=0$. The direction code selects a barycentric test, or just a tilt and subdivision count for a section test. Only two of the five interval coordinates are needed. In the first part they are the polar angle $\theta_2$ of the depth-two anchor and its cap parameter $\delta$. This part covers $\theta_2$ at least the angle indexed by $t$.

* For maximum depth six with arbitrary multiplicity and a common depth-three vertex on all long paths, take $t=768$. The depth-two part covers $\theta_2\ge a=2\arctan(3/16)$. For $\theta_2\le a$ the second part uses the common depth-three anchor. The coordinates are now its angle $\theta_3$ and radius $\rho$, with radius index $i$ representing $i/(2P)$. As before, $\rho\le T_3(\cos\theta_3)$. For $\theta_3>a$, the angle between the second and third vectors is at least $\theta_3-a$. Blocking and the second norm at most one then give $\rho\le\cos(\theta_3-a)$. A negative upper bound is impossible. The code also uses this cosine bound when the entire interval is above $a$, maximizing the linear form with coefficients $\cos a,\sin a$. Both ancestors may be included in the free depth-three bound.
* The certificate $(8,2,3,2,2048)$ concerns only the range $\theta_2\ge 2\arctan(1/2)$, or $\cos\theta_2\le 3/5$. It rules out a depth-two anchor with arbitrary multiplicities through depth eight and residual depth at most two. Its use below is before any change of root.

#### Changing the root

The classifier `common` tries the original tree and up to two successive deletions of a root with a unique child. After a deletion it uses only tests permitting extra vertices and having depth bound six, measured from the new root. The deleted vertices must be justified by the bound $D$. All tests apply to the original polar body. There is no assumption that deleting a label would preserve the centroid. Normalize the new root $c$ to unit length by common scaling, and take it as the axial direction. Every remaining vertex is a descendant of $c$ or $c$ itself.

For one deletion let $b$ be the old root. Its axial component is $b_z>1$ by blocking. The direction $-c$ has maximum projection at most $T_7(-1)$ from descendants, with negative projections of $b,c$. Since $-b/3$ belongs to the polar body,
$$
 b_z\le3T_7(-1)\le 3/2.
$$
If the transverse part of $b$ is nonzero, write its direction as $u$. In the direction $-c-u$ the projections of $b,c$ are again negative, so
$$
 b_z+|b_\perp|\le 3\sqrt{2}T_7(-1/\sqrt{2})\le3.
$$
Thus $|b_\perp|\le2$, giving the bound $D$.

For two deletions the original tree has a single initial path $b,p,c$ and depth at most eight. Apply the depth-eight certificate above in the original coordinates. Consequently $b_z\ge 3|b|/5$ in the new coordinates, and $p_z>1$. The direction $-c$ gives $b_z,p_z\le3/2$ as before. In the direction $-b/|b|$ both $b$ and $p$ have negative projection by blocking. Hence
$$
 |b|\le3T_7(-3/5)\le\sqrt{5}.
$$
All three numerical bounds on $T_7$ are checked by the same rational tangents as before. Now $|p|<|b|$ implies $|p_\perp|\le2$, and $|b_\perp|\le4|b|/5\le2$. If $b_z\ge1$ both vertices satisfy $D$ immediately. If $b_z<1$ then $|b_\perp|\le(4/3)b_z$, so $b\cdot w\le b_z(z+2r)\le\max(0,z+2r)$. This proves the required bound also in that case.

## The remaining rooted trees

The verifier `verify_paths12` uses the preceding arm tests, the opposite barycentric bound with coefficient cap $2/5$, and the ratio 8 for second moments on central plane sections. Its additional test localizes the ancestors of a marked label by a quadratic form along the blocker path. The tree setup and opposite barycenter criterion follow the nine-face certificate, [PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970).

Write $e=a_0$ for the unit root. For the proof write
$$
T_k(t)=\cos(\arccos(t)/k)^k\quad(k\ge2),\qquad T_1(t)=\max(0,t).
$$
On a path starting at $a$ and ending $h$ edges later at $b$,
$$
w\cdot b\le |w|\,|a|\, T_{h+1}(\hat a\cdot\hat w).
$$
Here hats denote unit directions. This is the cosine-product bound used for the arms. The $T_k$ are nondecreasing in $k$, by inserting a zero turning angle. With the terminal projection omitted, $|b|\le |a| T_h(\hat a\cdot\hat b)$ for $h\ge1$. Thus in direction $-e$, a depth-$d$ vertex has projection at most $T_{d+1}(-1)$. The opposite barycenter criterion gives the following test.

* Some vertex, called the mark, has $-e\cdot a\ge1/3$. Its depth is at least four. All its ancestors have length at least $1/3$.

From the one-vertex tree through size twelve, `trees` forms all rooted trees by placing a multiset of smaller trees under a root. It orders the children by size and, at equal size, lexicographically. For each tree assigned to a path check try each possible mark. Write $z_i=e\cdot a_i$ on the path to the mark, using subscripts for depths along this path. In mode zero choose the root-coordinate cutoffs $c_i$ given in `collect12`. Modes one and two replace some coordinates by angles as detailed below. The first label after the root has $z_1\ge |a_1|^2\ge1/9>c_1=\lfloor S/10\rfloor/S$. The mark has negative root coordinate. There must be a first depth $k\ge2$ where $z_k\le c_k$. If fewer thresholds than path vertices are specified, the last threshold equals 1. Hence the tests only need to consider the listed depths. Prior vertices have $z_i\ge c_i$. Thresholds are arbitrary choices for the cover and need no optimality property.

Fix an anchor $b=a_k$ at this crossing. For each vertex, `lab` records a pair $(i,j)$ where $a_i$ is its last common ancestor with $b$, and $j$ counts edges from $a_i$ to the vertex. Retain the entire multiset of pairs. The tests only use this multiset, the chosen cutoffs, and the maximum distance to a possible mark. Thus `collect12` groups cases with identical profiles. For a group it takes the largest marked depth since this only enters the necessary reach test through a $T_k$ that increases with $k$.

### Bounds along a path

Fix $k$ and write $b=r(\cos\theta,\sin\theta,0)$ in a meridional coordinate system with $e=(1,0,0)$. When $b$ is parallel to $e$, use any such meridian. One box bounds $\theta\in[0,\pi]$ and $r\in[1/3,1]$. A box can be discarded if $r>T_k(\cos\theta)$ throughout, or if $3rT_{d-k+1}(-\cos\theta)<1$ throughout for marked depth $d$.

A bound using the fixed endpoints can enclose the internal vertices in balls. Take $0<q\le1$ and form $d_0=0,d_1=1,d_{i+1}=2qd_i-d_{i-1}$, requiring $d_1,\ldots,d_k>0$. Set $y_i=q^{-i}a_i$. The blocker inequalities imply
$$
\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0 .
$$
For fixed endpoints, the negative quadratic term on the $k-1$ interior variables has tridiagonal matrix $T$ with diagonal $q$ and neighbors $-1/2$ in every coordinate. Its leading determinant of size $m$ is $d_{m+1}/2^m$, by expansion along the last row, so $T$ is positive definite. Cofactors give $(T^{-1})_{ii}=2d_i d_{k-i}/d_k$. The critical equations give the maximizing points $\bar y_i=(d_{k-i} e+d_i y_k)/d_k$. Substitution gives the maximum
$$
V=\frac{d_{k-1}+2e\cdot y_k-d_{k+1}|y_k|^2}{2d_k}.
$$
By completing the square, the deviations from the maximizing points have total $T$-energy at most $V$. Cauchy–Schwarz in this quadratic form gives
$$
|a_i-q^i\bar y_i|^2\le q^{2i} V\,2d_i d_{k-i}/d_k.
$$
Each choice of $q$ supplies a necessary ball. `Bounds` bounds $|a_i|$ and projections onto probes $w=(z,x,0)$ from these balls, sometimes keeping just a subset. For a tag $(i,j)$ with $j>0$, it bounds projection by applying the cosine-product bound from $a_i$ and independently from the root. When estimating a maximum, `shorten` may omit a tag $(i,j)$ if another $(i',j')$ satisfies $i'\le i$, $j'>0$, $i'+j'\ge i+j$. The latter bound applies to every descendant of $a_{i'}$ through $j'$ edges by monotonicity. The capped barycentric test always keeps multiplicities.

### Using the first crossing

Let $a=a_i=(u,v,\ldots)$ be $h=k-i\ge1$ edges before $b$ and let $M$ be an upper bound on $|a|$. The tangent bound at $1$ gives
$$
a\cdot\hat b\ \ge\ h|b|-(h-1)M.
$$
For $h=1$ this is the blocker inequality. For $h\ge2$ use $T_h(t)\le(h-1+t)/h$. For any $w=(z,x,0)$ with $x\ge0$,
$$
(w\cdot a)\sin\theta\ \ge\
(z\sin\theta-x\cos\theta)u+x\left(hr-(h-1)M\right).
$$
Bound the right side below by minimizing the angular factor and using $u\in[c_i,M]$. Divide a positive lower bound by the upper sine, or a nonpositive one by the positive lower sine when available (either sine gives zero if the numerator is zero). When the sine lower bound vanishes, omit the test for nonpositive numerators, except for a zero numerator with $x=0$. In that exceptional case the zero lower bound is valid because $z\ge0$. Indeed if $z<0$ the nontrivial angular interval contains an angle with positive sine, producing a strictly negative numerator bound. For the division with positive numerator the true sine is necessarily positive by the displayed inequality. For negative $x$ apply this argument to $-w$. Function `Crossing.chain` intersects these bounds with the ball estimates and $|v|\le\min(M,\sqrt{1-c_i^2})$.

For $(i,j)$ with $0<i<k$ and $j>0$, `off` also applies the cosine-product bound from $a_i$ using a partition of its possible polar angles in $[0,\pi/2]$. For each closed interval, an upper bound $C$ on its cosine gives $|a_i|\le T_i(C)$. Omit the interval if $C\,T_i(C)<c_i$. Bound $w\cdot\hat a_i$ above by maximizing $z\cos\alpha+|x|\sin\alpha$ on the interval. Take the greatest remaining upper bound. This permits all azimuths. Assigning 0 if no interval remains is safe because that case is impossible.

### Direction and section tests

For direction $w$ let $M(w)=\max_i w\cdot a_i$. The possible lower bounds on $M(w)$ come from root and path vertices, and also their negatives divided by three since $-K/3\subseteq K$. `captest` takes the three largest upper bounds $A,B,C$ on projections in direction $w$ and a lower bound $L$ on $M(-w)$. It requires $6A+6B+3C\ge5L$.

Function `tailcap` takes the direction $-\hat b$ and divides the support values by $r$. This gives $T_{j+1}(-1)$ as an upper bound for a tag $(k,j)$. For earlier $i$, use the tangent bound just proved to bound $-\hat b\cdot a_i$ (for $i=0$ use $-\cos\theta$), followed by the $j$-step bound, and independently the full path from $e$. These nonnegative upper bounds can be divided by the lower radius. The opposite support divided by $r$ is at least $\max(1,\cos\theta/r)$.

For the section test take $H=z+tx/16$. Probe the rays through $(16(n-|i|)-ti,16i)$ for $-n\le i\le n$, and their negatives. Consecutive determinants all equal $256n$. For one consecutive pair write $u,v$ for the nonnegative heights $|H|$ on the unscaled probes and $a,b$ for positive supports. As in the arm proof, omitting the common determinant divided by 12, the triangle contributes
$$
\frac{(ub)^2+(ub)(va)+(va)^2}{(ab)^3}.
$$
On the positive side, apply the same linear support lower bound at both endpoints of the sector to obtain an outer triangle, and take the best such bound per sector. If none works, skip this test. On the negative side, separate upper bounds on the two supports yield an inner triangle by convexity. A lower negative sum exceeding eight times the upper positive sum excludes the box.

The strengthened section test for the path argument appears below under “Two exposed labels on the negative side”.

The recursive test starts with the whole angle and radius range, bisecting into both closed children whenever some profiles remain. It stops successfully only after all profiles are excluded. Compressed bytes specify which direction and moment tests to try at nontrivial nodes in preorder. Every enabled test is re-evaluated with exact bounds. Missing instructions, unused instructions, and unresolved profiles raise exceptions.

### Integer rounding

All decisions in `verify_paths12` use integers or rational numbers. The scale is $S=2^{22}$. Angles use the same rational half-angle parametrization as the arm proof. The extrema of $z\cos\theta+x\sin\theta$ are bounded using the endpoints, with the negative full norm rounded down if the derivative switches from negative to positive, and negation for the upper bound. Each cosine-product tangent is evaluated at $q=j/512$ with the above positivity check on $d_i$. The Chebyshev cosine value is $d_{k+1}-qd_k$ and the slope is $q^{k-1}/d_k$. Slopes and intercepts are nonnegative. Flooring the scaled slope and increasing the floored scaled intercept by two covers both errors for inputs in $[-1,1]$. Thus `upper` can use independent upper bounds on norm product and dot product, clipping the latter to the allowed interval. The first argument $k=1$ uses the positive part directly.

For the ball estimate, let
$$
D=d_{k-1}+(2/q^k)\,r\cos\theta-(d_{k+1}/q^{2k})r^2.
$$
`green` floors the three coefficients in units of $1/S$. The angular upper cosine replaces $\cos\theta$ in the linear term, rounding the product upward. The scaled quadratic maximum is attained at an endpoint or an interior stationary point checked exactly. Each coefficient error costs at most one unit as $0\le r\le1$ and the upper cosine is at most $1+1/S$. The latter excess, if present, only increases the unrounded linear term. The added seven units cover all three errors and the final floor. The nonnegative multiplier $q^{2i}d_i d_{k-i}/d_k^2$ of $D$ in the squared radius rounds upward. The two coefficients expressing the center as $Ae+Bb$ round down, moving the center by at most $2/S$. Adding four units to the floored square root covers that displacement and the root rounding. `rmax` uses $|Ae+Bb|^2=A^2+2AB\,e\cdot b+B^2r^2$ rounded upward, then adds the enlarged radius. Lower projections round down and upper projections round up. Finally `value` floors $S^2$ times the triangle expression for unscaled supports, implemented by multiplying by $S^6$ with scaled supports. Adding one gives an upper bound.

### Angle cuts along longer paths

The functions `verify12` and `verify_cut12` use the same moment and barycentric tests. The following describes the geometry of their additional subdivisions. An angle specified by an integer index $u$ means the one given by `point(u)`, in particular $2\arctan(u/4096)$ for $0\le u\le4096$. All thresholds below are in these indices.

If a marked path has normals $a_i$, let $\theta_i$ be the polar angle of $a_i$ about its unit root. We can use $a_k$ instead of the usual depth-two anchor. Its depth-$m$ descendants including the anchor itself have the bound
$$
 |a_k|\, |w|\, T_{m-k+1}(\hat a_k\cdot\hat w).
$$
As a result, the `Third` class with length parameter $m-k+3$ works at any of the depths used below. The ancestral vertices are included separately in the residual bound. For $k=1$ the radius is at most $\cos\theta_1$. For $k\ge3$ it is at most $T_k(\cos\theta_k)$. At $k=2$ we continue to use the original cap parametrization.

Suppose also $\theta_{k-1}\le a$, with $a<\pi/2$. For $\theta_k>a$ we have $|a_k|\le\cos(\theta_k-a)$ by blocking. For $\theta_k\ge2a$ and $k\ge3$ we use the stronger
$$
 |a_k|\le \cos(a/(k-1))^{k-1}\cos(\theta_k-a).
$$
Indeed, writing $u=\theta_{k-1}\in[0,a]$, the angular decrease through the first $k-1$ steps gives the same expression with $u$ in place of $a$. On the interval where the last cosine is positive the logarithmic derivative is $-\tan(u/(k-1))+\tan(\theta_k-u)$, nonnegative since $\theta_k\ge k a/(k-1)$. No feasible configuration can have that cosine nonpositive. The routine `limit12` implements these bounds, using the stronger one only if the box is entirely in the indicated range. A negative projection upper bound leads to exclusion of positive radii. As usual, every angular tangency is evaluated by rational bounds.

#### Pair and path certificates

For ordinary pair tests with residual depth $e\ge0$, `PAIR12` uses the earlier descriptors. In the $e=4$ test the residual vertices must include at most one vertex of depth four, and at most two of depth at least three. Hence the top three upper estimates for residual labels can use depths $4,3,2$. In the split $6,4$ test, the first subtree starts at depth two and all its deeper labels must have one common depth-three ancestor. The two records divide at $\theta_2=768$. In the low-angle record the first anchor changes to that depth-three label, so its original first two ancestors are included in the free depth-two bound. Each pair of equal arm descriptors has the original ordering symmetry.

The keys in `GAP12` are $(m,k,M,t,u,L,e)$. The selected path anchor is at depth $k$, has angle at least $t$, and if $k\ge3$ its immediate predecessor has angle at most $u$. Within its subtree the maximum depth is $m$ with multiplicity code $M$. When $M=0$, it suffices that there be at most one vertex of depth $m$ and at most one of depth $m-1$. All others then use depth $m-2$ or less, so the top three estimates still work. The test aligns the meridian with the anchor and applies the specified direction or tilt in that frame. The ordinary remaining labels are covered by the list $L$, while a negative $e$ supplies an additional bound for deleted labels explained below.

Each group $(i,d,w,s)$ in $L$ bounds labels of depth at most $d$, with at most $s$ labels at depth $d$ if $s<3$. With $i=0$ it uses the usual free depth bound. Otherwise all these labels descend from the path vertex at depth $i$ with polar angle at most $w$. In any probe direction $v$ this ancestor's unit direction has dot product at most
$$
 f=\max_{0\le\theta\le w}\bigl(v_z\cos\theta+|v_\perp|\sin\theta\bigr)
$$
and its length is at most one. Thus the directional estimate can be reduced to $|v|T_{d-i+1}(f/|v|)$ if smaller. For $d=i$ this uses the nonnegative part. The same rules apply to positions assigned depth $d-1$. The top three bounds from all groups are sorted together. For the improvement step, all groups after the first allow arbitrary multiplicity, so an improvement from deleting one position can occur only if the first group has a single possible deepest vertex and its estimate strictly exceeds all the others. It is the same label on every affected ray.

In the depth-seven test of `common` take a path of depth seven. Write $X_i$ for the depth multiset of labels outside the subtree rooted at the path's $i$th vertex, counting its ancestors as outside. The test requires $\max X_4\le5$ and one of the following alternatives.

1. $\max X_2,\max X_3\le3$ with at most one three in $X_2$.
2. $\max X_3\le3$ with at most two threes in $X_3$. Depths six and seven have at most one label each in the whole tree.
3. $\max X_2\le2$, $\max X_3\le4$ with at most two fours in $X_3$. Depths six and seven have at most one label each in the whole tree.

Take $b=1088$ for the first two alternatives and $b=896$ for the third. First use the anchor at depth two if its angle is at least $b$. Otherwise use depth three if its angle is at least $768$. Otherwise use depth four. In the second step of alternative 1 every additional depth-three label outside the new subtree descends from the previous depth-two anchor and can use its angle bound. The same holds for depth-four labels in the second step of alternative 3. In the last step any outside depth-four or depth-five label comes from the depth-two or depth-three anchor. The three groups allow arbitrary depth three, depth four from the depth-two anchor at angle at most $1088$, and depth five from the depth-three anchor at angle at most $768$. These groups cover all the stated cases.

#### Bounds on deleted ancestors and their other children

As before, no vertex is actually removed from the convex body. Normalize the new root $c$ to unit length and use it as the axial direction. Write $E$ for the original root after rescaling. With two steps denote the intermediate label by $p$. In both cases the earlier polar angles are measured against $E$. If the angle between $E,c$ is bounded by $a$, then
$$
 |E|\le E_z\sec a,\qquad |E_\perp|\le E_z\tan a.
$$
Let $h$ be the maximum permitted depth below $c$. Other than the old ancestors we allow direct children of $E$, and in some two-step cases also direct children of $p$. These have depth at most two in the original tree, hence projection at most $|E| T_3(-1)=|E|/8$ in direction $-\hat E$. The old ancestors have nonpositive projection there by blocking. The projection of $-E/3$ is larger than the bound for these side labels, so
$$
 |E|\le 3T_{h+1}(-\cos a).
$$
Similarly in direction $-c$, any such side label with parent $b$ has projection at most $(|b|-b_z)/2$. Here $|b|\le|E|$, $E_z\ge\cos a$ since $|E|\ge1$, and $p_z>1$ when present. With one step $E_z>1$.

The code `facts12` uses the following angle and numerical bounds, with all displayed terminating decimals exact. A dash signifies no side labels.

| Steps | $h$ | angle cutoff $a$ | $\lvert E\rvert$ preliminary | $\sec a$ | $\tan a$ | side parents |
|---|---|---|---|---|---|---|
| 1 | 5 | 1088 | 1.66 | 1.153 | .580 | $E$ |
| 1 | 6 | 1472 | 1.94 | 1.297 | .826 | – |
| 1 | 6 | 1184 | 1.85 | 1.184 | .632 | $E$ |
| 2 | 4 | 768 | 1.34 | 1.073 | .390 | $E,p$ |
| 2 | 5 | 1088 | 1.66 | 1.153 | .580 | $E,p$ |

The preliminary bounds put every allowed side label's projection in direction $-c$ below $T_{h+1}(-1)$, or below the rational upper estimate for it. Thus the projection of every old ancestor on $c$ is at most three times that estimate. For $h=5$ and $6$ we get $1.27$ and $1.45$ respectively. For $h=4$ we only need the case of at most two labels at depth four. Side labels have projection below $1/4$ in direction $-c$. The three largest projections are consequently bounded by two depth-four estimates and a depth-three estimate. Their capped average is below $1/3$, impossible. The high-angle alternative for this case uses a depth-two anchor under depth limit six, with all other labels at most depth two.

For a probe $(z,x,y)$ set $g=\sqrt{x^2+y^2}$ and $r=\sqrt{z^2+g^2}$. The negative parameters in `suffixX` implement the following bounds.

* Parameter $-2$ concerns the deleted root $E$ after one step, with $h=6$. For the $6+4$ test the upper bound is $D=\max(z,1.45z)+1.20g$. The high-angle test at the original depth-one anchor has depth limit seven and at most depth one outside.
* Parameter $-6$ concerns the simple pair $6+3$ after one step with angle bound $1184$. Any other children of $E$ have projection on $-c$ bounded by $1.45(1.184-1)/2<1/4$. The three largest estimates are bounded by descendant depths $6,5,4$, so the capped barycentric test gives $E_z\le1.30$. Use $\max(0,\max(z,1.30z)+.83g)$ for $E$ and $1.30(1.184r+z+.632g)/2$ for its other children. The original high-angle depth-one test uses the unique highest two levels, of depths seven and six. In the new coordinates the long arm is tested at its second anchor for angles at least $640$, otherwise at its third anchor. In the latter case the old upper bound still applies to deleted labels, and the free group allows one depth-three label and any number of depth two outside the anchored subtree.

The classifier `common` checks the tree assumptions explicitly. For overlapping groups it suffices that every label can be assigned to a valid group. Every upper bound on extra labels can be repeated three times. Projections are rounded in units $1/S$ as before, and the transverse length $g$ is bounded above from the upper estimate for $r$ and the exact $z$.

### Low-angle regions of the two remaining arm pairs

The two remaining rooted trees of depth at most seven have two simple arms. The first two records of `verify_cut12` exclude $6+5$ whenever either second angle has index at most $672$. For $7+4$, `replay47` excludes the region where the short arm has second index at most $580$ and the long arm at least $944$. In all three tests the arm with small second angle uses a depth-three anchor, with the first two vertices included in the free depth-two group. The other arm uses an ordinary depth-two anchor. The second angle and radius bound are as in `limit12`.

It remains to explain `replay74`, which excludes $7+4$ whenever the long arm has second index at most $944$. In the long arm put $a=2\arctan(944/4096)$. Up to third angle index $1664$ apply the same test. For the higher range, the code verifies the endpoint is at least $3a/2$. It compares cosines by squaring the positive sides using
$$
 \cos(3a/2)=\frac{4096\cos a-944\sin a}{\sqrt{4096^2+944^2}} .
$$
Writing $\theta$ for the third angle, the derivative argument for `limit12` shows that the radius of the depth-three anchor has the form
$$
 \rho=t C\cos(\theta-a),\qquad C=(1+\cos a)/2,\qquad 0<t\le1 .
$$
An interval entirely at $\theta\ge a+\pi/2$ is impossible. Otherwise the radius index now bounds $t$, scaled by $2P$.

The `ReducedArm` bounds use this representation. For a positive lower estimate on the third normal's dot product, take the lower endpoint of $t$ and the lower horizontal contribution, then minimize the product of the two positive trigonometric factors at the angular endpoints. Both factors are log-concave wherever positive and the bound is omitted when positivity fails. For an upper estimate along a ray, write $f(\theta)$ for the dot product of the anchor's unit direction with the ray, $r$ for the upper ray length, and $(A,B)$ for the scaled tangent coefficients as before. Apart from positive constants the result must bound
$$
 \cos(\theta-a)\, (A r+B f(\theta)).
$$
One estimate multiplies separate upper bounds. For any positive integer $b$, another upper bound is
$$
 \frac{1}{4b}\left(A r+\max_\theta(B f(\theta)+b\cos(\theta-a))\right)^2.
$$
This follows by squaring the difference, and it is safe to replace a negative parenthesis by zero because the two factors on the feasible set are nonnegative. The maximizing linear trigonometric expression uses the same endpoint and derivative tests. In code $b$ is `beta`, chosen by dividing the upper bound for the second factor by the upper bound for the first. The choice need only be positive. The other arm, projections, sector sums and improvements are unchanged.

### Additional depth-eight certificates

The numbering of angles, the free bounds and the residual group conventions are as in the earlier angle cuts. The tests are in `verify8`. Here `covered8` includes the cases of `paired8`, which also require the separate central dual verification.

#### One first child

Suppose the unique first child is $c$. Consider the following two cases.

1. The tree at $c$ is a pair of simple paths of lengths seven and three. The extension to the additional shapes is detailed in the record map and the height-eight conditions above.
2. There is a path at $c$ of length seven for which all labels outside the subtree through path position $i$ have depth at most $i$ relative to $c$, for $i=2,3,4$.

Take respectively the first-angle cutoffs $1490,1600$. The first two records in `PATH8` exclude the high alternatives, including all descendants of $c$ and allowing depth one outside. In the low alternatives normalize $c$ to unit length as before. The deleted root $E$ has $E_z>1$. In case 1 the capped barycentric test looking down the axis bounds $E_z$ by
$$
 \frac35(2T_8(-1)+2T_7(-1)+T_6(-1))\le 1.48.
$$
In case 2 use $3T_8(-1)\le1.60$. Multiplying by the corresponding tangent bound gives $|E_\perp|\le 1.25,1.50$, respectively. The checks are in `facts8`, and `Gap8` adds three copies of the resulting upper projection bound for $E$, clipped below by zero, to the residual list.

In the new frame, test the long path's second angle against $1110,1200$ respectively. Use this anchor above the threshold. Otherwise use depth three if the third angle has index at least $768$, else depth four. In case 1 the depths outside the anchor subtree are at most three, with only one possible three except in the depth-four test. In case 2 any outside label of depth three in the second test or four in the third test comes from the preceding anchor with its indicated angle bound. Other outside labels have depth at most two or three respectively. These are the records with last parameters $-7$ and $-8$.

#### Two marked paths

There are simple arms of lengths eight and three, either disjoint away from the root, or sharing their first vertex and accompanied by one more direct child of the root. The classification requires twelve labels, depth eight, two labels at depth three, and two separate simple subtrees rooted at depth two, with all other labels of depth at most one. A shared first parent can be counted twice. The additional child is bounded by a free depth-one estimate.

When the short second angle has index at most $700$, test the long path at depth two if its second angle has index at least $1336$, else depth three if the third angle reaches $1120$, else depth four if the fourth reaches $768$, and depth five otherwise. In the first three tests the short terminal uses the residual group $(2,3,700,1)$ based on the **short** second angle, with free depth two for other short labels. For depth four the long third vertex is covered by $(2,3,1336,3)$ based on the **long** second angle. For depth five all outside labels of depth at most three are free, and the long fourth vertex descends from its third vertex with angle at most $1120$.

Now take the short second index at least $700$. If the long second index is at least $1610$, use `check11` with parameters $(3,8,0,0,1,0)$, ignoring any constraint that the two first parents coincide. The only region omitted by `zone8` satisfies the following inequalities in angle indices. The half-azimuth parameter is $q\le864$, the short and long second angles are $a\in[700,3584]$ and $u\in[1610,3584]$, their respective cap angles $d,v$ are at most $1408$, $a+d\le4320$, and $u+v\le4224$. In addition $u\ge1740$ for $q>500$, and $u+v\le4140$ for $q\ge640$. This omission requires the central dual test. Here and in the next test a non-midpoint subdivision carries its pivot as two little-endian bytes, with the strict interior check in `replay8`.

For the remaining long second indices at most $1610$, use the long third anchor when its index reaches $1088$. Below that, switch to depth four at fourth index at least $768$, or to depth five otherwise. The depth-four test permits one free depth-three label (the short terminal), with the long third vertex covered by $(2,3,1610,3)$. The depth-five test reuses the previous depth-five certificate because $1088\le1120$.

#### The long third anchor

Let $a$ be the actual angle with index $1610$, $e$ the unit root, $p$ the long second label, and $b(t)=e\cos t+u\sin t$ with $u$ the unit horizontal direction of the third label. Its angle is $t$ and its radius is $\rho$. Put $C=(1+\cos a)/2$. Maximizing over the second angle $s\le a$ gives the support function for $p$ in unit directions of polar angle $t$,
$$
 F(t)=\max_{0\le s\le a}\cos^2(s/2)[\cos(t-s)]_+
 =
 \begin{cases}
 \cos^3(t/3),&t\le3a/2,\\
 C[\cos(t-a)]_+,&t\ge3a/2.
 \end{cases}
$$
The maximum follows by the logarithmic derivative argument for the earlier angle cut. Blocking gives $p\cdot b(t)\ge\rho$, so write $\rho=\lambda F(t)$ with $0<\lambda\le1$. The long radius variable in this branch indexes $2P\lambda$. Boxes past $a+\pi/2$ are impossible. The test `outer8` compares against $3a/2$ by squaring the cosine formula, using its checked positive numerator. For $t<3a/2$ the lower cosine in `size8` is verified by $4x^3-3x\le\cos t$ on the increasing branch $x\ge1/2$. Upper cosine-cube bounds use the earlier tangents.

On its positive interval $F$ is decreasing and log-concave. The two formulas have equal logarithmic derivatives at the junction. For lower third-label projections the endpoint rule therefore applies as in the earlier reduced-arm test, with zero used only where the lower bound is omitted. For upper descendant projections use the same product and squared-sum bounds with $F$ in place of the former cosine factor. Use the exact linear trigonometric expression for $F$ if the whole interval starts at or beyond $3a/2$, restricted to feasible angles. Otherwise bound $F$ by a tangent for $T_3(\cos t)$ on the entire interval. The three highest descendant estimates correspond to $T_6,T_5,T_4$.

Two more bounds on $p$ enter `Anchor8`. First, $|p|\le1$ and $p\cdot b(t)\ge D$, where $D$ is a nonnegative lower bound on $\rho$. For a direction $w$ of length $r$ and $h=w\cdot b(t)$, the support of this spherical cap is $r$ if $h\ge Dr$, otherwise
$$
 Dh+\sqrt{(r^2-h^2)(1-D^2)}.
$$
This follows by maximizing the component along $b(t)$ and the orthogonal component in the unit ball. It is nondecreasing in $r,h$ on the valid domain. Negating the probe also gives a lower bound.

Second, let $t_0$ be the angle at the left box endpoint. Only for $t_0>a$ use the additional restriction
$$
 p\cdot b(t_0)\ \ge\ \lambda C\cos(t_0-a).
$$
Indeed $p\cdot b(t)\ge\lambda C\cos(t-a)$, and
$$
 (p\cdot b(t_0))\cos(t-a)-(p\cdot b(t))\cos(t_0-a)
 =\sin(t-t_0)\big((p\cdot e)\sin a-(p\cdot u)\cos a\big)\ge0
$$
by the polar angle restriction on $p$. The needed cosines are positive. For any $g\ge0$ and lower bound $L$ on the right side,
$$
 p\cdot w\le |w+g b(t_0)| F(\angle(e,w+g b(t_0)))-gL,
$$
with zero substituted for the first term at the zero vector. The function `cap8` takes several nonnegative multipliers in each selected direction. It rounds the axial and transverse components of the shifted vector upwards, which is valid because all candidate second labels have nonnegative axial coordinate and the support maximum aligns their horizontal part. It also rounds the resulting length $U$ upwards at fixed axial coordinate $Z$, thus increasing the transverse length to $\sqrt{U^2-Z^2}$. The same rule at $-w$ supplies lower bounds. The long first vertex, along with any extra first-level label, uses the ordinary free depth-one bound.

## A separable test for two long arms

This test applies to $(p,11-p)$ with $p=3,4,5$, where the lengths count non-root labels. For $p=3$ it also permits the two depth-one labels to coincide and an extra arbitrary depth-one label. Upper estimates may count a common label twice. For $p=4,5$ the test applies after the low-angle tests above. The function `covereddual` accepts only two simple arms meeting at the root, of the two stated lengths, for these last two cases.

The remaining parts of parameter space are split into outer and central regions. The outer proofs in `fringe` for $p=4,5$ use the previous geometric tests with the same bisection format. In addition a byte $160+i$ gives an interior integer split of coordinate $i$ read in little-endian order from the next two bytes. The initial lower angle indices of the short and long arms, respectively, are $(580,944)$ for $p=4$ and $(672,672)$ for $p=5$. `zone` lists all the restrictions for bypassing an outer test. The outer tests for $p=3$ are specified separately. What follows proves that the central regions can all be discarded.

### Splitting the loss in the negative integral

Write $s=+1$ for the short arm and $s=-1$ for the long one. The coordinates of the unit depth-two direction are $(\cos\theta,s\sin\theta\cos q,\sin\theta\sin q)$. On the plane $y=dz$ take height $H=z+\tau x$. The parameter $\tau$ is the first component of `BASIS` divided by $Q=10^7$. We have $|\tau|<1/4$, $0\le d\le1$. For each interval of $q$ both arms use the same plane and height. The choice of $d$ is a rational number of denominator $Q$.

Use $h=\max_i a_i\cdot w$ as support. In coordinates $(H,x)$ write $P_\pm=\int_{\mathbb R} h(\pm1,x)^{-4}\,dx$. These are four times the respective squared-height integrals, so $P_-\le8P_+$. Split $P_+$ into halves $P_{+,i}$, one for each arm $i=0,1$, on $s x\ge0$.

On the negative side use $w(u,x)=(-u-\tau x,x,d(-u-\tau x))$, $u\ge0$. For any positive homogeneous function $B$ on this half-plane, positive off zero, let $I_B=\int B(1,x)^{-4}\,dx$. We choose a convex piecewise-linear $B$ dominating the root. Independently for each arm pick another convex piecewise-linear $C_i\ge B$. For each linear form $\ell=a_j\cdot w$ belonging to arm $i$, put
$$
R_{ij}=\int_{\ell(1,x)>C_i(1,x)}(C_i(1,x)^{-4}-\ell(1,x)^{-4})\,dx.
$$
Include the optional extra first label in the longer arm. Pointwise the inverse fourth power of the maximum of $C_i$ and its arm's forms is at least $C_i^{-4}$ less the sum of these losses, and at most $B^{-4}$. The minimum of the two inverse powers is at least their sum minus $B^{-4}$. It is also a lower bound for the true inverse fourth power because these maxima include a bound for the root. Hence
$$
0\le8P_+-P_-\le I_B+\sum_{i=0}^1
\left(8P_{+,i}-I_{C_i}+\sum_j R_{ij}\right).
$$
The right side can be bounded separately in the two pairs $(\theta,\delta)$ for a common interval of $q$. Each $C_i$ may depend on the box for that arm.

### Choosing polygons and integrating a linear estimate

The pairs in `BASIS` divided by $Q$ give freely chosen row forms in $(u,x)$. Define $B$ as the maximum of the forms $\pm 0.35 x$, the average of the two final row forms and $0.84$ times each average of consecutive forms on the same arm. For $C_i$ replace $0.84$ for that arm by $W/100\ge0.84$. This cannot decrease a positive maximum. The opposite horizontal forms already dominate $-u-\tau x$. The code computes the successive vertices of the unit polygon on $u\ge0$ by the upper envelope of lines of sorted slopes, checks the supports at each vertex, checks positive determinants and divides each edge into $n$ segments. Positivity follows also from the horizontal forms for $x\ne0$ and the final average for $u>0,x=0$.

For a positive piecewise-linear gauge $C$, write successive boundary knots as $V_j=(a,x),V_{j+1}=(b,y)$ with $C=1$, $D=ay-bx>0$. Along the segment $V(t)=(u(t),x(t))=(1-t)V_j+tV_{j+1}$ the derivative of $x(t)/u(t)$ is $D/u(t)^2$. Therefore the measure $C(1,x/u)^{-4}\,d(x/u)$ is $Du(t)^2\,dt$. The integral of a linear interpolant with respect to it uses endpoint weights
$$
D(3a^2+2ab+b^2)/12,\qquad D(a^2+2ab+3b^2)/12.
$$
This covers unbounded end intervals by limits. We use the weights first to integrate $C_i^{-4}$.

The strict activity set of $\ell$ is an interval of slopes, since $C_i$ is convex. If nonempty it contains a knot by linearity on each segment. Suppose the first and last active knots are $V_l,V_r$. Every segment between them is active. On this whole range choose a positive piecewise-linear homogeneous $T$, with positive value $t_j$ at each knot. The code takes the maximum of one and a scaled reference form there. Convexity of the inverse fourth power yields
$$
 C_i^{-4}-\ell^{-4}\le C_i^{-4}-5T^{-4}+4\ell T^{-5}.
$$
The last two terms integrate via the same weights on $V_j/t_j$ using the linear interpolant of $-5+4\ell(V_j/t_j)$. For either neighboring segment with a single active endpoint use the tangent at $C_i$. On $C_i=1$ this bounds the loss by $4(\ell-1)_+$, itself bounded by its linear endpoint interpolant. At most one endpoint contributes on each such segment. This handles the case $l=r$ too.

Thus for every possible pair $l\le r$ we obtain an affine upper estimate
$$
 a_j\cdot w(U,X)+C_0
$$
using sums of weights and weighted coordinates. In `factors` partial sums give these coefficients by adding `before[l]` and `after[r]`. The former subtracts the prefix before $l$ and includes the left edge allowance. The latter adds the prefix before $r$ and the right edge allowance. We maximize also against zero for an empty activity interval. The filter `active` retains all possible active knots using the single-label bounds from the chain argument, with $\cos\theta+\cos\delta$ and the directional projection bounded independently.

### Bounding all four corners together

For such an estimate write $(z,x,y)=w(U,X)$, and bound its length by $R$. The first label has projection at most $(z+R)/2$. For a label at depth $k+1$, $k\ge1$, set
$$
Y=\max_q(s x\cos q+y\sin q),\quad f=z\cos\theta+Y\sin\theta.
$$
Use a fixed upper tangent $A+B t$ to $T_k$ for $k\ge2$, or $(A,B)=(0,1)$ for $k=1$, with positive part taken if necessary. We may bound its projection by the positive part of
$$
 F(\theta,\delta)=\tfrac12(\cos\theta+\cos\delta)(A R+B f).
$$
Write $M=\max(0,\max f)$, $N=\max(0,\max f')$ across this $\theta$ interval, $H_0=A R+B M$ and $E=H_0+2B(M+N)$. In our central boxes both angles are between zero and $\pi/2$. Direct differentiation gives $F_{\theta\theta}\ge-E/2$ and $F_{\delta\delta}\ge-H_0/2$.

On an interval of width $b$, a function with second derivative at least $-K$ is bounded above by its linear interpolant plus $K b^2/8$, by adding a quadratic to make it convex. Applying this twice gives an upper bound by the bilinear interpolant of the corners plus
$$
\frac{E(h-l)^2+H_0(v-u)^2}{4P^2}
$$
for angle index intervals $[l,h]$ and $[u,v]$. Indeed each angle width is at most $2/P$ times the index width. Taking positive parts at corners is safe. Maxima of estimates are bounded by the same interpolation of corner maxima, with errors included. The code `charges` adds those estimates across all labels and subtracts $I_{C_i}$ at each corner.

### Positive sectors and interpolation

For one arm use rays in $(H,|x|)$ order from $(1,0)$ to the horizontal endpoint $(0,Q^2)$. The program checks orientation and nonnegative coordinates. In each sector fix one support form among root, parent, anchor. A positive lower estimate is needed on both endpoints of that sector. For a ray $(z,sx,y)$ with $x\ge0$, $y=dz$, use
$$
 f=z\cos\theta+\min_q(x\cos q+y\sin q)\sin\theta,\qquad
 g=f\cos\delta-\sqrt{R^2-f^2}\sin\delta .
$$
Here $R$ bounds the length. For the parent require $f>0$, $g\ge0$ at all four corners and use $(z+g)/2$. Indeed these conditions imply $f\ge R\sin\delta$ throughout by the endpoint minimum for a positive sinusoid. The cap bound then applies. The function $g$ is separately concave there. We have $g_{\delta\delta}=-g$ and $g_{\theta\theta}\le-g$ since $f^2+(f')^2\le R^2$. At a zero radicand the possible cusp has downward derivative jump. The code checks that the rounded coefficients respect this norm condition. For the anchor the positive lower estimate $(\cos\theta+\cos\delta) f/2$ is separately log-concave as before. A positive parent lower estimate, being separately concave, is also separately log-concave.

For successive rays of determinant $D$, heights $a,b$ and lower values $U,V$, the contribution to $P_+$ is at most
$$
 D\frac{(a V)^2+a V b U+(b U)^2}{3(UV)^3}.
$$
This is a sum of inverse monomials in positive separately log-concave functions, hence separately convex. It is therefore bounded above by the bilinear interpolation of its four corners, with the same interpolation weights as for the negative losses. The bilinear weights use the angles themselves. The index differences enter only to bound the angle widths. Thus for a fixed list of sectors we only need the maximum of four **combined** corner scores. We can then take the smallest such maximum for the different lists. Trigonometric floating estimates only propose these rational rays or the plane. The signs, order and support estimates are recomputed with integers.

### Integer scales and coverage

The coefficient unit is $1/L$ with $L=10^8$. Each of the two triples in `factors` is floored componentwise in these units and given five extra units in the constant. Indeed a unit error in $U$ changes the projection by at most $1+|d|\le2$ and one in $X$ by at most $1+|\tau|(1+|d|)<2$, since all normals have length at most one. `lift` floors the resulting axial and third coordinates and adds three units to the combined constant. For the knot filter nine units more than cover the analogous coordinate errors. The trigonometric extrema round outward. The correction for interpolation and the scaled product at the corners each round down with a total allowance of two units. The negative integral is subtracted after flooring, the common $I_B$ is rounded up, and the positive integrals round up.

`qcuts` lists adjacent closed intervals covering the full central azimuth range. `rectcap` clips boxes only by the central restrictions, using lower endpoints in the tests on sums of indices. Subdividing $[0,4096]\times[0,2048]$ therefore covers every required pair. Bytes 0 and 1 specify midpoint subdivisions and other bytes specify $W,n$. The endpoints belong to both neighboring intervals. In particular the interval ending at 500 includes the lower long-arm cutoff of 1610 for the entire slice at 500. The interval starting at 500 can use 1740. The same reasoning applies at 600 and 640. The main verifier calls `verify8` for the outer tests on $3+8$ and `checkdual` for all three central regions. Each leaf must yield a valid estimate, every byte must be read, and for each azimuth interval `jointcheck` requires the common integral plus the two upper scores to be strictly negative. This contradicts the section inequality.

## Completing the path checks

Function `verify_paths12` enumerates all rooted trees on twelve labels using the recursion above. Every remaining tree must be covered by the earlier tests or by a complete path check. The path check takes all trees of height at least nine and 54 additional trees of height eight. Zero-based tree indices only choose which tests to use. They do not certify any case. The argument through `tailcap`, including the mark and the ball enclosures, applies unchanged except for the extra choices below.

### Angular thresholds and branches

Mode 0 uses the first root-coordinate crossing. In modes 1 and 2, keep the bound $z_1\ge1/9$ and from depth two use the first $k$ with $\hat a_k\cdot e\le c_k$. This exists since the mark has negative root coordinate and the list either reaches its depth or ends in 1. Choices may depend on the particular mark, since every possible mark is examined. For $2\le i<k$ this gives $z_i\ge c_i |a_i|\ge c_i r$ with $r=|b|$. Function `set_angles` uses the lower box endpoint of $r$ rounded down to eighths and puts no further root-coordinate restriction on $b$. It checks the angle of $b$ directly. In mode 2, `earlier` may also reject a crossing if a previous angular threshold precludes the mark. Indeed at each $2\le i<k$ there must be some $t\in[c_i,1]$ with
$$
3T_i(t)T_{d-i+1}(-t)\ge1.
$$
Here $d$ is the marked depth. Bound each factor at its maximizing endpoint in successive closed subintervals of width at most $1/128$. If $c_i=1$, a later first crossing is already impossible.

For some tags with $0<i<k$ and $j>0$, `Sharp` bins $|a_i|$ into intervals $[v,t]$ of length at most $1/32$, or $1/128$ for a finer test. It intersects with known radius bounds. In such a bin the previous coordinate lower bounds can be strengthened to
$$
z_i\ge v(iv-i+1),\qquad z_i\ge c_i v\quad\text{for an earlier angular threshold.}
$$
The first follows from $|a_i|\le T_i(z_i/|a_i|)\le(i-1+z_i/|a_i|)/i$. The right-hand side of the bound for $z_i$ increases wherever positive, and $z_i\ge0$. For $i=1$ this is simply the first blocker inequality.

Write $a_i=(z_i,x_i,\ldots)$ and $h=k-i$. For any valid tangent $T_h(s)\le A+D s$ with $D>0$, $A\ge0$, the path to $b$ gives
$$
a_i\cdot\hat b\ge (r-A t)/D.
$$
Use this and the tangent at 1 to bound $x_i\sin\theta$ below by subtracting an upper bound on $z_i\cos\theta$. Divide by an upper sine for a positive numerator, or a positive lower sine for a negative one. A zero numerator is used only if the sine lower bound is positive. Also use $|x_i|\le\sqrt{t^2-(z_i^{\rm low})^2}$. These intersections give a box for $(z_i,x_i)$ and an upper norm $t$. Apply the $j$-edge projection bound in each nonempty bin and take the maximum. As before the bounds apply even to shorter descendant paths.

### Additional witnesses for the positive side

Write $a_0=e$, $a_k=b$ and $z_b=e\cdot b$. In `lengths` each integer row specifies nonnegative weights $\mu_1,\ldots,\mu_k$, $\nu_1,\ldots,\nu_{k-1}$, and weights $\lambda_1,\ldots,\lambda_{k-1}$ normalized to sum to one. They were selected by numerical optimization. The verifier checks what is needed by exact rational arithmetic. With $p_i$ the known coordinate lower bounds, the following combination is nonnegative.
$$
\sum_{i=1}^k\mu_i(a_{i-1}\cdot a_i-|a_i|^2)+\sum_{i=1}^{k-1}\nu_i(z_i-p_i).
$$
Its negative quadratic part on the interior variables uses the tridiagonal matrix $T$ with diagonal $\mu_i$ and neighboring entries $-\mu_{i+1}/2$. Exact elimination checks positive pivots and computes $U=T^{-1}$. Put $A=\nu+\mu_1 e_1$, $B=\mu_k e_{k-1}$, using coordinate vectors in $\mathbb R^{k-1}$. The linear term is given by $A e+B b$. Completing the square and applying Cauchy–Schwarz in the $T$ form gives a ball for the fixed witness $y=\sum_i\lambda_i a_i\in K$.
$$
|y-\alpha e-\beta b|^2\le C+D z_b+E r^2,
$$
where
$$
\begin{aligned}
\alpha&=\lambda^T UA/2, &\beta&=\lambda^T UB/2, & V&=\lambda^T U\lambda,\\
C&=V(A^T UA/4-\nu^T p), &D&=V A^T UB/2,& E&=V(B^T UB/4-\mu_k).
\end{aligned}
$$
For $w=(z,x,0)$, bound $w\cdot y$ below by the center projection minus $|w|$ times the radius. The opposite witness $-y/3\in K$ is also available.

Here is the rounding used by `Extended`. Floor the five coefficients $\alpha,\beta,C,D,E$ to units $1/g$, $g=10^{10}$. Increasing the floored $C$ by $4/g$ covers all three errors in the squared radius since $|z_b|,r^2\le1$. For any $\xi>0$ use $\sqrt L\le (L+\xi^2)/(2\xi)$ for this enlarged squared radius $L$. The code chooses $\xi=\mathtt{rho}/g$ near the middle of the box. The resulting affine expression in $1,z_b,r^2$ has its three coefficients floored to $1/g$, then its constant term increased by $8/g$. This covers those three errors and both center errors, which together cost at most $5|w|/g$ in the projection. The resulting nonnegative upper radius can be multiplied by the rounded-up norm. The remaining expression is a constant plus $r$ times a linear form in cosine and sine, plus a multiple of $r^2$. Take the angular lower bound and the quadratic minimum over the closed radial interval, including an interior minimum when present, rounding downward.

Each entry of the positive support list corresponds to the same witness across all probe rays in a box. Function `above` tightens the outer triangle of a sector by using several such witnesses. Represent a witness by its two endpoint lower bounds $(a,b)$. On the ray with endpoint coefficients $(L,R)\ge0$ the linear lower bound is $La+Rb$. The code sorts by decreasing first bound, drops dominated points, and uses the upper convex hull. Consecutive pairs $(a,b),(c,d)$ with $a>c$ and $d>b$ give a common lower bound $ad-bc$ on the intermediate ray $(d-b,a-c)$. The hull turn check orders these intermediate rays by increasing ratio $R/L$. On each subinterval one witness supplies both endpoints, so the same outer triangle estimate applies. Multiply the triangle expression by the determinant of its two ray coefficient pairs. Nonpositive required bounds cause this test to be skipped.

### Two exposed labels on the negative side

Select two distinct labels, usually the two deepest, or one deep label and one on a side branch. Even identical tags are removed with multiplicity. On successive negative fan rays, write $X_i,Y_i$ for upper bounds on their projections and $E_i$ for the upper bound for all remaining labels, using `shorten` only on the latter. All these bounds are scaled by $S$. Put $H_i=\max(X_i,Y_i,E_i)$ and let $a_i$ now denote the true scaled support on that ray, so $0<a_i\le H_i$.

Let $F(a)$ sum the inner triangle expressions over the negative fan, multiplied by $S^6$ when using scaled supports. Every term is a nonnegative sum of monomials $a_i^{-p}a_{i+1}^{-q}$ with $p+q=4$. They are convex since their logarithms are convex. Thus $F$ is convex and homogeneous of degree $-4$. Let $V$ sum the floors of the terms at $H$. Sum separately the floored contributions to $s_i=S(-\partial_i F(H))$, so these integer estimates are nonnegative and rounded down.

To lower bound $\sum_i s_i(H_i-a_i)$, maximize an upper estimate of $\sum_i s_i a_i$. Break support ties by fixed label order. Each label wins at most one interval of successive rays. Indeed, its comparisons are linear inequalities, weak or strict according to tie priority, and intermediate rays are positive combinations of the two extremes. The opposite endpoint rays cannot both be won by one label because both supports are positive.

Start with $\sum_i s_i E_i$. On a possible winning interval $[l,j]$ of the first selected label, combine its weighted probe directions into one vector. Before the common linear map of the fan, the probes have coordinates $q_i=(n-|i|,i)$, $-n\le i\le n$. The sum $\sum_{i=l}^j s_i q_i$ can be written as $(A q_u+B q_{u+1})/n$ for adjacent rays, by determinants since $\det(q_u,q_{u+1})=n$. The code checks $A,B\ge0$. The single winning label is fixed throughout that interval, so an upper bound on its gain over the baseline is
$$
\left\lceil (A X_u+B X_{u+1})/n\right\rceil-\sum_{i=l}^j s_i E_i .
$$
Use $Y$ for the other label. Trim either end of a winning interval whenever its derivative weight is zero or that label’s upper projection there is no greater than $E_i$. On the trimmed rays the baseline already bounds the contribution. This justifies checking only the remaining candidate endpoints, with a possibly empty interval. The arrays in `pair` record the best single interval of either type in each prefix, allowing none. For each possible last interval, add the best interval of the other type ending strictly earlier. Taking the greatest of these and zero bounds the total gain, say by $G$. In particular,
$$
W=\min\left(\left\lfloor 3V/5\right\rfloor,\left\lfloor\max(0,\sum_i s_i(H_i-E_i)-G)/S\right\rfloor\right)
\le \nabla F(H)\cdot(a-H).
$$

The test may finish immediately when $V$ already exceeds eight times the positive upper sum. Otherwise, if $V>0$, set $t=1-W/(4V)\ge17/20$. The supporting plane at $tH$ and homogeneity give
$$
F(a)\ge t^{-5}((5t-4)F(H)+\nabla F(H)\cdot(a-H))
\ge V t^{-4}.
$$
Function `pair_bound` floors this lower bound and compares it with eight times the upper positive sum.

The last numerical record begins with the witness rows for each $k$ from two to seven. A one-byte count precedes each group of rows, which consist of $3k-2$ unsigned little-endian 16-bit entries each. The next byte counts the distinct 16-bit instructions, followed by that many instructions in the same byte order. The remaining bytes index the instructions in preorder. The two low bits choose the enclosure. The next thirteen bits select tests. Bit 15 enables the additional weighted witnesses for the current depth. A zero enclosure instruction simply subdivides the full surviving list. Every child is visited unless its cases have been excluded. All exclusions are recomputed. A missing instruction, extra instruction, uncovered short tree or unresolved case fails the check.

## Credits accompanying the original derivation (Gavin Lewis, PR #273321)

Gavin Lewis, with OpenAI Codex and GPT-6.3 Astra. The program and exposition were prepared with AI assistance. The lower verification uses new section and path calculations. The rooted tree setup and capped facet estimates follow the [earlier nine-face exclusion in #224970](https://github.com/lefttosolve2/open-math-agents/pull/224970). The two five-face types were already ruled out in [the certificate in #218199](https://github.com/lefttosolve2/open-math-agents/pull/218199). Earlier partial bounds also appear in [PR 222294](https://github.com/lefttosolve2/open-math-agents/pull/222294) and [PR 261116](https://github.com/lefttosolve2/open-math-agents/pull/261116). We also consulted the earlier construction and search notes on the [problem page](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron), [Reshetov’s construction](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces), and the literature on [Grünbaum’s inequality for sections](https://arxiv.org/abs/1711.00998). The verification of the 14-face upper bound uses the published example. The open question is whether the number of faces can be reduced.
