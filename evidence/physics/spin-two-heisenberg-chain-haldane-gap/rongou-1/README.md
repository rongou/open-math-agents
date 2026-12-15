# Spin-two periodic Heisenberg chain — a two-sided gap certificate

For the [stated problem](https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap), take $h_N=\sum_{i=0}^{N-1}\mathbf S_i\cdot\mathbf S_{i+1}$, $\mathbf S_i^2=6$, indices modulo $N$, and $J=1$. Write $E_N$ for the ground energy and $\delta_N$ for the gap to the next distinct energy of the full Hilbert space. The proposed bounds, along even lengths, are
$$
 \boxed{\frac{1}{3600}\le\liminf_{N\to\infty}\delta_N
 \le\limsup_{N\to\infty}\delta_N\le\frac{6041}{25000}=0.24164.}
$$
The argument requires no convergence of the gaps. The lower bound applies from $N=31560$ onward. The upper argument excludes infinitely many even rings with gap at least $0.24164$. These are enclosure claims for review. The interval leaves the value of the gap undetermined.

Run `python -I run.py` under Python 3.12 and NumPy 2.2.6 with assertions enabled. The final line contains the two rational endpoints. Sections I.4, I.5 and II.5 specify the CPU arithmetic and error bounds. Trial construction and search may be approximate. The certificate checks inequalities on the actual data, including all neglected modes and assembly errors.

## What to check first

* **Lower endpoint.** In Part I, the spectral comparison gives an exclusion polynomial. Forty interval signs, including the signs at **314 sites**, give $a_{314}\le .0578/314$. A separate sign in the limiting trial proves $a_n\ge0$. Five twists on six sites and a history trial give the short-time estimate. The new calculation in I.6 uses three energy tests, changes width and time at different rates, and carries the achieved purity through all further doublings. This improves $1/120000$ by a factor $100/3$.
* **Upper endpoint.** Part II gives the three explicit staggered excitations. Equations (1a), (RP) and (2) reduce the argument to positivity on eight sites. We reuse the energy sign in I.3. We requantized the first seven-site columns, generated a new basis with shift 3, and reoptimized 12,976 additional coefficients with ranks $(24,44,44,44,44,44,44,28)$. The full residual test checks all 17 spin blocks. The upper endpoint improves $0.24165$ by $0.00001$.
* **Data.** The program contains numerical proposals for both parts. For each `unpack` array decode Base85 and XZ. Read the indicated number of bit planes of length $n$ in increasing significance, most significant bit first within each packed byte, discarding terminal padding. Undo the signed code $x\mapsto2|x|-\mathbf1_{x<0}$ and multiply by the indicated stride. The first seven-site columns use stride two. All integer arrays enter the calculations described below.

## Sources and modifications

This program and explanation adapt Apache-2.0 contributions to this repository. Substantial portions of the proofs and checking code are retained to let reviewers check both endpoints here. The finite calculations are rerun in this submission.

* [PR 281744](https://github.com/lefttosolve2/open-math-agents/pull/281744) at `360fe3a4863aee21fcf0d5c31a07799fed4b7f1a` supplies the periodic trials, the heat computation, the arguments in I.1–I.5 and the two-purity comparison used in I.6. We replace the final trial length, thermal coefficient, branching and transport parameters, and the infinite iteration estimate. See also the original manuscript by Dong Yuan, Weikang Li, Si Jiang and Qi Ye, *The periodic spin-two Haldane gap*, cited below, in particular its physical ordering and spatial spectrum arguments. Related work includes the [periodic spin-one proof](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026) and Sirui Lu's spacetime bootstrap.
* [PR 294777](https://github.com/lefttosolve2/open-math-agents/pull/294777) at `3b6e52c881bd18838f3c6339ad8e742a1a6410b7` supplies the second pair of witnesses, its original coefficients as a search seed and the corresponding error analysis. Its basis is [PR 289462](https://github.com/lefttosolve2/open-math-agents/pull/289462) at `f3453f8fc4c4f26075332664df3d591fb5ead092`, including the spectral and reflection arguments, recoupling, mixed moments, first witness tables, assembly code and validation. The earlier path implementation at `09bf98d073357ae02de10c83da943e4783ef0b3d` and [PR 265143](https://github.com/lefttosolve2/open-math-agents/pull/265143) at `4a9c2acf1b305f7e9089b0700d08083301f1ce6f` contributed the recoupling routines, initial weights, factors and stationarity construction. See also [PR 241030](https://github.com/lefttosolve2/open-math-agents/pull/241030), [PR 252828](https://github.com/lefttosolve2/open-math-agents/pull/252828) and desk notes 2414310, 2421417, 2540044 and 2618256. Part II changes $b$, the witness data and construction, and the source of the energy estimate.

# Part I. Lower bound

Set $K=4.761248216$ exactly and define

$$
G_N=h_N+NK I,\qquad x_N=E_N+NK,\qquad a_N=-x_N,\qquad F_N(t)=\operatorname{Tr}\exp(-tG_N).
$$

All terminating decimal thresholds in the mathematics are rational. Numerical cutoffs used in the transfer computation are the exact binary64 values passed to the tests. Sections 1–5 establish the inputs for Section 6.

## 1. Physical and spatial spectra

### A stable polynomial and its minor

Use four spin-half strands per site and the isometry sending digit $a=m+2$ to the normalized sum of binary words of weight $a$. The symmetric subspace carries spin two by the ladder matrix elements. Rotate one sublattice by $\pi$ about $z$, changing the sign of each transverse exchange. For a strand matrix $D$ preserving occupation, use the symbol

$$
P_D(x,y)=\sum_{S,T}D_{S,T}x^S y^{T^c}.
$$

Stability means nonvanishing when each variable has positive imaginary part. Products, extraction of coefficients and coefficientwise limits of fixed bounded degree preserve stability, allowing a zero polynomial. For limits one can restrict to a complex line through a putative interior zero on which the limit is nonzero as a polynomial, and use the one-variable Hurwitz theorem. Specialize real arguments by approach from above. The leading coefficient in a variable is obtained by scaling its value at $iR$ and taking $R\to\infty$, so the degree cannot drop for interior choices of the remaining variables. Differentiation then follows from the logarithmic derivative, a sum of inverses of differences from roots in the closed lower half-plane. Its imaginary part is strictly negative in the open upper half-plane. Differentiation followed by specialization extracts coefficients. Matrix composition extracts the product of all middle variables, since an occupied set and the complement of the next one must partition the middle set.

On two neighboring strands the signed exchange is $I/4-|\psi\rangle\langle\psi|/2$ with $\psi=|10\rangle+|01\rangle$. Its heat gate, up to a positive factor, is $I+c|\psi\rangle\langle\psi|$, $c=(e^\tau-1)/2$. This gate and the within-site permutation average have symbols

$$
(x+u)(y+v)+c(x+y)(u+v),\qquad
\big[(x+u)(y+v)+(x+v)(y+u)\big]/2 .
$$

Their Hessians have eigenvalues $(2+2c,-2c,-2,0)$ and $(2,0,-1,-1)$ respectively. A nonzero homogeneous quadratic with real nonnegative coefficients is stable exactly when its Hessian has just one positive direction. Indeed a zero with imaginary part $s>0$ requires a real part orthogonal to $s$ in this form with the same positive squared length. Repeated cycles of the three adjacent permutation averages converge to each site's symmetric projection, since on its orthogonal complement equality in the norm contraction would require a common fixed vector. The sum of sixteen strand exchanges restricts to the physical bond and commutes with site permutations. The finite product formula with the site projections at both ends therefore gives stable symbols and nonnegative entries for the embedded signed heat kernel and individual bond gates.

The following comparison will be used twice. Let $T$ be real symmetric positive definite and block diagonal in occupation. Use a real embedding $W$. Suppose $D_r=WT^rW^*$ has nonnegative entries and stable symbol for every positive integer $r$, with $W$ injective and occupation preserving. In an interior block $k$, suppose the image of a top eigenvector is strictly positive on the $k$-sets. Write $\lambda_k,\lambda_{k,2}$ for the two largest eigenvalues counting multiplicity when the block has dimension at least two. Then

$$
\lambda_{k,2}\le\sqrt{\lambda_{k-1}\lambda_{k+1}}.
$$

For neighboring $k$-sets $S=I\cup\{i\},S'=I\cup\{j\}$ write $U=S\cup S'$, $d_X=D_r(X,X)$ and $c=D_r(S,S')$. Extract $x^I y^{U^c}$, setting unused variables other than $x_i,x_j,y_i,y_j$ to zero. The quadratic is

$$
d_U x_i x_j+d_I y_i y_j+d_S x_i y_j+d_{S'}x_j y_i+c(x_i y_i+x_j y_j).
$$

If the extracted quadratic vanishes then all of its coefficients vanish and the following bound is immediate. Otherwise, with $a=d_Id_U$, $b=d_Sd_{S'}$, $e=c^2$, its Hessian determinant is $(a-b-e)^2-4be\le0$. Thus $0\le b-e\le2\sqrt{ab}$ using Gram positivity. For orthonormal eigenvectors $\chi_1,\chi_2$ of the first two eigenvalues, take $u_i=W\chi_i$ with $u_1>0$. Injectivity implies that $u_2/u_1$ cannot be constant. Some neighboring pair sees different ratios since single exchanges connect all $k$-sets. Its minor is at least $\eta(\lambda_k\lambda_{k,2})^r$ for some fixed $\eta>0$ by Cauchy–Binet. Indeed one summand in the Gram minor is
$\eta(\lambda_k\lambda_{k,2})^r$ with $\eta=|u_1(S)u_2(S')-u_2(S)u_1(S')|^2>0$, and the other summands are nonnegative. The upper estimate follows from $\sqrt b-\sqrt e\le\sqrt a$. Since $d_X\le\|W\|^2\lambda_{|X|}^r$, the comparison is

$$
 \eta(\lambda_k\lambda_{k,2})^r
 \le 2\|W\|^4 \lambda_k^r(\lambda_{k-1}\lambda_{k+1})^{r/2}.
$$

Cancel $\lambda_k^r$ and take $r$th roots at fixed size.

### The physical gap

In each fixed magnetization sector the signed heat kernel has positive entries. A scalar shift of the negative Hamiltonian has nonnegative entries and hops along the open path already connect all allocations, by moving occupation successively to the leftmost vacancy. Perron–Frobenius gives the required positive vector with $W$ the site embedding. Let $\epsilon_m$ denote the lowest eigenvalue of $h_N$ in magnetization $m$ and $\epsilon_{0,2}$ the second eigenvalue in the neutral block, counted with multiplicity. The minor bound in block $k=2N$ with $T=e^{-h_N}$ in signed coordinates and spin reversal gives

$$
 \epsilon_{0,2}\ge(\epsilon_{-1}+\epsilon_1)/2=\epsilon_1 .
$$

A product of four strand singlets between each matched pair of opposite sublattices, projected to the symmetric sites, has nonzero nonnegative signed components up to a common sign. It overlaps the simple neutral minimum, which therefore has spin zero. Replacing one strand singlet with $|11\rangle$ gives a spin-one highest vector with the same overlap property in charge one. Every integer-spin multiplet has a neutral state, and every positive-spin one meets charge one. The triplet at $\epsilon_1$ contributes a neutral member, forcing $\epsilon_{0,2}\le\epsilon_1$. Thus the ground is a unique singlet, and the next energy $\epsilon_1=\epsilon_{0,2}$ occurs at least three times. Possible ties with singlets cause no problem.

For the field estimate minimize the lowest energy over real $b_i$ of

$$
h_N+\sum_i[-b_i(S_i^z+S_{i+1}^z)+b_i^2 I/2].
$$

A minimum exists by coercivity. Choose one with the fewest nonzero fields. Cut through any nonzero field and the opposite bond, and choose the reflected time-reversed basis on the right. If $C$ is the coefficient matrix of a normalized ground vector, then $\|C\|_F=1$. A right spin is represented by $-\overline L$ in the chosen basis, so its action on coefficients is right multiplication by $-L$. Since each endpoint has Casimir 6, each cut energy plus 6 is half the sum of $\|LC-CL-bC\|_F^2$ over the three left endpoint spin components $L$, with $b$ zero except for $z$. Write $P=\sqrt{CC^*}$, $Q=\sqrt{C^*C}$. This square dominates the mean of $\|LP-PL\|_F^2$ and $\|LQ-QL\|_F^2$. For $C=U\operatorname{diag}(s_i)V^*$, $A=U^*LU$, $B=V^*LV$, the difference is

$$
\sum_i s_i^2|A_{ii}-B_{ii}-b|^2+
 2\sum_{i<j}s_i s_j|A_{ij}-B_{ij}|^2\ge0.
$$

Reflecting each half separately, negating copied interior fields and zeroing both cut fields, the trials $P,Q$ preserve the mean sum of the interior energies by their marginals. Both reflected configurations must minimize the energy. If the interiors had $l,r$ nonzero fields, the new counts are $2l,2r$. Their mean $l+r$ is strictly less than the old count, a contradiction. Hence zero fields minimize. For constant $b_i=b$, the comparison on magnetization $m$ reads $\epsilon_0\le\epsilon_m-2bm+Nb^2/2$. Set $b=2m/N$ to get $\epsilon_m-\epsilon_0\ge 2m^2/N$. Together with the ordering this gives $\delta_N\ge2/N$.

### Spatial spectrum and multiplicities

At fixed $t>0$ put $L_\alpha=iS^\alpha$. In a basis fixed by spin-two time reversal these are real. On each bond take histories of ordered times in $(0,t)$ and Cartesian labels, with simplex Lebesgue measure, counting measure on labels, and a unit atom at the empty history. The spatial kernel at histories $u,v$ is $e^{-tK}$ times the trace of the merged chronological word of $L_\alpha$. It is real symmetric and Hilbert–Schmidt, by the bound $5\cdot2^{|u|+|v|}$ before the shift and the factorial simplex volumes. In fact $\|L\|_{\rm HS}^2\le25e^{-2tK}(\sum_{k\ge0}(12t)^k/k!)^2<\infty$. The history rotation $U_\theta$ rotates all colors about $z$. Expanding the heat exponential and interleaving histories gives the partition function twisted on one seam,

$$
 F_N(t,\theta)=\operatorname{Tr}(L^N U_\theta),\qquad
 F_N(t)=\sum_j\rho_j(t)^N ,
$$

with $L$ this kernel and $\rho_j$ its eigenvalue moduli. A matched pair of events gives the negative exchange. Rotating one end of a seam gives phases $e^{\pm i\theta}$ on its hops. Absolute summability follows from $5^N e^{12Nt}$ before shifting. The kernel commutes with the rotations, and its nonzero eigenspaces are finite-dimensional sums of integer-spin representations. Denote the ordered moduli in axial weight $w$ by $r_{w,j}$, appending zeros. The Fourier coefficient at $w$ is their $N$th power sum. This follows first for histories of bounded length by Fubini. One can then remove the cutoff using Hilbert–Schmidt convergence for the kernel and the absolute bound on the ordered series.

For the second modulus use the checkerboard product at depth $p$ with $2p$ alternating layers. For the signed two-site gate $G$ at time $t/p$ without shift, turn the indices as

$$
 R_{(a',4-a),(4-b',b)}=G_{a'b',ab}.
$$

It is strictly positive entrywise within each allowed charge block. Conjugating $G$ on the second site by the spin flip gives the exponential of $(t/p)\sum A_\alpha\otimes A_\alpha$, with $A_\alpha=S^z,S^+/\sqrt2,S^-/\sqrt2$. Regrouping as $(a',a)$ against the two other indices gives a Gram matrix of vectorized words in the real $A_\alpha$ with positive coefficients. They span all matrix units by diagonal interpolation and ladder powers. Conjugation on the second turned digit by the flip gives $R$, so $R$ is positive definite. In the strand symbol the turned outputs are $A',A^c$ and the inputs $(B')^c,B$ for the original subsets $A',B',A,B$. Complementing inputs recovers the original variables up to permutation. The binomial normalizations are invariant under complementation. Thus the turned symbol remains stable.

Write $A,B$ for the two products of these turned gates on temporal pairs $(j,j-1)$ of even and odd $j$ modulo $2p$. At spatial position $i$ and time layer $j$ use the digit after the layer for even $i+j$ and its complement otherwise, activating bond $(i,i+1)$ for even $i+j$. This is exactly the regrouping above. On the seam each $a'-a$ is the sum of the two corresponding digits minus four, counting each time index once. If $M$ is the sum of all $2p$ turned digits minus $4p$, the checkerboard trace at length $2m$ is

$$
\operatorname{Tr}(T_p^m e^{i\theta M}),\qquad T_p=e^{-2tK} A^{1/2}BA^{1/2}.
$$

Within a sector $AB$ admits diagonal stays and unit transfers along every adjacent pair, hence is primitive. With $V$ the site embedding use $W=VA^{1/2}$. The top eigenvector has positive image by similarity to $AB$. The symbol for $WT_p^rW^*$ is stable since up to a scalar the matrix is $V(AB)^r A V^*$. Thus the minor bound applies without requiring a stability assertion for $A^{1/2}$. With $\lambda_{p,w,j}$ the eigenvalues of $T_p$ in sector $M=w$ in decreasing order, it gives

$$
 \lambda_{p,0,2}\le\sqrt{\lambda_{p,-1,1}\lambda_{p,1,1}}.
$$

For each fixed $m\ge2$ the finite product formula converges uniformly in real twist by unitary conjugation of the seam gate and the order-$p^{-2}$ one-step error. Thus in sector $w$ the $m$th power sums of the eigenvalues $\lambda_{p,w,j}$ converge to those of $r_{w,j}^2$. The measures $\sum_j\lambda_{p,w,j}^2\,\delta_{\lambda_{p,w,j}}$ have uniformly bounded mass and common compact support by the second power sums. Polynomial approximation gives weak convergence. Integrating $x^{-2}\mathbf1_{x>c}$ for $c>0$ outside the limiting list counts entries and preserves multiplicities in the limit. Taking thresholds on either side of each value, then down to zero, gives convergence of ranked entries. Consequently $r_{0,2}\le r_{1,1}=r_{-1,1}$.

The imaginary-twist estimate proved below at $23/4$ works at any fixed $t>0$ by taking $u>0$ small enough that $t\sqrt{22}(\cosh u-1)<u$. Taking even $N$th roots in the weight-one comparison gives $r_{1,1}<r_{0,1}$. Weight one occurs since a single occupation can hop once around the ring, contributing positively in the exponential series of the signed nonnegative Laurent matrix $4NI-h_N$. Hence the leading modulus is simple. The second occurs in a positive-spin multiplet, including weights $0,\pm1$. For every even $m\ge n$ the spatial sum implies $F_m(t)\le F_n(t)^{m/n}$ by comparing sequence norms. Taking $-t^{-1}\log$ and then $t\to\infty$ gives $E_m/m\ge E_n/n$.

## 2. Ground energies from periodic trial states

### Why two comparisons suffice

For a nonzero trial $\psi$, let $Z,Y,U$ be its three **unnormalized** moments $\langle\psi,G_N^j\psi\rangle$, $j=0,1,2$. The physical gap just proved gives

$$
 P(x_N)\ge0,\qquad P(y)=U-(2y+2/N)Y+y(y+2/N)Z.
$$

Indeed each spectral contribution at $y=x_N$ has the factor $d(d-2/N)$ at excitation energy $d$. If the preceding ring established a shifted energy density at least $-a$, then $x_N\ge-Na$. The checker chooses $b<a$ and tests $P(-Na)<0$, $P(-Nb)<0$. Convexity excludes the whole interval and gives $x_N>-Nb$. A small variance without the first sign would not exclude the other branch. This argument uses the full spectrum and needs no information about the trial's overlap with the ground.

### The ten-site seed

Every integer-spin multiplet meets magnetization zero. After the sublattice sign change conjugate $80I-2h_{10}$ by the diagonal $\prod_i\binom4{a_i}^{-1/2}$ on the left and its inverse on the right, in the sector $\sum a_i=20$. The diagonal becomes $80-2\sum_i(a_i-2)(a_{i+1}-2)$. From adjacent digits $(x,y)$ the two hops have row weights $(4-x)y$ and $x(4-y)$ by cancellation of the ladder square roots. The matrix $C$ is nonnegative.

The program enumerates all 856,945 words and uses the 22,159 orbits of rotations, reversal and simultaneous digit complementation. Row ratios for a positive orbit vector lifted to the full sector are constant on these orbits because the displayed matrix commutes with the permutations. No symmetry of an unknown eigenvector is required. With $B=2^{44}$, write the test vector as $v=Bh+l$, $0\le h,l<B$. The row sums are at most 480. Using $H=Ch,L=Cl$, integer division updates to $\lfloor(BH+L)/176\rfloor$. Every limb product, remainder and comparison is below $2^{60}$ in absolute value. The test in `ten` checks positivity and $1759v\ge10Cv$ using the integer quotient and remainder by $B$. Conjugation by the positive vector bounds the largest eigenvalue by $175.9$, proving $E_{10}\ge-47.95$.

### The 20 comparisons

At each $N$ the outgoing bound is $x_N/N>-b$ in the notation above. The table gives $10^6 b$ in the same order as the ring lengths. The first incoming $a$ is $4.795-K$ from the ten-site test, and each subsequent $a$ is the previous $b$. These are chosen rational thresholds.

| Trial dimension | Ring lengths | Outgoing density thresholds in millionths |
| ---: | --- | --- |
| 111 | 12, 14, 16, 18, 20, 24, 28, 32, 36 | 23200, 16700, 12570, 9740, 7750, 5300, 3880, 2900, 2280 |
| 280 | 42, 48, 56, 64, 74, 80 | 1500, 1060, 710, 510, 363, 310 |
| 500 | 96, 120, 160 | 136, 66, 31 |
| 1357 | 240, 314 | $14/5$, $57800/314^2$ |

For example, at the last length the tested interval in **total** shifted energy is $[-314(14/5)10^{-6},-.0578/314]$. At each endpoint $-m$ the code takes the upper endpoint of $U+(2m-2/N)Y+m(m-2/N)Z$. Thus $x_{314}>-.0578/314$. The limiting sign uses only the leading mode of the last trial and is proved in Section 3.

### Trial definitions

The four entries of `PACK` encode only real trial coefficients. The first tensor is obtained by rotating and requantizing [the original 111-dimensional trial](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/p111_36.json). The other tensors were chosen by minimizing the stationary variance per site with different virtual spin multiplicities. Optimizer accuracy, the quality of the rotation and the effect of quantization are immaterial. The decoded integers themselves define the trial.

| Virtual dimension | Multiplicities in order from spin zero | Physical lengths | $q$ | $p$ |
| ---: | --- | --- | ---: | ---: |
| 111 | 3, 7, 6, 4, 2, 1 | 12, 14, 16, 18, 20, 24, 28, 32, 36 | .014 | 0 |
| 280 | 7, 16, 17, 12, 5, 1 | 42, 48, 56, 64, 74, 80 | .39 | .20 |
| 500 | 13, 30, 29, 20, 10, 2 | 96, 120, 160 | .646 | .36 |
| 1357 | 22, 56, 64, 53, 31, 13, 3, 1 | 240, 314 | .84 | .52 |

The cutoffs $p<q$ govern only the transfer certificate. In particular $q$ has no interpretation as a physical gap. Decode the signed integers as described at the beginning. Read blocks in increasing lexicographic order of $(i,j)$ with $i\le j$, $|i-j|\le2\le i+j$, taking only the upper triangle for $i=j$. The matrices $b_{ij}$ below are these entries divided by $2^{19}$, with $b_{ji}=(-1)^{i+j} b_{ij}^{\mathsf T}$. Write the virtual space as $\bigoplus_i\mathbb C^{d_i}\otimes V_i$, where $V_i$ is spin $i$.

On monomials $x^a y^{4-a}u^c v^{2j-c}$ apply $(\partial_x\partial_v-\partial_y\partial_u)^{2+j-i}$ and set $(u,v)=(x,y)$. Let $P_{ij}(a,c)$ be the resulting coefficient. This contraction uses the invariant alternating tensor. With monomials normalized by the square roots of binomial coefficients it gives the usual equivariant map $V_2\otimes V_j\to V_i$. Put

$$
 c_{ij}=\sum_{a+c=2+j-i}\binom4a\binom{2j}c P_{ij}(a,c)^2 .
$$

The letters $A_a$ ($0\le a\le4$) have multiplicity block from magnetic $q'$ of $V_j$ to $r=q'+a-2$ of $V_i$ equal to

$$
 b_{ij}\, P_{ij}(a,j+q')
 \sqrt{\frac{\binom4a\binom{2j}{j+q'}}{(2i+1)c_{ij}\binom{2i}{i+r}}}.
$$

Other entries vanish. The squared normalization $c_{ij}$ comes from the lowest output row and applies to each row by rotation invariance. The adjoint identity $A_a^*=(-1)^a A_{4-a}$ follows from the transposed blocks and is also tested using signed squares. For a word $v$, write $A_v$ for the product in order. Set $\psi(v)=\operatorname{Tr}A_v$ with no physical normalization factor. For a local operator $O$ put

$$
 \Phi_O(X)=\sum_{u,v} O_{vu} A_u X A_v^*,\qquad T=\Phi_I
$$

where $T$ uses one site. This $T$ acts on trial matrices and is separate from the physical or history transfers of Section 1. It is completely positive and self-adjoint. For $h=\mathbf S_1\cdot\mathbf S_2$ and $Y_{ij}=\mathbf S_i\cdot\mathbf S_j+K I$, define insertions

$$
 B=\Phi_{Y_{12}},\qquad V=\Phi_{Y_{12}^2},\qquad
 W=\Phi_{Y_{12}Y_{23}+Y_{23}Y_{12}} .
$$

Vectorizing and closing both virtual lines gives the following exact trace formulas, with $k=N-4$,

$$
\begin{aligned}
 Z&=\operatorname{Tr}T^N,\qquad Y=N\operatorname{Tr}(BT^{N-2}),\\
 U/N&=\operatorname{Tr}(VT^{N-2}+WT^{N-3})
       +\sum_{j=0}^k\operatorname{Tr}(BT^jBT^{k-j}).
\end{aligned}
$$

Fix the first bond by translation. The second is identical, a neighbor in either order, or one of $N-3$ disjoint bonds. The insertions are self-adjoint by the letter identity, reversal and simultaneous spin flip. They are rotation scalars of even exchange parity.

### Angular coordinates

Let $J_\alpha$ be the virtual spin matrices, $\mathcal L_\alpha X=J_\alpha X$, $\mathcal R_\alpha X=-XJ_\alpha$, $D_\alpha=(\mathcal L_\alpha-\mathcal R_\alpha)/2$. Conjugation is generated by $\mathcal L+\mathcal R$. On maps $V_j\to V_i$ a highest component of spin $s$ has entries

$$
 \frac{\binom{i+j-s}{j+q'}}{\sqrt{\binom{2i}{i+q'+s}\binom{2j}{j+q'}}}
 \qquad\text{at }(q'+s,q'),\quad -j\le q'\le i-s.
$$

Applying the raising operator gives zero by the adjacent binomial identity. Its squared norm is `hs(i,j,s)`. Use one normalized component for each $|i-j|\le s\le i+j$ and restore the multiplicity $2s+1$ in all traces. At the output entry $(s-j,-j)$ the raw binomial numerator is one. Substituting the two letters cancels the two input binomial denominators. Thus the block of $T$ acts as

$$
 (TX)_{ij}=\sum_{k,l}\alpha_{ij,kl} b_{ik}X_{kl} b_{jl}^{\mathsf T}.
$$

The angular coefficient is the sum of $\binom4a\binom{k+l-s}{l+q'}P_{ik}(a,k+q'+s)P_{jl}(a,l+q')$ over $q'=2-j-a$ and legal terms, multiplied by

$$
 \sqrt{\frac{\mathrm{hs}(i,j,s)}{\mathrm{hs}(k,l,s)(2i+1)(2j+1)c_{ik}c_{jl}}}.
$$

`coeff` returns its signed square. Transposition followed by a virtual half-turn about $y$ interchanges the two multiplicity labels and contributes $(-1)^{i+j-s}$ on the highest component. This follows by applying $|i,r\rangle\mapsto(-1)^{i-r}|i,-r\rangle$ to the transposed formula. It commutes with $T$ since the letters are real and covariant. Split into the two eigenvalues $e=\pm1$ of this involution. An orbit has size one or two. On states normalized by the square root of that size, one may sum over the input orbit using a single output representative, multiplying by the square root of the output-to-input orbit-size ratio. This gives `panel` and the equivalent `mat` multiplication. The code checks the full count $\sum_{s,e}(2s+1)d_{s,e}=D_{\rm bond}^2$.

### Computing each insertion without dense physical operators

Write $F_\alpha=[D_\alpha,T]$, $C=\sum D_\alpha^2$ and $H=\Phi_h$. Commuting $\mathcal L_\alpha$ through a word telescopes on neighboring virtual legs and inserts the transpose of the total physical spin on the ket. On rotation scalars the commutator with $D_\alpha$ is the same. It follows that

$$
 H=\sum_\alpha F_\alpha^2,\qquad
 \Phi_{h^2}=\tfrac12\sum_\alpha [D_\alpha,[D_\alpha,H]]-6H .
$$

For the latter use $\mathbf S_{\rm tot}^2=12+2h$ on two spins. Writing $J'_\alpha=\mathcal L_\alpha+\mathcal R_\alpha$, we have $D_\alpha=\mathcal L_\alpha-J'_\alpha/2$. For a scalar $X$, the identities $[J'_\alpha,X]=[J'_\alpha,\mathcal L_\alpha]=0$ also give $[J'_\alpha,[\mathcal L_\alpha,X]]=0$, so the replacement by $\mathcal L_\alpha$ is valid twice. Also $[D_\alpha,F_\gamma]$ is the average of the two orders of the corresponding $\mathcal L$ commutators, by the Jacobi identity and invariance of $T$. Hence the unshifted overlap insertion is $2\sum_{\alpha,\gamma} F_\alpha [D_\alpha,F_\gamma] F_\gamma$. For an arbitrary real column $x$ put $y_\alpha=D_\alpha x$, $z_\alpha=D_\alpha Tx-Ty_\alpha$, $d=\sum_\alpha D_\alpha z_\alpha$. Moving $F_\alpha^*=-F_\alpha$ to the other side gives the formulas in `insert`,

$$
\begin{aligned}
 Hx&=\sum_\alpha D_\alpha Tz_\alpha-Td,\qquad Bx=Hx+KT^2x,\\
 \langle V\rangle_x
 &=\langle (C-6)x,Hx\rangle+\sum_{\alpha,\gamma}\|F_\gamma y_\alpha\|^2
     +2K\langle x,Hx\rangle+K^2\|Tx\|^2,\\
 \langle W\rangle_x
 &=-2\langle d,Hx\rangle
    -2\operatorname{Re}\sum_{\alpha,\gamma}\langle D_\gamma z_\alpha,F_\alpha z_\gamma\rangle
    +4K\langle Tx,Hx\rangle+2K^2\langle Tx,T^2x\rangle .
\end{aligned}
$$

Here $C$ has diagonal $[i(i+1)+j(j+1)]/2-s(s+1)/4$. No proposed eigenvalue is substituted for $Tx$.

For clarity, the vector operator $D$ preserves the two copy labels, reverses exchange parity and connects spins $s,t$ with $|s-t|\le1\le s+t$. Its reduced coefficient before magnetic factors is

$$
 j_{st}=
 \begin{cases}
 [i(i+1)-j(j+1)]/[2s(s+1)] & s=t>0,\\
 -\sqrt{\dfrac{((i+j+1)^2-h^2)(h^2-(i-j)^2)}{4h^2(4h^2-1)}}& |s-t|=1,\quad h=\max(s,t).
 \end{cases}
$$

The magnetic factor for $D_z$ from $(t,m)$ to $(s,m)$ is $z(s,t,m)=m$ at $s=t$, otherwise $\sqrt{h^2-m^2}$. For $D_+$ from $(t,m)$ to $(s,m+1)$ use $p(s,t,m)$ obtained from $D_+=[D_z,\mathcal L_++\mathcal R_+]$. The functions `z2` and `p2` store their signed squares and set out-of-range terms to zero. The code checks these entries with rationals. In fact, holding the two binomial denominators implicit, lowering a component of weight $m$ replaces its raw entries $w(q')$ by

$$
 (i+q'+m)w(q')-(j-q'+1)w(q'-1).
$$

Its initial squared norm is multiplied at weight $m$ by $(2s)!(s-m)!/(s+m)!$. On raw entries in weight $m$, $2D_z$ multiplies by $m+2q'$. From weight $m-1$ to $m$, $2D_+$ gives $(i-m-q'+1)w(q')+(j+q'+1)w(q'+1)$. This explains `angular_check` including its verification of orthogonality, signs and zero entries.

A contracted index from spin $s$ through $t$ contributes $f(s,t)=z(s,t,m)^2+[p(s,t,m-1)^2+p(t,s,m)^2]/2$ independent of $m$. The sparse forward map absorbs $\sqrt{f(s,t)}$ and the return uses its transpose. For the crossed term in $W$, let $t,l$ be the first intermediate spins on the right and left and $u$ the second. The coefficient after absorption is

$$
\sqrt{\frac{f(s,t)}{f(t,u)f(s,l)f(l,u)}}
\frac{z(s,l,m)z(l,u,m)z(u,t,m)
 +\frac12 p(s,l,m-1)z(l,u,m-1)p(t,u,m-1)
 +\frac12 p(l,s,m)z(l,u,m+1)p(u,t,m)}
 {z(s,t,m)} .
$$

Indeed contract the first and third vector indices of the three successive factors between $s$ and $t$. The remaining vector has only one magnetic table up to scale by multiplicity one. Its $z$ component gives the displayed sum over the contracted $z,+,-$ indices. Choose $m=s$ for $s=t$ and $m=0$ otherwise, so the denominator is positive. This fixes the two ladder orders and the signs in `cross`.

## 3. Checking the transfer spectrum and the moments

### A small positive-matrix test

The spectral count is the part that rules out missed modes. It works independently of the Lanczos iteration and of any residual reported by a numerical solver.

In the virtual space choose a positive diagonal $G$ dominating $T(I)$ in positive semidefinite order. Here $T(I)$ has multiplicity block $\sum_k b_{ik}b_{ik}^{\mathsf T}/(2i+1)$ times the magnetic identity. Use absolute row sums plus a positive grid increment. Define $\mathcal D(X)=G^{1/2}XG^{1/2}$. Then

$$
 -\mathcal D\preceq T\preceq\mathcal D
$$

as self-adjoint operators on Hilbert–Schmidt space. Indeed $\mathcal D^{-1}T$ preserves positive order and sends $I$ to at most $I$, hence contracts Hermitian matrices in operator norm by testing $-I\le X\le I$. It is similar to the self-adjoint $\mathcal D^{-1/2}T\mathcal D^{-1/2}$. Its real eigenvalues have Hermitian eigenmatrices by taking a nonzero Hermitian or skew-Hermitian part. This proves the asserted bounds by conjugation. The diagonal of $\mathcal D$ on maps between copies $i,j$ is $\sqrt{g_i g_j}$, invariant under exchange. We can round it further upward.

Fix a parity and angular block and a sign. Put all indices with diagonal bounds above $p$ first and write the signed transfer in blocks $A,B,B^*,C$ in row order, using local names in this paragraph. Negating the off-diagonal $B$ alone is an orthogonal conjugation. Let $D$ be the diagonal bound on the remaining coordinates, $H=qI-D>0$ and $E=D-C\succeq0$. By completing the square, the number of signed eigenvalues above $q$ is the number of negative eigenvalues of $S=qI-A-B(H+E)^{-1}B^*$. A first lower bound is $M=qI-A-BH^{-1}B^*$. For arbitrary rectangular matrices $V,L$ of compatible sizes, put

$$
 U=EV,\qquad W=BH^{-1}U,\qquad P=V^*EV+U^*H^{-1}U .
$$

Then

$$
 S\succeq M+WL+L^*W^*-L^*P L.
$$

In minimizing the block quadratic in the second variable $y$ at fixed first variable $x$, replace $y^*Ey$ by $2\operatorname{Re}(y^*EVLx)-(Lx)^*V^*EVLx$, a lower bound by positivity. Minimize the remaining square with $H$. More explicitly the linear term becomes $-2\operatorname{Re}y^*(B^*-UL)x$, so its minimized contribution is $-(B^*-UL)^*H^{-1}(B^*-UL)$, together with the constant $-L^*V^*EVL$. Expanding gives the stated formula. Neither an exact solve nor invertibility of the proposed small $P$ is required for the inequality. Useful columns of $V$ approximate $(qI-C)^{-1}B^*x$ where $M$ looks negative.

In `count`, the checker may use either lower bound. Adding a positive matrix of rank at most $r$ and proving strict positivity by a checked Gram factor proves there are at most $r$ negative directions. If the small space is the full block, use $qI-A$ directly. If the full diagonal bound is already below $q$ there are no exterior modes. At no point does a candidate eigenbasis certify its own completeness.

### Exterior eigenvectors and a response estimate

Here simplicity, separation and inversion are all **within a single reduced block** of fixed spin $s$ and exchange parity $e$, at one magnetic component. Each scalar insertion preserves this block. Magnetic copies are restored only in the trace. There is no inversion across degenerate copies.

For each proposed column $x$ and real center $\theta$ use the measured norm and $\|Tx-\theta x\|$ to bound the distance to the spectrum by $\epsilon=\|Tx-\theta x\|/\|x\|$. The intervals are pairwise disjoint within a block and lie outside $[-q,q]$. Each certifies one eigenvalue, and the preceding two counts prove exhaustiveness and simplicity there. Let $\lambda$ be the corresponding exact eigenvalue. A lower bound $g$ on the distances both from $\theta$ and from $\lambda$ to all other eigenvalues is the minimum distance from the center to other centers and to $[-q,q]$, minus twice the maximal radius and a rounding allowance. The orthogonal component of $x/\|x\|$ has norm at most $\epsilon/g<10^{-4}$. Orient the exact unit eigenvector $y$ toward $x$. The code's bound `dx` on $\|x-y\|$ uses $1.02\epsilon/g$ plus the squared norm defect, since $\sqrt{2-2\sqrt{1-a^2}}\le1.02a$ in this range.

All residuals for this count use the proposed columns themselves with zero input error. The counts and intervals for **all** blocks give $\|T\|<1.005$. Only after establishing this fact do we use $1.01$ to propagate errors through further applications of $T$. The implementation interleaves these calculations to avoid storing all the blocks.

For an insertion on $l$ sites we use $\|\Phi_O\|\le\|O\|\|T\|^l$ in Hilbert–Schmidt operator norm. For unit test matrices with singular value decompositions $X=\sum x_i |u_i\rangle\langle v_i|$ and $Y=\sum y_j |s_j\rangle\langle t_j|$, pair the word arrays $\langle u_i,A_a s_j\rangle$ and $\langle v_i,A_b t_j\rangle$ with weights $x_i y_j$. Cauchy–Schwarz with the physical matrix $O$ leaves two sums of squares, each a pairing of $T^l$ between positive matrices of Hilbert–Schmidt norm one. The bond spectrum is $-6,-5,-3,0,4$. Thus $\|B\|,\|V\|,\|W\|$ are bounded respectively by $9,81,162$. In replacing a column by its true unit eigenvector, the three quadratic forms change by at most $19,163,325$ times `dx` respectively.

Return to the insertion notation of Section 2. For a retained vector $y$ set $f=y^*By$, $A=\lambda I-T$ and $b=(B-fI)y$. The response is $C_y=b^*(A|_{y^\perp})^{-1}b$. For any proposed $z$, even for a negative eigenvalue,

$$
 \left|C_y-(2\operatorname{Re} z^*By-z^*Az)\right|
 \le 2|f|\,|z^*y|+\|b-Az\|^2/g .
$$

Expand the quadratic at the exact solution on the complement. The inverse norm is at most $1/g$, and the component of $z$ parallel to $y$ accounts for the first correction. The proposals in `solve` are untrusted. In `block`, `az` encloses $(\theta I-T)z$. If $b_0$ is the center for $x^*Bx$ with radius $e_b$ and $\eta$ bounds $\|x-y\|$, the computed norm of $Bx-(\theta I-T)z-b_0x$ including its radius is enlarged by

$$
 9\eta+\epsilon\|z\|+e_b+19\eta+|b_0|\eta .
$$

This bounds $\|b-Az\|$. Add $18\eta\|z\|+\epsilon\|z\|^2$ for representing the quadratic estimator on the trial column and energy, and bound $|z^*y|$ by the measured $|z^*x|$ plus $\eta\|z\|$. These are the terms in `dc`. For example, with $b=(B-fI)y$ and $z_\perp=z-y(y^*z)$, the residual on the complement is $b-Az_\perp=b-Az$. The difference between $C_y$ and $2\operatorname{Re} z_\perp^* b-z_\perp^*Az_\perp$ is exactly the quadratic form of the restricted inverse on that residual. This explains why the solver error enters quadratically even when the inverse is indefinite.

### Summing without high powers of a large matrix

For every retained eigenpair use the following contributions, each multiplied by $2s+1$. Here $k=N-4$.

$$
\begin{aligned}
 Z&:\ \lambda^N,\\
 Y&:\ N\lambda^{N-2}f,\\
 U&:\ N\lambda^k\big[\lambda^2\langle V\rangle_y+
       \lambda(\langle W\rangle_y+2C_y)+(N-3)f^2\big].
\end{aligned}
$$

To see this, the disjoint term between two eigenvalues has coefficient
$\sum_{j=0}^k\lambda^j\nu^{k-j}$. For equal arguments it is $(k+1)\lambda^k$, and otherwise it is $(\lambda^{k+1}-\nu^{k+1})/(\lambda-\nu)$. For two different retained vectors the two responses supply both ends, with the two possible orders included. For a retained vector paired with omitted ones only the second end is missing. Its absolute contribution before multiplying by $N(2s+1)$ is at most $162q^{k+1}/(|\lambda|-q)$ by the squared norm of $By$.

Let $d$ be the number omitted, $m$ the number of diagonal bounds above $p$, $r=\min(d,2m)$. By the diagonal domination, at most $m$ eigenvalues of either sign can exceed $p$ in magnitude. Thus the omitted absolute $k$th power sum is at most $L=rq^k+(d-r)p^k$. For $Z$ and $Y$ add radii $q^2 L$ and $9NL$ respectively, before magnetic multiplicity. For two omitted modes bound the absolute geometric summand by the weighted mean of $|\lambda|^k$ and $|\nu|^k$ with weights $j/k$ and $1-j/k$. Each row and column of $B$ has squared norm at most 81. Including the coincident and adjacent bonds, the purely omitted part of $U/N$ is bounded by

$$
 [81q^2+162q+81(N-3)]L\le81NL .
$$

The code applies this even to blocks with no retained vectors. It checks $Z>0$ for each length. The two endpoint tests at every length use outward intervals for all three moments and exact rational coefficients. The common extra margin $10^{-12}$ is a test on the unnormalized polynomial with these particular tensors. The last trial has one eigenvalue $\lambda>0.9999$ with multiplicity one. All other moduli are below $0.99$, and the upper endpoint for its $f$ is below $-10^{-10}$. Therefore $Y/(NZ)$ tends to $f/\lambda^2<0$ on even rings by the first two trace formulas, which apply at every length. The variational principle and monotonicity of $E_N/N$ imply $x_N/N\le0$ for each fixed even $N$ by comparison with arbitrarily large trials. No physical spectrum or trial contraction is needed at the final large length.

## 4. Rounding and validation of the trial contractions

The trial part uses Euclidean balls and then dyadic intervals. We specify the arithmetic since an unverified eigensolver tolerance would be inadequate. Use ordinary CPU IEEE binary64, round-to-nearest, standard matrix products formed from binary64 products and sums in any order, allowing fused multiply-add. Do not substitute reduced-precision or fast approximate kernels. The arithmetic assumption concerns basic operations on the specified NumPy CPU build. No error assumption is made on eigenvalue routines, convergence of iterations, linear solves or Cholesky factorizations used to produce candidates.

Let $u=2^{-53}$ and $\gamma_k=ku/(1-ku)$. A sequence of $k$ relative roundings has product error at most $\gamma_k$ by expansion. Thus a conventional length-$k$ dot product has absolute error at most $\gamma_{2k}\sum|a_i b_i|$, including arbitrary association. For matrices, Cauchy–Schwarz gives Frobenius error $\gamma_{2k}\|A\|_F\|B\|_F$. The code rejects nonfinite norms or out-of-range candidates. Additive floors in the norm and radius formulas dominate underflow. For example even $2^{27}$ squared components each below $10^{-300}$ sum to a norm below $10^{-145}$. The final scalar radius padding is much larger than these floors.

For reproducibility, `run.py` checks the binary radix, significand length and default rounding mode, sets the numerical thread counts before importing NumPy, and enables exceptions on invalid operations, division by zero and overflow. These checks complement the arithmetic assumptions above. All final acceptance comparisons involving the small numerical lower bound are made after enclosing the floating results. There is no equality test against a reference numerical eigenspectrum.

### Gram and Schur inequalities

The absolute row sums for the small $T(I)$ blocks use Python integers and upward rounding to the $2^{-38}$ grid. Their entries are below two, so adding $10^{-12}$ after the square root of their products makes the diagonal bound outward. The leg entries are dyadic, at most two in modulus, with integer numerator at most $2^{20}$. Inner dimension is at most 65, so $bb^{\mathsf T}$ is exact after scaling, with integer dot sums below $2^{53}$. For $cI-bb^{\mathsf T}$ a proposed factor of Frobenius norm below 50 must give measured residual below $10^{-7}$. The multiplication error is at most $50^2\gamma_{130}$ up to norm inflation. Including subtraction and diagonal formation, $c+10^{-6}$ bounds the squared leg norm.

Angular coefficients use signed rational squares and integer square roots truncated at 90 bits. A nonzero `ang` has modulus at least $10^{-9}$, so this truncation followed by conversion to binary64 costs less than $1.13\cdot10^{-16}$ relatively. Each `panel` entry sums at most two products of modulus at most four and includes the orbit factor at most $\sqrt2$. The absolute allowance $2\cdot10^{-14}$ per entry covers the coefficient errors, products, sum and orbit scaling. There is no assumption on the accuracy of a computed eigenbasis of a panel.

In `Ball` the center has Frobenius norm bounded by `fn`, multiplied by $1+10^{-6}$ and padded, sufficient since the maximum number of entries is $2^{27}$ and $\gamma_{2\cdot 2^{27}}<3.1\cdot10^{-8}$. For centers with norm bounds $A,B$ and radii $a,b$, addition costs $a+b+2\cdot10^{-16}(A+B)$ and a product costs

$$
 a(B+b)+A(b+3\cdot10^{-16}kB).
$$

Here $k\le40000$ and $3\cdot10^{-16}k>\gamma_{2k}$. Every $q-D_i$ used in the large diagonal solve is above $0.08$ with ample room compared with rounding. Its inverse and inverse square root incur absolute errors below $10^{-13}$. Scaling costs $2\cdot10^{-13}$ times the center norm plus the enlarged scale times the old error. The inverse square root is below four. For $EV$ the application of the signed high block is enclosed by the transfer error below, using padded zero rows outside the high coordinates. The proposals $V,L$ and rank-update factors themselves are treated as exact binary numbers. To check positivity of a ball, subtract a positive diagonal margin, form the residual against a proposed Gram factor, and require its center norm plus radius to be smaller than the margin. The exact matrix must then be strictly positive. All radius updates are padded by a factor $1+10^{-6}$ and $10^{-100}$. The positive formulas between two paddings use fewer than 100 elementary scalar operations.

### Matrix-free action and insertions

For a given sector define $\beta$ as an upper bound on the Frobenius norm of the small scalar matrix with entries $|\alpha_{ij,kl}|\|b_{ik}\|\|b_{jl}\|$, using operator norms of legs. The squared angular coefficient and the leg bounds above suffice. The program proposes a norm bound and then checks $\beta^2\ge\sum_{ij,kl}|\alpha_{ij,kl}|^2\mu_{ik}\mu_{jl}$ using exact rational arithmetic, where $\mu$ denotes the dyadic squared-leg bounds. It requires $0<\beta<4$. If every path in the product has error bounded by $\epsilon$ times its scalar majorant times $\|X_{kl}\|_F$, the assembled result has error at most $\sqrt2\beta\epsilon\|X\|_F$. This follows by the triangle inequality and the scalar matrix norm bound, allowing $\sqrt2$ for keeping one output representative. Unpacking is an isometry before rounding.

Each of the two leg multiplications in `mat` has inner dimension at most 65. For the ordinary path a leg error is bounded by $\sqrt{65}\gamma_{130}<1.17\cdot10^{-13}$ times its operator norm times the input Frobenius norm. For the finer path split each input block into a high part and remainder. Its maximum entry is rescaled to $[2^{24},2^{25})$ in modulus when nonzero, then rounded to integers. The high matrix product is exact since $65\cdot 2^{45}<2^{53}$. Subtracting the nearest high part is exact by the factor-of-two subtraction rule, including zero separately. The remaining Frobenius norm is at most $65\cdot2^{-25}$ times the input norm. The low product error plus the final addition therefore costs less than $1.2\cdot10^{-16}$ on the same scale. In either case there are two leg products, at most four additions in each of the two angular sums, an angular factor with its rounding, and two orbit conversions. Allowing an additional $16u$ including the conversions and coefficient, then the $\sqrt2$ output factor, is covered respectively by $4\cdot10^{-13}\beta$ and $3.2\cdot10^{-15}\beta$ times the column norm. For a column already in a ball, add $1.01$ times its input radius.

`Col` carries one radius per column. Its explicit binary tree inner products have at most 16 additions per path after multiplication, so the coefficient $2.1\cdot10^{-15}$ exceeds $\gamma_{17}$. For addition or ordinary multiplication use $1.2\cdot10^{-16}$ times the sum or product of the center norm bounds. For scalar uncertainties, expand the product with its two first-order terms and their product. Sparse spin maps are diagonal weights on partial permutations. The code propagates the input radius with the enlarged maximum weight. Signed square roots of the nonzero weights and the final multiplication fit $3\cdot10^{-16}$ times the result norm. The mixed coefficient uses three 90-bit roots summed as integers before conversion, with absolute error bounded by $2\cdot10^{-16}$. The shift $K$ and its products use the indicated absolute errors, directly from one or two binary64 roundings.

The formulas after the column operations use explicit slack. The squared norm defect is below $10^{-6}$, so multiplying the residual by $1.00001$ covers normalization. The separation subtracts $10^{-13}$ in addition to the interval radii. The last radii are inflated by $1.001$ with additive $10^{-75}$, covering rounding in the remaining short sums and products of nonnegative bounds. Finally `I` converts centers and these radii to rational endpoints rounded outward to multiples of $2^{-112}$. It propagates powers by repeated squaring and products by all four corners. All endpoint signs and all subsequent scalar pressure tests are integer or rational comparisons.

## 5. A six-site thermal bound

Set $K_0=4.76124$, $b=23/4$, $H=1.029$, $q=0.939$, $y=0.94$. For every even $N\ge6$ and every $K\ge K_0$, the function `heat()` supplies the finite comparisons for

$$
 F_N(b;K)\le (H^N+q^N)
 \frac{1+2r/(1-s)}{1-r},
 \qquad r=e^{-0.01849N},\qquad s=e^{-0.037N}.
$$

Here $F_N(b;K)=\operatorname{Tr}\exp(-b(h_N+NK))$, with $h_N$ the periodic spin-two Heisenberg Hamiltonian at unit exchange. Increasing $K$ decreases this expression, so take $K=K_0$ throughout the calculation. We use the self-adjoint history operator $L$ of [Yuan, Li, Jiang and Ye, Section 3](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/paper/spin2-en.tex#L452-L590) at time $b$, including the per-site shift $K_0$. The following describes the required trace identities and the smaller calculation.

### Spin-zero estimate

For a real twist $\theta$ on the raising and lowering terms of the closing bond, the shifted partition function is $\operatorname{Tr}(L^N U_\theta)$. A spin-$j$ copy of eigenvalue $\lambda$ contributes $\lambda^N\sum_{m=-j}^j e^{im\theta}$. In dimension $5^6$, take the weighted mean $A_6$ at angles $2\pi h/30$ with $(h,w)=(0,1),(6,12),(10,20),(12,12),(15,15)$ and denominator $60$. Each character has mean

$$
 1-j+\lfloor j/2\rfloor+\lfloor j/3\rfloor+\lfloor j/5\rfloor.
$$

Indeed its increment is $-1+\sum_{a=2,3,5}\mathbf 1_{a\mid j}$ for positive $j$. It is $1$ at zero and always nonnegative by integrality and the lower bound $(j-29)/30$. Thus the sum of sixth powers over all spin-zero eigenvalues is at most $A_6<1.87$.

The spatial history has ordered events of colors $x,y,z$ in $[0,b]$, with Lebesgue measure on each simplex and counting measure on colors. At a physical site the kernel traces the chronological word of $iS^\alpha$ from the merged neighboring histories and includes $e^{-bK_0}$. Rotation of one history at a seam inserts the twist. Integration interleaves the bond events in all orders, giving the exponential series because a matched pair contributes $-S^\alpha\otimes S^\alpha$. Factorial simplex volumes ensure square integrability. Time reversal fixes the factors $iS^\alpha$ in a real basis, and the merge is symmetric.

Use the same construction for a boundary function $f$, tracing $iC^\alpha$ at its events and $e^{-uQ}$ across every interval of duration $u$, including the end intervals. The auxiliary spins, with repetitions, are $0,0,1,1,1,2,2,2,3,3,4$. The arrays in the code specify real symmetric reduced coefficients divided by $10^7$. The search started by retaining the lowest $Q$ modes of each spin in the [137-dimensional witness](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-01_yuand17_ad16b1b8/workers/bootstrap/covariant137.json), then optimized the 49-dimensional trial by varying its reduced coefficients. The verification uses these final integers directly. The spin coupling follows the [reference implementation](https://github.com/yuand17/Computer-Assisted-Proof-of-Spin-2-Haldane-Conjecture/blob/eb3ee0af750c2bb7a7f4143f72f7f17c910e3949/verification/research/integer-spin/2026-12-12_yuand17_2236626c/checks/coupling.py). The scalar $Q$ only connects equal spins. The vector $C$ connects spins $i,k$ with $|i-k|\le1\le i+k$. Its $z$ entry at magnetic weight $m$ is its reduced coefficient times

$$
 Z_{ik}(m)=
 \begin{cases}m&i=k,\\
 \sqrt{\max(i,k)^2-m^2}&i\ne k.
 \end{cases}
$$

Take $C^+=[C^z,J^+]$, $C^-=(C^+)^*$. The ladder relations give $[J^+,C^+]=0$ and $[C^+,J^-]=2C^z$ on each allowed block. Thus $f$ is rotation invariant. In the conventional time reversal $|j,m\rangle\mapsto(-1)^{j-m}|j,-m\rangle$ followed by conjugation, $Q$ and $iC^\alpha$ are fixed. Hence $f$ is real. Interleaving the two boundaries with $c=0,1,2$ physical sites gives

$$
 M_c=e^{-b(3+K_0)}\langle f,L^c f\rangle
 =\operatorname{Tr}e^{-b(Q_L+Q_R+V_c+3+(1+c)K_0)},
$$
$$
 V_0=\mathbf C_L\cdot\mathbf C_R,\quad
 V_1=(\mathbf C_L+\mathbf C_R)\cdot\mathbf S_1,\quad
 V_2=\mathbf C_L\cdot\mathbf S_1+\mathbf S_1\cdot\mathbf S_2+\mathbf S_2\cdot\mathbf C_R.
$$

The code bounds $M_0,M_2$ from above and $M_1$ from below. It verifies that the upper endpoint of $M_2-(H+y)M_1+HyM_0$ is below $-10^{-5}$. The exact combination is a positive multiple of the quadratic form of $(L-HI)(L-yI)$ on the rotation-invariant vector $f$. By the spectral theorem, the comparison $M_2-(H+y)M_1+HyM_0<0$ forces a spin-zero eigenvalue in $(y,H)$. Put $z=\lambda^6$ for this eigenvalue. Since $N/6\ge1$, the sum of spin-zero $N$th powers is at most $z^{N/6}+(1.87-z)^{N/6}$. This function is convex and symmetric about $1.87/2$. A maximum on $[y^6,H^6]$ occurs at $H^6$, since $H^6+y^6>H^6+q^6>1.87$. For $N=6$ the endpoints tie. Using $1.87-H^6<q^6$ gives $H^N+q^N$. Neither the identity of the selected eigenvalue nor its position in the ordered list has to be guessed.

### Recovering nonzero spins

Set

$$
 W_j=\frac{1}{2\pi}\int_0^{2\pi} F_N(b,\theta;K_0)e^{-ij\theta}\,d\theta.
$$

The power-sum formula in Section 1 expresses these coefficients as sums of even powers. They are nonnegative, $W_{-j}=W_j$, and $W_0-W_1$ is the spin-zero sum. Distribute the complex twist $\theta-iNu$ equally among the bonds by a diagonal similarity. The Hermitian part of the twisted Hamiltonian differs from the real-twist one by the transverse sum times $\cosh u-1$. A real bond phase is removed by a unitary rotation when computing the single-bond norm. The transverse operator in magnetization zero has off-diagonal entries $2,3,3,2$ and spectrum $0,\pm2,\pm\sqrt{22}$. For $|m|=1,2,3,4$, the sums of squared superdiagonal entries are $21,12,4,0$. Each bounds the squared norm because nonzero eigenvalues occur in opposite pairs. The inequality $|\operatorname{Tr}e^A|\le \operatorname{Tr}e^{(A+A^*)/2}$ follows by the Lie product formula and Schatten Hölder, since the anti-Hermitian factor is unitary. The finite matrix exponential trace is entire and $2\pi$-periodic in the angle. Translate the contour to $\theta-iNu$ for $j\ge1$. The side integrals cancel, and the Fourier factor supplies $e^{-Nuj}$. The preceding trace inequality and Weyl's eigenvalue bound give

$$
 |F_N(b,\theta-iNu;K_0)|\le
 e^{Nb\sqrt{22}(\cosh u-1)} F_N(b,\theta;K_0).
$$

Averaging over the real angle gives, at $u=0.037$,

$$
 W_j\le e^{N[b\sqrt{22}(\cosh u-1)-uj]} W_0\le r s^{j-1}W_0.
$$

Here the angular average of $F_N(b,\theta;K_0)$ is $W_0$, and $\sqrt{22}<4.691$, $\cosh u\le(1-u^2/2)^{-1}$. Therefore $(1-r)W_0\le W_0-W_1$ and $F_N\le (1+2r/(1-s))W_0$, proving the estimate.

### Matrix construction

The six-site calculation uses digits $a_i=m_i+2$ and a sublattice sign so the real zero-twist hops are negative. Spread the twist over the six bonds. In momentum $k$ modulo six, a rotation orbit of period $d$ occurs when $6\mid kd$. A hop from a representative raising $p$ and lowering the neighbor $q'$ in direction $\sigma=\pm1$, ending at rotation $\ell$ of an orbit of period $d'$, has entry

$$
 -\sqrt{\frac{(4-p)(p+1)q'(5-q')d}{4d'}}
 \exp\left(2\pi i\,\frac{\sigma h+30k\ell}{180}\right).
$$

The factor $\sqrt{d/d'}$ comes from orbit normalization. The diagonal sums $(a_i-2)(a_{i+1}-2)$. Spin reversal with complex conjugation pairs $(m,k)$ with $(-m,-k)$ at the same angle. For $h=0$, conjugation alone also pairs $k$ with $-k$. The weighted dimensions sum to $5^6$ at each twist.

For the auxiliary Hamiltonians, append a physical spin two to the right side if $c\ge1$ and to the left side if $c=2$. Couple each enlarged side first, then couple the two sides to total spin $J$. The scalar side energy is $Q$ plus the boundary exchange when enlarged. Its exposed vector is $C$ on a bare side and the physical end spin on an enlarged side. The function `dot` evaluates their scalar product at total magnetic weight $J$ using $Z\otimes Z+(P\otimes P^*+P^*\otimes P)/2$, where $P=[Z,J^+]$. The reduced coefficient of the exposed spin on an enlarged side is its $z$ matrix entry at $m=j$ for equal output and input spins $j=k>0$, at $m=0$ for $|j-k|=1$, divided by $Z_{jk}(m)$. The vector transformation law fixes the remaining entries. For $c=0,2$ interchange of the two sides contributes the coupling phase $(-1)^{i+j-J}$ for side spins $i,j$. Use normalized exchange eigenstates. Keeping only one orientation on the row of orbit size $d$ and both on the column of size $l$ gives the factor $\sqrt{d/l}$ with the indicated sign. Each reduced trace has multiplicity $2J+1$, totaling dimensions $49^2\,5^c$.

In `cg`, for spins $i,j$ use the basis $|i,r-i\rangle/\sqrt{\binom{2i}r}$ on the first factor, and likewise on the second. For $u=i+j-J$ the highest-weight array has coefficient $(-1)^b\binom ub$ at $r=2i-b$, second digit $2j-u+b$. The raising terms cancel in pairs. Each lowering multiplies by the old digit and subtracts one from it. Convert to the orthonormal basis and normalize by taking signed square roots of the exact rational proportions of squared norms.

### Rounding and spectral counts

Matrix entries are integers divided by $B=2^{39}$. A six-site row has at most twelve hops of modulus below eight and diagonal contribution of modulus at most 24, so the integer accumulation fits in signed 64 bits. Auxiliary matrix entries use Python integers until assignment. For the physical phases the given rational value of $\pi$ is within $10^{-20}$, for example by Machin's identity with 18 terms of each alternating arctangent series. The 54-term sine and cosine calculation on the $S=2^{110}$ grid incurs at most $7^{54}/54!$ from the exponential Taylor remainder and $54 e^7/S$ from internal flooring, plus the angle error below $10^{-18}$. Each hop is within $2/B$ per coordinate after rounding. With at most twelve hops per entry, realification and triangular copying preserve an entry error below $24/B$. Auxiliary grid operations use exact integers. Every root or reduced input coefficient is within $1/S$ before subsequent products, including the normalized coupling coefficients. For clarity, all spins are at most 12, so ladder factors and $Z$ are bounded by 13, normalized couplings by 1. A ladder commutator entry has error below $100/S$ and modulus below 400. Each angular dot has at most 25 terms in each of three sums, giving error below $10^9/S$ by telescoping products. The exposed spin reduction divides by a positive integer and has error below $10^4/S$ and modulus below 100. Every reduced entry sums at most two orientations with two side energies and a dot product each. Allowing $10^{20}/S$ before final rounding bounds the entry error by $2/B$. Thus assembly perturbs the spectrum by at most $1024\cdot24/B$.

The eigensolver only proposes dyadic centers and a basis. The residual and Gram products use integer-valued binary64 operands with ordinary CPU dot products, exact because all absolute partial sums are below $2^{53}$. For a complex block $X+iY$ we use its symmetric realification. With $V$ the stacked real and imaginary parts, $iV$ corresponds to swapping halves and negating the new first half. Realification commutes with this orthogonal rotation, so one set of residual columns and one block row of the Gram matrix suffice for the doubled basis. Realification duplicates every eigenvalue, as does doubling the candidate diagonal. The heat sum therefore counts the original list of complex-block centers once, before the physical sector multiplicities.

Each integer is split as $2^{21}h+l$ with $|l|\le2^{20}$. In `heat.trace` these statements apply to the integers before division by $B$. The matrix high part has absolute row sums at most $256\cdot2^{18}+1024$ and its high diagonal-energy counterpart has modulus at most $128\cdot2^{18}$. The basis high part is bounded entrywise by $2^{19}$. With dimension at most $1024$ these bounds give absolute sums at most $2^{50}$ in each unscaled product. The residual combines the high, mixed and low products by two successive shifts of 21 bits, each with magnitude below $2^{29}$ before shifting. These operations stay exact, including the energy subtraction. The full high-part Gram defect after dividing by $2^{36}$ has entries below $2^{-13}$, hence norm below $1/8$. Restoring the low part changes the basis by at most $1024/2^{19}$ in Frobenius norm, so its least singular value exceeds $0.9$.

Let $V$ now denote the complete rounded basis after rescaling, $D$ its energy diagonal, $A$ the assembled rescaled Hermitian matrix. The test gives $\|AV-VD\|_F\le1024\cdot 2^{46}/B^2=2^{-22}$. In $V=UP$ with $U$ orthogonal and $P$ positive, put $E=U^*AU-D$. Then $EP+PE=U^*(AV-VD)+(AV-VD)^*U$. Diagonalizing $P$ gives $\|E\|_F\le 2^{-22}/0.9$. Including assembly error is covered by the radius $2^{-21}$ in every sorted eigenvalue, by Weyl. This includes all multiplicities.

Finally, for $T=2^{45}$ and $|x|\le64$, bound $e^x$ between $(1+x/T)^T$ and $(1-x/T)^{-T}$ by integer division and 45 outward squarings at denominator $2^{80}$. For $x<-64$, the interval $[0,2^{-80}]$ suffices since $e^4>32$. The endpoint tests then compare exact integers or rationals.

## 6. Three energy comparisons and independent changes of width and time

Take $n_0=314$. Up to this point we have proved
$$
a_{n_0}\le 0.0578/n_0,\qquad a_n\ge0\ (n\text{ even},\ n\ge4),
\qquad F_{n_0}(23/4)\le \mathcal H,
$$
where $\mathcal H$ is the right side of the bound in Section 5 at $N=n_0$. Only scalar comparisons remain. For an even length $n$ put $R_n(t)=F_n(t)e^{-ta_n}$. By simplicity and the physical gap, $R_n(t)-1$ decreases by at least a factor $c=\exp(-2(t-T)/n)$ from time $T$ to time $t\ge T$. Thus if $a_n\le D$ and $F_n(T)\le H$,
$$
 F_n(t)\le(1-c)e^{ta_n}+cH e^{(t-T)a_n}
 \le e^{tD}[1+c(He^{-TD}-1)].
$$
At the first length, `cap_check` verifies $(\mathcal H-1)e^{23/(2n_0)}<8284$. Hence with $(n,A,v,t_{\min})=(314,0.0578,8284,23/(4n_0))$ we have the two invariants
$$
 a_n\le A/n,\qquad F_n(t)\le e^{tA/n}(1+ve^{-2t/n})\quad(t\ge nt_{\min}).
$$

### Choosing a rectangle

Use the following exact parameters in order. The first column denotes the length before the energy test. We use $\tau\ge t_{\min}$, $b\ge\tau$ and $0<d\le2A$.

| $n$ | $d$ | $\tau$ | $b$ | $a$ | $k$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 314 | .08836277 | 5.3304 | 5.4382 | 1.2820 | .91028 |
| 628 | .09455286 | 3.6812 | 4.3372 | 1.1590 | .93099 |
| 1256 | $2A$ | 2.9803 | 4.3522 | 1.0561 | .87751 |

Put $D'=(2A-d)/n$ and $V=e^\tau[e^{\tau d}(1+ve^{-2\tau})^2-1]$. The spatial power sum and the invariant imply
$$
 F_{2n}(\tau n)\le F_n(\tau n)^2\le e^{\tau nD'}(1+Ve^{-\tau}).
$$

If $a_{2n}<D'$, the damping inequality at length $2n$ gives the invariants at $(2n,4A-2d,\lceil V\rceil,\tau/2)$, allowing an upper estimate for the ceiling. This reaches $A=.05447446$, $v=266$ and then $A=.02879212$, $v=38$. The last row has $D'=0$, so the strict inequality there is impossible by $a_{2512}\ge0$.

If $a_{2n}\ge D'$, we have $R_{2n}(bn)\le1+Ve^{-b}$ by cooling from $\tau n$ with gap $1/n$. For width $w=n$ and time $B=bn$, this yields
$$
 T=\frac{F_{2w}(2B)}{F_{2w}(B)^2}\ge(1+Ve^{-b})^{-2}=:p,
 \qquad
 S=\frac{F_{2w}(2B)}{F_w(2B)^2}\ge\frac{e^{-2bd}}{(1+ve^{-4b})^2}=:s.
$$
In $T$ the ground factors cancel. For $S$ the numerator is at least $e^{2BD'}$ and the denominator uses the invariant at $2B$.

### Transporting two lower bounds

The two probability lists at $(w,B)$ are the normalized Gibbs weights at time $B$ on the ring of length $2w$, and the normalized spatial weights $\rho_i(2B)^w/F_w(2B)$. Their second power sums are $T$ and $S$, respectively. For either normalized list let $P_k=\sum_i b_i^k$ with largest entry $x$. In space use $P_2\le x^2+(1-x)^2/3$ and require a lower bound $l>1/4$ on $P_2$. Then $x\ge P_2>1/4$, so invert on the increasing branch. In time use $P_2\le x^2+hx(1-x)$ with $e^{-B/w}\le h\le1$ from the gap on $2w$. In both cases obtain $x\ge1/(1+u)$ by solving $l(1+u)^2=1+hu$, where in space $h=u/3$ with $0\le u\le3$. For $1\le j\le2$ we have

$$
\frac{P_{2j}}{P_2^j}\ge\frac{1+uh^{2j-1}}{(1+uh)^j}=:C_j,\qquad
\frac{P_{2j}}{P_j^2}\ge\frac{1+uh^{2j-1}}{(1+uh^{j-1})^2}=:A_j.
$$

Indeed sample $b_i$ with probabilities $b_i$. For $k\ge1$ the resulting moment of order $k-1$ is $P_k$. At fixed actual mean $P_2$, replacing the tail by its conditional mean $y=(P_2-x^2)/(1-x)$ decreases convex moments and increases concave ones. Decreasing $x$ to the equality solution at that mean brings both endpoints closer, since $(1-x)y'=y-2x\le0$ and $y\le x$. For clarity, write $x_0=1/(1+u)$ with $u$ first evaluated at the actual mean. The two-point law supported on $hx_0,x_0$ with masses $1-x_0,x_0$ has that same mean, and both points lie in $[y,x]$. The chord of a convex function through the outer endpoints dominates the function on the inner interval. For a concave function the inequality reverses. Apply this observation to powers $2j-1$ and $j-1$ to get

$$
 P_{2j}\ge\frac{1+uh^{2j-1}}{(1+u)^{2j}},\qquad
 P_j\le\frac{1+uh^{j-1}}{(1+u)^j}.
$$

Both ratios follow by division at the actual mean, before relaxing it. A singleton follows directly. Upper bounds on $u$ work because each right side decreases with $u$. At fixed $h$ use $(1+au)/(1+bu)^c$ with $a\le b$ and $c\ge1$. For $h=u/3$ use $(1+3z^c)/(1+3z)^c$ with $z=h^2$ or $h^j$ in $[0,1]$.

When available, either list can use the multiplicity inequality because both second entries have at least three copies. A fixed cap $h=1$ always works. The function `both` uses multiplicity for $l>1/4$ if there is no separate cap or if the upper estimate for $u/3$ is already at most the supplied cap. Otherwise it uses the fixed cap, with $h=1$ as the fallback. This also treats the initial thermal value below $1/4$.

Increasing width by factor $j$ gives $(p^j C_j(s),A_j(s))$. Indeed $F_{2jw}(2B)/F_{2w}(2B)^j=P_{2j}/P_2^j$ for the spatial list, while $F_{2jw}(B)\le F_{2w}(B)^j$. These two statements give the new lower bound on $T$. The new spatial probabilities are the old ones raised to power $j$ and divided by $P_j$, so their purity is exactly $P_{2j}/P_j^2$. Increasing time interchanges the roles of $p,s$.

In the time direction the same argument uses the positive physical weights at lengths $w,2w$. At $(w,B)$ the ratio of every nonleading Gibbs probability to the leading one is at most $e^{-B/w}$. At the new width $W$ this changes to $e^{-B/W}$ before any further cooling.

First increase width alone to the even integer nearest $an$, breaking ties upward. In each subsequent step set
$$
 W=2\left\lfloor\frac{253w+250}{500}\right\rfloor,
 \quad j=W/w,\quad
 C=10^{-6}\left\lfloor 10^6 B(1+k(j-1))\right\rfloor,
 \quad m=C/B.
$$
The code checks $1<j,m\le2$. Compute the two new bounds at $(W,C)$ by different orders of the changes. The thermal estimate uses width first and the spatial estimate uses time first.
$$
 p'=A_m\big(p^j C_j(s)\big),\qquad
 s'=A_j\big(s^m C_m(p)\big).
$$
The outer $A_m$ uses the physical cap at width $W$, while $C_m$ can use the one at $w$. The steps in `propagate` produce these terminal values. Only the last column is rounded up for display.

| Starting length | Joint steps | Terminal width $w$ | Time $B$ | $q$ at most |
| ---: | ---: | ---: | ---: | ---: |
| 314 | 307 | 15598 | 47802.331807 | .000000848 |
| 628 | 258 | 15780 | 47803.465125 | .000000852 |
| 1256 | 130 | 6256 | 21347.875126 | .001309 |

### Doubling with the measured purity

Let $P(u)=(1+u^2/3)/(1+u)^2$, decreasing on $[0,3]$. At a terminal point, $l=\min(p,s)>P(1/10)=301/363$. The program takes $q$ by rounding upward in
$$
 P^{-1}(l)=\frac{1-l}{l+\sqrt{(4l-1)/3}}.
$$
It checks $0<q\le1/10$, $P(q)\le l$ and **$2q e^{B/3600}\le1$**. Keeping this small $q$ explicitly is important for the final bound.

Use multiplicity throughout the rest of the proof. Substitution gives for $1\le j\le2$
$$
 P(q)^j C_j(P(q))=\frac{1+3(q/3)^{2j}}{(1+q)^{2j}}\ge(1+q)^{-4},
 \qquad A_2(P(u))=P(u^2/3).
$$
Moreover $(1+q)^{-4}\ge P(12q/5)$ on this range of $q$. Indeed $(1+12q/5)^2-(1+q)^4(1+48q^2/25)$ is
$$
 q(.8-2.16q-11.68q^2-12.52q^3-7.68q^4-1.92q^5),
$$
whose parenthesis is decreasing and positive at $.1$. In simultaneous doubling, the intermediate bound in either order is at least $P(12q/5)$. Squaring in the other direction then gives at least $P(48q^2/25)\ge P(2q^2)$. Inductively both purities at $(2^iw,2^iB)$ are bounded below by $P(q_i)$ where
$$
 q_i=(2q)^{2^i}/2.
$$

For every even $L\in[2^{i+1}w,2^{i+2}w]$ apply just the width estimate on thermal purity with $j=L/(2^{i+1}w)$. This requires $F_L$ and never needs $F_{L/2}$, so it covers $L\equiv2\pmod4$ too. The largest Gibbs probability dominates the purity and is therefore at least $(1+q_i)^{-4}$. At least three states have energy $E_L+\delta_L$. Since $(1+x)^4-1\le6x$ for $0\le x\le.1$, we have
$$
 e^{-2^iB\delta_L}\le\frac{(1+q_i)^4-1}{3}\le2q_i
 =(2q)^{2^i}\le e^{-2^i B/3600}.
$$
Taking logarithms proves $\delta_L\ge 1/3600$ for every even $L\ge31560$, whichever energy test applies. This is sufficient for the specified liminf. We make no stronger assertion for the intervening shorter rings here.

### Arithmetic

`eu(x)` rounds $(1-x/2^{64})^{-2^{64}}$ upward by directed squaring, an upper bound on $e^x$ by $1+y\le e^y$. `rp(x,j,up)` rounds the exponent on the $2^{-52}$ mesh towards the requested bound, reversing direction below base one. It evaluates the resulting binary power on a $2^{-104}$ grid by directed products and integer square roots. For an upper square root it adds one grid unit. All inputs to the purity inverse are rational. The checker verifies the inverse comparison after substitution and floors each returned lower bound on a $2^{-64}$ grid.

# Part II. Upper bound

We use separate local notation in this part. In particular the operator $K$ in (2) differs from the scalar shift in Part I. The trial bound needed below follows from I.3 since $-E_N/N\ge4.761248216>4.76124821542906=T$ on every even ring of length at least four.

## 1. Finite rings and the spectral inequality

Suppose infinitely many even rings have gap at least $b=6041/25000$. The Lieb–Mattis theorem for a connected bipartite antiferromagnet on equal sublattices gives a unique singlet ground state. Its expectations are invariant under translations, reflection and spin rotations. Pass to a subsequence along which all expectations on finite windows converge, by finite-dimensional compactness and diagonal extraction. Use $\omega$ for their limits and put

$$
 h_{ij}=\mathbf S_i\cdot\mathbf S_j,\quad
 g_r=(-1)^r\omega(h_{0r}),\qquad g_0=6,\quad t=g_1.
$$

The shared energy estimate gives $t\ge T=4.76124821542906$.

### The first two staggered trials

Fix a window of $N$ consecutive sites and take the ring length to infinity first. Let $f_i$ be a scalar on the adjacent pair $i,i+1$ with eigenvalues `BOND_VALUES` divided by `BOND_SCALE` in order of pair spin $0,1,\ldots,4$. Here the eigenvalues are $(0, 0.008419, 0.090338, 0.350203, 0.908364)$. Define

$$
 A_N^\alpha=N^{-1/2}\sum_{i=0}^{N-1}(-1)^i S_i^\alpha,\qquad
 V_N=\sum_{i=0}^{N-2} f_i,\qquad B_N^\alpha=[V_N,A_N^\alpha].
$$

The second operator is a sum of terms supported on single bonds, with the same normalization and alternating sign. It is anti-Hermitian. Both triples transform as vectors under spin rotations, so their expectations in the singlet vanish and their actions on it are orthogonal to the ground state.

Fix $u=6.99$ and put $P(x)=ax+dx^3+ex^5$. Define

$$
 R(x)=(x^2-b^2)(x^2-u^2),\qquad
 M(x)=\begin{pmatrix}
 P(x)-1 & eR(x)\\
 eR(x) & e(x^3+\nu x)
 \end{pmatrix}.
$$

Here $\nu=387/500$ (`NU`) and $r=b/u$. Take

$$
 a=\frac{2-5r^3+3r^5}{2b(1-r^2)^2},\quad
 d=\frac{5/2-2au}{u^3},\quad
 e=\frac{au-3/2}{u^5}.
$$

The sign test can be checked by hand. Let $D_0=2bu^3(b+u)^2$, $t_0=b+2u$ and $\eta=t_0(\nu+b^2)-bu^2$. Clearing denominators gives

$$
\begin{aligned}
 D_0(P(x)-1)
 &=(x-b)(x-u)^2\left[t_0 x^2+t_0^2x+2u(b+u)^2\right],\\
 D_0^2\det M(x)&=(x-b)(x-u)^2 t_0 Q(x),\\
 Q(x)&=\eta x^2(x+t_0)
 +u\left[b^2(2b+u)t_0+2\nu(b+u)^2\right]x+b^3u^2t_0.
\end{aligned}
$$

Here $\eta>0$ by substitution, and $e=t_0/D_0>0$. Thus the diagonal entries and determinant are nonnegative for $x\ge b$. Independently, `filter_coefficients` checks $e>0$ and divides both $P(x)-1$ and $\det M(x)$ by $(x-b)(x-u)^2$ exactly, obtaining nonnegative coefficients. For every energy eigenvector with excitation energy $x>0$ take its two matrix elements from the ground state for $A_N^\alpha,B_N^\alpha$. The quadratic form of $M(x)$ on this pair is nonnegative on the rings under consideration. Sum over excited eigenvectors and components. This variational test controls the norm of the first trial vector using the energy moments of both.

Here are the operators representing those moments. Write $\operatorname{ad}_H X=[H,X]$ and

$$
 L_k(U,V)=\tfrac12\sum_\alpha [ (U^\alpha)^\dagger,\operatorname{ad}_H^k V^\alpha].
$$

For the combinations below, if $U^\dagger=\epsilon_U U$ and similarly for $V$, then $(-1)^k\epsilon_U\epsilon_V=-1$. Inserting energy eigenvectors, the first product in the commutator gives the mixed moment $\sum_{\alpha,m>0} (E_m-E_0)^k\overline{U^\alpha_{m0}}V^\alpha_{m0}$, counting eigenvectors with multiplicity. The second product gives its negative conjugate by the sign identity. Hence the expectation of $L_k$ is the real part of that moment. In particular the adjoint contributes a minus sign for $L_k(B,B)$.

On an open interval of length $l$ use its internal bonds for the Hamiltonian and for $V_l$. Omit the normalization from both vectors. Define the following three local operators, with all terms evaluated on the same interval.

$$
\begin{aligned}
 F_1(l)&=L_1(A,A),\\
 F_3(l)&=L_3(A,A)+\frac{e}{d}\left[-2(b^2+u^2)L_2(A,B)+2b^2u^2 L_0(A,B)+\nu L_1(B,B)\right],\\
 F_5(l)&=L_5(A,A)+2L_4(A,B)+L_3(B,B).
\end{aligned}
$$

Thus $aF_1+dF_3+eF_5$ accounts for all terms other than the subtracted norm. Set

$$
C_m=F_m(m+1)-\tfrac12(F_m(m)_{\rm left}+F_m(m)_{\rm right}).
$$

Take first the large-ring subsequence limit, then $N\to\infty$. Every nonzero commutator word touches a connected interval. A spin occupies one site, a term of $B$ two sites, and each successive commutator with one bond adds at most one site. The final commutator needs overlap too. Thus each word in $F_m$ uses $s\le m+1$ sites. Translation preserves the product of the two staggered signs. Each word with its relative positions fixed occurs $l-s+1$ times when $l\ge s-1$, so the difference counts it once in expectation. The full-ring calculation differs at only boundedly many translates per word at the two boundaries, divided by $N$. Direct spin commutation gives $C_1=-4h_{01}$.

Consequently the limiting squared norm $D$ for the first trial, summed over components, obeys

$$
D\le4at+d\omega(C_3)+e\omega(C_5). \tag{1}
$$

The convergence of this norm also follows from the next argument, using the finite upper bound on its limsup.

### A third trial on three consecutive sites

Use the edges $e_0=(0,1),e_1=(1,2),e_2=(0,2)$. On sites $i,i+1,i+2$ define the vector
$$
 \begin{aligned}
 L^{Z}_{i,k}&=\sum_{a=0}^2\sum_{d=0}^4
 \frac{{\tt EXTRA}_{kad}}{10^7} P_{i+e_a,d},\\
 Z_i^\alpha&=\tfrac12\sum_{k=0}^2\{S_{i+k}^\alpha,L^Z_{i,k}\},\qquad
 Z^{[N]}=N^{-1/2}\sum_{i=0}^{N-3}(-1)^i Z_i .
 \end{aligned}
$$

Here $\{U,V\}=UV+VU$, and $P_{i+e_a,d}$ projects the indicated pair onto total spin $d$. Each projector is a rotation scalar and is even under time reversal. The program checks that the coefficient array is invariant under reversing the three sites, which interchanges $e_0$ and $e_1$. Thus the Hermitian vector $Z_i$ is even under site reversal and odd under time reversal. Its singlet expectation vanishes. We will estimate the norm of $A_N+Z^{[N]}$. Put

$$
 d'=-\frac{1}{bu(b+u)},\qquad a'=\frac1b-d'b^2,\qquad
 h(x)=\begin{pmatrix}a'x+d'x^3-1\\ d'(x^2-b^2)\end{pmatrix}.
$$

Use the polynomial matrix on the three trials $A_N,B_N,Z^{[N]}$ given by
$$
 M_3(x)=\begin{pmatrix}M(x)&h(x)\\h(x)^t&x/b-1\end{pmatrix}.
$$

There is a direct sum of squares. For real amplitudes $s,t',w$ put $v=(s,t',w)^t$. With the preceding $D_0,\eta$, expansion gives
$$
\begin{aligned}
 D_0 x\,v^t M_3(x)v
 &= 2u x(x-b)
 \left[(x-u)(x+b+u)s+(x+b)t'-u(b+u)w\right]^2\\
 &\quad+b(x^2-b^2)(x-u)^2(xs+t')^2+(b^3u^2+\eta x^2)(t')^2 .
\end{aligned}
$$
All terms are nonnegative for $x\ge b$. Apply the same identity to real and imaginary parts of complex amplitudes separately. The identity holds even at the two roots. As a separate check `filter_coefficients` divides the determinant exactly by $(x-b)^2(x-u)^2$ and checks the coefficients of the quotient.

In an open window of length $l$ write $Z$ for the unnormalized alternating sum over the triples it contains. In addition to the old moments use

$$
 \mathcal T_l=2a'L_1(Z,A)+
 2d'\left[L_3(Z,A)+L_2(Z,B)-b^2L_0(Z,B)\right]+ b^{-1}L_1(Z,Z).
$$

All five terms have the required adjoint parity. Each nonzero connected word occupies at most six sites. Three internal commutations on a single spin or two on a bond can reach four sites. The final commutation with a three-site vector can add two sites. One internal commutation on a three-site vector followed by one more three-site vector obeys the same bound. The earlier counting therefore applies with $\mathcal T=\mathcal T_6-\tfrac12(\mathcal T_{5,\rm left}+\mathcal T_{5,\rm right})$. The constant terms in the polynomial matrix subtract precisely the squared norm of the sum. Calling its limit $D_*$, we obtain

$$
 D_*\le 4at+d\omega(C_3)+e\omega(C_5)+\omega(\mathcal T). \tag{1a}
$$

The same estimate first holds for a limsup. In particular the separate squared norms of $A_N$ and $Z^{[N]}$ stay bounded by (1) and the triangle inequality. The limits follow below.

## 2. Reflection and correlations

Reflect the ring across two opposite bonds and compose with spin time reversal on the other half. The antilinear map $\theta$ changes the sign of each reflected spin component. For one half Hamiltonian $H_+$ the full interaction is
$H_++\theta H_+-\sum_i X_i\theta X_i$ with $X_i$ the spin components at the cuts. At inverse temperature $\tau$ the product formula expresses $\exp(-\tau H)$ as a limit of positive linear combinations of $Y\theta Y$. Indeed expand each crossing exponential in its power series and use that products preserve this form. Each trace of $Y\theta Y$ is a squared modulus by factorization. The same holds after multiplication by $B\theta B$ for a half-chain observable $B$. Take zero temperature and the ring limit. Applying this to linear combinations of staggered spin components at depths $i,j\ge0$ from the cut gives the positive semidefinite matrix $(g_{i+j+1})$.

The Hamburger moment theorem yields $g_r=\int x^{r-1}\,d\rho$ for $r\ge1$ with positive mass $t$. All even moments are bounded by 6, so the support is in $[-1,1]$. The finite-window kernel $\sum_{r=1}^{N-1}(1-r/N)x^{r-1}$ increases on the nonnegative half as $N$ grows and is bounded in absolute value by one on the negative half by alternating summation. Its limit is $1/(1-x)$ with divergence at $1$. Apply the same argument to the uniform spin sum, whose kernel is the negative of this one at $-x$. Nonnegativity of its norm and (1) give

$$
D=6+2\int\frac{d\rho}{1-x}<\infty,\qquad
\int\frac{d\rho}{1+x}\le3.
$$

In particular both endpoint atoms are absent.

With $v=(1,x,\ldots,x^4)^t$ and $G$ the matrix `FACTOR`, the code forms $q(x)=4\|G^tv\|^2/\|G^t\mathbf1\|^2$. Exact polynomial division gives

$$
2(1+x)+\beta(1-x)-(1-x^2)\sum_{r=1}^7 c_rx^{r-1}=q(x)\ge0,\qquad\beta\ge0.
$$

Integrating after division by $1-x^2$ gives $6-3\beta+\sum c_rg_r\le D$.

### The reflection space

We will use all terms of the polynomial identity, including its sum of squares. For triples of local observables supported on the left half, with components Hermitian, take the real positive semidefinite form

$$
 (U,V)_\theta=\sum_\alpha\mathop{\rm Re}\omega(U^\alpha\theta V^\alpha).
$$

Use the same reflection limit as above. Write $s$ for the spin at depth zero. Let $X$ translate all sites of an observable one step deeper into the left half and multiply the result by $-1$. Translation invariance gives $(XU,V)_\theta=(U,XV)_\theta$. In particular $(s,X^i s)_\theta=g_{i+1}$. The sign in $X$ compensates for the staggered convention.

Write $\|U\|_\theta^2=(U,U)_\theta$. The sequence $a_i=\|X^i U\|_\theta^2$ is bounded above by the sum of squared operator norms of the original three components. It satisfies

$$
 a_i-2a_{i+1}+a_{i+2}=\|(I-X^2)X^i U\|_\theta^2\ge0.
$$

Its successive differences are nondecreasing, so none can be positive. Thus $X$ is a contraction in this form and preserves its null space. Put $B=I-X^2$, which is positive in this form.

### Correlations of the two Hermitian trials

Complete the real reflection space after quotienting by its null space. The bounded symmetric contraction $X$ is self-adjoint here. Use its spectral resolution $E(dx)$ and denote $(v,E(dx)w)_\theta$ by $d\rho_{vw}$. Thus $\rho_{ss}=\rho$ by the moments. Take the cut between sites 0 and 1, and let $\Gamma=Z_{-2}$. Time reversal and the reversal symmetry of the triple give $\theta\Gamma=-Z_1$. Consequently

$$
\begin{aligned}
 (s,X^{r-1}\Gamma)_\theta&=(-1)^r\omega(\mathbf S_0\cdot Z_r) \quad(r\ge1),\\
 (\Gamma,X^{r-3}\Gamma)_\theta&=(-1)^r\omega(Z_0\cdot Z_r) \quad(r\ge3).
\end{aligned}
$$

For possibly overlapping vectors use the Hermitian product $U\circ V=\tfrac12\sum_\alpha\{U^\alpha,V^\alpha\}$, equal to the dot product for disjoint supports. Define
$$
 U_0=4\mathbf S_0\circ Z_0-2\mathbf S_1\circ Z_0+Z_0\circ Z_0-2Z_0\circ Z_1+2Z_0\circ Z_2 .
$$
The norm of the sum satisfies
$$
 D_*=6+\omega(U_0)+2\int\frac{d\rho_{s+\Gamma,s+\Gamma}}{1-x}.
$$

Indeed the $Z$ sum has $N-2$ terms. The diagonal terms and those with supports overlapping by one or two sites give the last three terms of $U_0$ in the limit. In the spin–$Z$ sum the separation $r$ (start of the triple minus spin site) pairs with $-2-r$ by reflection. These have the same staggered sign. The terms at 0 and $-2$ give $4\mathbf S_0\circ Z_0$ together, while the self-paired term at $-1$ gives $-2\mathbf S_1\circ Z_0$. For disjoint terms at positive separation $r$ the weights per orientation are $(N-2-r)/N$ in the spin–$Z$ and $Z$–$Z$ sums. Their kernels are therefore $\sum_{j\ge0}(1-(j+c)/N)_+x^j$ for $c=3,5$ respectively. The spin–spin sum uses $c=1$.

These kernels have the same limit on $[-1,1)$, are bounded by one on $[-1,0]$ by alternating summation, and increase on $[0,1]$. The bounded norm of $Z^{[N]}$ and the formula for the diagonal measure give $\int(1-x)^{-1}d\rho_{\Gamma\Gamma}<\infty$. In particular $\Gamma$ has no spectral mass at 1. By Cauchy–Schwarz on spectral projections the cross measure has integrable total variation with this weight too. This proves the formula including convergence, with no assumption on a gap of $X$.

### Using the slack in the reflection estimate

Write $r=G^t\mathbf1$, $f(x)=2G^tv/\|r\|$ with the previous monomial vector $v$, and $j(x)=(1+x)f(1)/2$. Thus $\|f(x)\|^2=q(x)$. Put

$$
 Q_*(x)=\frac{2-f(x)^t f(1)/2}{1-x}=\sum_{k=1}^4 q_k x^{k-1}.
$$

This is a polynomial since $\|f(1)\|^2=4$. The rational division in `trial_polynomials` uses the successive partial sums of coefficients of the numerator. The following identity extends the earlier scalar division.
$$
 \frac2{1-x}\begin{pmatrix}1&1\\1&1\end{pmatrix}
  +\frac{\beta}{1+x}\begin{pmatrix}1&0\\0&0\end{pmatrix}
 =\begin{pmatrix}\sum c_kx^{k-1}&Q_*\\Q_*&1\end{pmatrix}
  + \frac{[f,j]^t[f,j]}{1-x^2}.
$$

Integrate entry by entry against the spectral measures of $s,\Gamma$ and sum. Let $R_*$ denote the contribution of the last matrix. It is the sum over coordinates $i$ of the integrals of $1/(1-x^2)$ against the diagonal measures of $f_i(X)s+j_i(X)\Gamma$. These integrals are finite by the endpoint bounds for $s,\Gamma$ and the factor $1+x$ in $j$. At $-1$ the only possible mass is in the $\Gamma,\Gamma$ entry, for which the last term has continuous value zero. The possible atom contributes through the constant 1. We get

$$
 6-3\beta+\sum c_kg_k+\omega(U_1)+R_*\le D_*,
\quad U_1=U_0-Z_0\cdot Z_3+
 2\sum_{k=1}^4 q_k(-1)^k\mathbf S_0\cdot Z_k .
$$

Now retain the last coordinate of the square. With indices starting at zero put
$$
 p(x)=\frac{2\sum_{i=0}^4G_{i,4}x^i}{\lceil\|r\|\rceil},
 \qquad c_*=\frac{2r_4}{\lceil\|r\|\rceil},\qquad
 v_*=p(X)s+\tfrac12 c_*(I+X)\Gamma .
$$
The ceiling only shrinks this coordinate. In particular, for every positive integer $m$,
$$
 \sum_{i=0}^{m-1}\|X^i v_*\|_\theta^2
 =\int\sum_{i=0}^{m-1}x^{2i}\,d\rho_{v_*v_*}\le R_* .
$$

For **any** local triple $Y$ in the left half we have
$$
 2(Y,v_*)_\theta-(Y,BY)_\theta\le R_* . \tag{RP}
$$

To see this without assuming a bounded inverse for $B$, set $z_m=\sum_{i=0}^{m-1}X^{2i}v_*$. The squared norms in the sum above are nonincreasing, so $m\|X^{2m}v_*\|_\theta^2\le R_*$. Since $Bz_m=v_*-X^{2m}v_*$, we have $(z_m,Bz_m)_\theta\le R_*$ by the same sum and $(X^{2i}v_*,X^{2m}v_*)_\theta=\|X^{i+m}v_*\|_\theta^2$. Now expand $(Y-z_m,B(Y-z_m))_\theta\ge0$ and use Cauchy–Schwarz on $(Y,X^{2m}v_*)_\theta$. Letting $m$ tend to infinity proves (RP).

### A three-site reflection trial

Use the following $Y$, writing $0,1,2$ for depths. Set $e_0=(0,1),e_1=(1,2),e_2=(0,2)$. Let $P_{e,d}$ project the two spins on edge $e$ onto total spin $d$. Use

$$
 L_i=\sum_{k=0}^2\sum_{d=0}^4\frac{{\tt DRESS}_{ikd}}{10^7}P_{e_k,d},\qquad
 Y^\alpha=\tfrac12\sum_{i=0}^2\{S_i^\alpha,L_i\}.
$$

Each $P_{e,d}$ is a real polynomial in $h_e$, since the five exchange eigenvalues $-6,-5,-3,0,4$ are distinct. Thus $L_i$ is a rotation scalar, even under time reversal, and the Hermitian vector $Y$ changes sign under time reversal. Write $Y_{abc}$ for its copy at physical sites $a,b,c$ in that order. If $p(x)=\sum p_i x^i$, put $g'_i=(-1)^{i+1}p_i$. The part involving the original spin and the two copies of $Y$ is

$$
\begin{aligned}
 J={}&Y_{210}\cdot\sum_{i=0}^4 g'_i\mathbf S_{3+i}
       +\sum_{i=0}^4g'_i\mathbf S_{4-i}\cdot Y_{567}\\
 &+\tfrac12\big(Y_{210}\cdot Y_{345}+Y_{432}\cdot Y_{567}\big)
      -Y_{210}\cdot Y_{567}.
\end{aligned}
$$

To check the signs, the reflected spin in $(Y,X^i s)_\theta$ is $(-1)^{i+1}\mathbf S_{3+i}$ at a cut between 2 and 3. The second linear term is its mirror. The negative of $(Y,Y)_\theta$ pairs the triples immediately across the cut, with **positive** sign, averaged over two translates. The term $(Y,X^2Y)_\theta$ leaves two empty sites and has negative sign.

For the part involving $Z$ we have $(Y,\Gamma)_\theta=-\omega(Y_{210}\cdot Z_3)$ and $(Y,X\Gamma)_\theta=\omega(Y_{210}\cdot Z_4)$. Define
$$
 U_2=U_1+c_*Y_{210}\cdot(Z_4-Z_3).
$$
Then (RP) gives the full lower bound
$$
 6-3\beta+\sum c_kg_k+\omega(J)+\omega(U_2)\le D_* .
$$

### Computation of the reflection trial

For $3\le a\le7$ write $M_a=Y_{210}\cdot\mathbf S_a$. In `dressed_pair` compute $M_3$ from the exchanges with site 3, multiplying by the three $L_i$ and taking the symmetric part. To extend $M_a$, add an identity on the next site and exchange it with the spectator at $a$. The function `right_factor` takes a matrix $U$ and adds the prescribed multiple of $(L_i U+U L_i)/2$ to the accumulator, with $L_i$ on the last three sites. For an adjacent pair, `spinweight` uses the Racah change of basis below, replacing the diagonal exchange values by the five prescribed real weights. This gives the first two terms of $L_i$. For the third, swap the last two sites, apply the $k=2$ weights on the first two sites and undo the swap. The left triple has sites in reverse order, so its adjacent edge indices are reversed.

The two half-weight terms are copies of $\tfrac14\sum_i\{L_i,M_{3+i}\}$ with $L_i$ on sites $3,4,5$, inserted in the first and last six-site windows before they are moved. Accumulate $\sum_i g'_i M_{3+i}$ by successive addition at lengths six, seven and eight. For the remaining terms build

$$
 N_a=\sum_{i=0}^4 g'_i h_{4-i,a}-M_a,\qquad a=5,6,7.
$$

First compute $N_5$, then move the spectator twice as above. Finally `add_reflection` uses `right_factor` on $N_{5+i}$ with the row $i$ on sites $5,6,7$. Each $N_{5+i}$ is linear in that one spectator spin, with its other sites disjoint from $5,6,7$. Consequently this gives the second linear term and the last quadratic term in $J$.

### Assembly of the extra terms

The additional contribution to the contradiction is $U_2-\mathcal T$. The order-zero output of `open_moment` is $-\mathcal T_6+U_0-Z_0\cdot Z_3$ on six sites and $\mathcal T_5$ on five sites. The sign of $-Z_0\cdot Z_3$ is from $(\Gamma,\Gamma)_\theta$. The function `third_seed` averages the shorter output over the two positions on six sites, adds the longer output and takes the mean with the reflection. Insert one third in each of the three six-site windows. The averaging here is valid for the expectation, even though a single overlap term need not be invariant under reversing the window.

On seven sites, precompute $M_3,\ldots,M_6$ as above. For each $k=1,\ldots,4$ and $i=0,1,2$, form
$$
 V_{ki}=2(-1)^k q_k h_{0,k+i}
  +\begin{cases}
     0&k\le2,\\
     -c_* M_{3+i}&k=3,\\
     c_* M_{4+i}&k=4.
   \end{cases}
$$
The function `third_seven` takes the symmetric part of $\sum_{k,i}L^Z_{k,i} V_{ki}$, using two swaps for the nonadjacent pair. This gives the spin–$Z$ terms in $U_1-U_0+Z_0\cdot Z_3$ and the two $Y$–$Z$ terms in $U_2-U_1$. The two factors in each dot product have disjoint supports. Average with the reversal and place one half in each seven-site window. `seven_sites` includes the copy which moves right, and `reflected_windows` adds the other to the direct prefix.

## 3. Contradiction on eight sites

Take $\mu_0=16432398365102/10^{10}$ and $\mu=\mu_0-4(a-a_0)>0$, with $a_0$ the exact reference value given by `OLD_LINEAR`. This parameterization keeps $4a+\mu$ fixed when varying the spectral test. Construct a self-adjoint operator $K$ with expectation

$$
6-3\beta+\sum_{r=1}^7c_rg_r+\omega(J)+\omega(U_2)-4at-d\omega(C_3)-e\omega(C_5)-\omega(\mathcal T)
-\mu(t-T). \tag{2}
$$

The reflection estimate bounds the sum through $\omega(U_2)$ by $D_*$. The right side of (1a) is at least $D_*$. Since $t\ge T$, this gives $\omega(K)\le0$. The sector check below gives $K\succ0$, a contradiction. Only finitely many even rings can therefore have gap at least $b$.

The operator includes $J$ and $U_2-\mathcal T$ as above. Form the other terms in `rules` using the following identities.

* The coefficient of $g_1$ includes $-4a-\mu$. Distribute each signed exchange coefficient over all pairs at that distance using mirror symmetry and solve for the outermost weight to get the prescribed sum. Average the densities $C_m$ over all $8-m$ translates.
* A difference of translates of an exchange cube or a symmetrized product $(h_p h_q+h_q h_p)/2$ has zero expectation. For products, enumerate unordered pairs of edges including repetitions on their minimal interval of width two through six. Use one representative per mirror orbit, differences of successive positions, and their reflected averages. For cubes compare interior nearest-neighbor bonds to the outside pair of bonds.
* For $l=4,5,6$ and $1\le i\le\lfloor(l-2)/2\rfloor$, use the skew commutator $[h_{k,k+i}, h_{k+i,k+l-1}]$ minus its version at $l-1-i$. Average over $1\le k\le7-l$ and use the supplied weights divided by two. The resulting sum $W$ acts on sites 1 through 6. Hence $[H_8,W]$ with the open eight-site Hamiltonian equals the full-ring commutator and has zero expectation by stationarity.

### Translation and stationarity on the full eight-site window

In the following commutator construction $Z_6$ and $Z_7$ are skew matrices on six and seven sites, unrelated to the vector trial $Z_i$. Write $h_i=h_{i,i+1}$, $H_8=\sum_{i=0}^6 h_i$. On the six interior sites $1,\ldots,6$ choose a real skew-symmetric rotational scalar $Z_6$. On seven consecutive sites choose a real symmetric rotational scalar $Y$ and a real skew-symmetric one $Z_7$. Label their copies on $0,\ldots,6$ and $1,\ldots,7$ by $L$ and $R$. Set

$$
 H_L=(H_8+h_6)/2,\qquad H_R=(H_8+h_0)/2 .
$$

We add the following symmetric matrix to $K$.

$$
 [H_8,Z_6]+Y_L-Y_R+[H_L,Z_{7,L}]+[H_R,Z_{7,R}]. \tag{3}
$$

Every ring bond outside $H_8$ commutes with $Z_6$ for sufficiently large rings. Its commutator in (3) therefore has zero ground expectation. Translation invariance gives zero expectation for the difference of translates of $Y$.

The full commutator of a seven-site operator involves two exterior bonds whose union with its support spans nine sites. We can still represent its **expectation** on eight sites. Translate the right commutator one site to the left inside the expectation. It then supplies $h_{-1}$ and half of each internal bond $h_0,\ldots,h_5$. The left commutator supplies the remaining halves and $h_6$. The sum consequently has expectation zero by stationarity on each finite ring. All these identities pass to the subsequential limit. No sign condition is imposed on any of these three witnesses.

A rotational scalar acts by a matrix on each spin multiplicity space and by the identity on the magnetic factor. Missing blocks are zero. The tables use the integer decoding at the start of this document. For each spin they specify a rank and the length of the corresponding part of the concatenated row-major array. The coefficient table uses only the lengths.

* In `centered_skew`, a row of `CURRENTS` has $2r$ entries. Divide by $3400$ and split the array into $U,V$ of width $r$. Also propose $U',V'$ by reversing the six sites with adjacent swaps. Use the average of $UV^t-VU^t$ and $U'(V')^t-V'(U')^t$ for the block of $Z_6$. Add it to the interior layer before taking the open-chain commutator.
* In `balancing_columns`, a row of `COLUMNS` has $r$ entries. Divide by $3080$ for $B$ and propose $C$ by site reversal. Set $W=(B\ C)$. Divide the $r^2$ entries of `COEFFICIENTS` by $10^{10}$. The first $r$ give a vector $w$. The remaining two lists fill the strict upper triangles of skew matrices $M,N$ in row order. Define

$$
 D_g=\operatorname{diag}(w,-w),\qquad Z_c=\begin{pmatrix}M&N\\N&M\end{pmatrix},
 \qquad Y=WD_gW^t,\qquad Z_7=WZ_cW^t.
$$

The actual finite binary64 values of the proposed columns and small coefficients **define** the witnesses as exact dyadic rationals. Reversal is just a way to choose more columns. Its accuracy is irrelevant to (3). The subsequent translation from the left to the right copy must be accurate and is bounded below.

In `balance` take direct sums for the left copy in each eight-site spin block. To obtain the right copy, move the last site to the front by seven adjacent swaps acting on the columns. For each side $s=L,R$ take $\sigma_s=+1,-1$, respectively. With $W_s$ the lifted columns, form

$$
 L_s=(H_s W_s) Z_c+\tfrac12 \sigma_s W_s D_g .
$$

Adding $L_s W_s^t$ and its transpose gives exactly that side's part of (3) since $Z_c^t=-Z_c$. The two copies use identical auxiliary coefficients. For the search we projected low-energy vectors onto the six- and seven-site spaces, optimized minimum eigenvalues there and rounded the proposals. Only the full-size checks enter the proof.

### A second pair of seven-site witnesses

In (3) we can independently add
$$
 \widetilde Y_L-\widetilde Y_R+
 [H_L,\widetilde Z_L]+[H_R,\widetilde Z_R] .
$$
The same translation and stationarity identities give expectation zero. In each seven-site multiplicity space we use a **general** real square matrix $D$ of order $r$ and a real $n_7\times r$ matrix $W$. Write
$$
 Y_c=(D+D^t)/2,\qquad Z_c=\lambda(D-D^t)/2,
 \qquad\widetilde Y=WY_cW^t,\quad \widetilde Z=WZ_cW^t.
$$
Here $n_7$ is the dimension of this multiplicity space. The additional columns need no imposed reversal property. In particular, off-diagonal entries of the symmetric matrix are free. The same columns and small coefficients are used on both sides. Multiplicities absent from the table contribute zero.

For reproducibility, the following steps describe how the verifier chooses the proposals.

1. Form the eight-site operator including (3), before adding this second pair and before subtracting the final buffer. For total spin 0 through 6, start at selected coordinate vectors. The program performs four inverse iterations with a diagonal shift of three and QR orthogonalization. Call the resulting array $X$. This first pass is only for generating data.
2. Take four groups of columns. For the left copy use $X$ and $(H_L+19I)X$. For the right copy use $X$ and $(H_R+19I)X$, moving site 0 to the end by seven swaps to put the right seven sites in prefix order. Split each group at the penultimate spin label. For each such label from 0 to 7 concatenate these slices over the eight-site sectors. Retain the leading left singular vectors, with the largest absolute coordinate of each column given positive sign. The widths are specified by `RANKS`.
3. Decode the extra signed integers in `CORRECTION` as above. Reshape each successive $r^2$ entries in row-major order and divide by `SCALE`. Use `RATIO` as $\lambda$. The actual computed binary64 $W,Y_c,Z_c$ **define the witnesses exactly**, with symmetry and skew symmetry checked. Neither the accuracy of the recovered singular vectors nor that of these small coefficients is assumed. The shift by 19 is used only when choosing columns and in the search. Adding a scalar to either $H_s$ has zero commutator.
4. Rebuild every eight-site sector. Lift the new columns and small factors by direct sum. The second pass uses the actual outer Hamiltonian weights of (3) in
$$
 L_s=(H_s W_s)Z_c+\tfrac12\sigma_s W_sY_c,\qquad
 L_sW_s^t+W_sL_s^t.
$$
The second expression equals the required correction on side $s$ by symmetry of $Y_c$ and skew symmetry of $Z_c$. The error estimate below covers this entire second-pass update, including the swaps that move the left copy to the right.

For the numerical search we separated the few low modes of the uncorrected matrix with a finite-rank shift. Applying a Cholesky congruence to the shifted matrix reduces the change to products of the lifted columns, their Hamiltonian images and the shifted modes. We projected the previous witnesses into the new bases and optimized a common minimum eigenvalue on subspaces of low modes. Each iteration used a quadratic penalty on changes of the coefficients and a log determinant barrier in the dual, retaining its active directions for the next iteration. We first adjusted to the new column quantization, then to changes of the filter parameter, and finally rounded to multiples of $10^{-5}$. This search is optional. Its proposed coefficients are included so that the full residual check requires no optimization library.


## 4. Recoupling

Use a left-associated spin basis. On adjoining a spin 2 the allowed steps are $a\to b$ with $|a-2|\le b\le a+2$. At fixed total spin $j$, a rotational scalar acts on paths ending in $j$ and as the identity on the magnetic factor of dimension $2j+1$. In a two-step path $a,b,c$ change the intermediate label to the added pair's total spin $d$ using

$$
U_{bd}=\sqrt{(2b+1)(2d+1)}\begin{Bmatrix}a&2&b\\2&c&d\end{Bmatrix}.
$$

The common phase cancels. The pair exchange and swap have respective eigenvalues $d(d+1)/2-6$ and $(-1)^d$. The same change of basis gives the bond function $f_i$ by using its listed eigenvalues. The code evaluates the Racah factorial formula with exact rationals, using integer square roots to truncate the entries of $U$ at grid spacing $10^{-24}$. The resulting exchange is invariant under swapping exterior spins by the symmetries of the $6j$ symbol. This prescription fixes all phases consistently.

## 5. Computation and error bounds

### Mixed moments by a spectator spin

Append a spin 2 at site $l$. The two vector operators contracted with this extra spin are represented by

$$
X=\sum_{i=0}^{l-1}(-1)^i h_{i,l},\qquad Y=[V_l,X].
$$

At each extension the code swaps the spectator to the new end and includes the next signed pair. Let $U$ and $V$ denote the corresponding contracted operators $X$, $Y$ or the contracted $Z$, and $D=\operatorname{ad}_{H_l}^k V$. They are real in the coupled basis. The transposition signs of $U$ and $D$ are opposite by the parity relation above. Therefore

$$
 L_k=\frac{\epsilon_U}{20}\operatorname{Tr}_l\bigl(UD+(UD)^T\bigr).
$$

This is just the commutator formula using $\operatorname{Tr}(S^\alpha S^\beta)=10\delta_{\alpha\beta}$. The coefficient passed to `term` includes $\epsilon_U$. For each physical spin $j$ sum the $j,j$ subblocks from all allowed total spins $J$ with factors $(2J+1)/(2j+1)$. Rotational symmetry makes the magnetic part of the partial trace scalar, and taking its trace gives this dimension ratio. Paths with fixed penultimate spin are contiguous.

For $Z_i$, first work on four sites. `four_site_vector` computes $\frac12\sum_{k=0}^2\{L^Z_{0,k},h_{k,3}\}$. Set $d=R^2$ for the recoupling grid scale $R=10^{24}$. The three exchanges with site 3 have denominators $d,d^3,d^5$ as site 2 is moved towards site 0. A nonadjacent spectral multiplier uses two swaps, so the three multipliers have the common denominator $10^7d^3$. Thus the codes for the symmetrized product have denominator $2\cdot10^7 d^8$. Integers are unbounded here. `cluster_blocks` converts the result to binary64 and appends one site at a time. Swapping the last two sites keeps the physical triple in place and moves the spectator. Moving the new site to the front instead, starting with the last triple, supplies the new rightmost triple.

The same partial trace formula for `term` with positive sign computes the Hermitian contraction $U\circ V$ of two Hermitian vectors. The transpose implements the anticommutator. This accounts for the overlaps in $U_0$. The program shares the intermediate commutators for orders zero and five. They use identical open Hamiltonians and are evaluated on the same blocks.

### Accuracy of `open_moment`

The code returns a common upper bound on spectral error for the physical blocks. We use Frobenius errors up to the partial trace. The estimates assume round-to-nearest arithmetic and conventional dot products. Take $u_\ell\le 2^{-64}$ for NumPy long double and $u=2^{-53}$ for binary64. The program checks the mantissas. A dot product of length $k$ has entrywise absolute error bounded by $\gamma_{2k}|A||B|$ where $\gamma_r=ru/(1-ru)$ in the relevant precision. The binary64 coefficient $3k\cdot10^{-16}$ is conservative for $k\le1302$. The function `fro` inflates the computed Frobenius norm by $1.00001$, covering the binary64 cast and the sum of at most $1300^2$ squares. Its absolute floor also covers negligible underflows, even after all commutators.

* **Inputs.** Rounding each Racah coefficient toward zero at spacing $10^{-24}$ changes the recoupling matrix by at most $5\cdot10^{-24}$ in spectral norm. Thus the induced bond, bond-function or swap error is below $10^{-21}$ since the exact matrix is orthogonal and the bond norm is at most 6. The additional rounding to multiples of $2^{-60}$ in `grid` costs at most $5\cdot2^{-60}$ per block in spectral norm. The integer conversion is checked by round trip, and power-of-two scaling is exact. These two errors sum to less than $5\cdot10^{-18}$.
* **Sparse operations.** Each block has size at most 5. The spectral norm of its entrywise absolute matrix is at most $\sqrt5$ times its spectral norm, by its Frobenius norm. Thus one sparse left multiplication by a swap costs at most $10^{-17}\|A\|_F$ and one by a bond or bond function costs at most $2\cdot10^{-17}\|A\|_F$, including input-matrix error and $\gamma_{10}(u_\ell)$. Transposition is exact. The initial error in $X$ is at most $3\cdot10^{-13}$. Indeed each of at most six bonds starts with error at most $5\cdot10^{-18}\sqrt n$ in dimension $n$ and has norm at most $6\sqrt n$ in Frobenius norm. It undergoes at most ten one-sided swaps and six additions, including the addition of that bond. Actual swaps are orthogonal. These bounds apply with $n$ the final block size because the squared errors of lifted diagonal blocks add and their dimensions sum to $n$. By linearity of the norm estimates the total is at most

$$
6\sqrt{1300}\bigl(5\cdot10^{-18}+6.01(10\cdot10^{-17}+6u_\ell)\bigr)<3\cdot10^{-13}.
$$

* **Commutators.** If the exact input has transpose sign $\epsilon$, use $C-\epsilon C^T$ with $C=H_l A$ or $V_l A$. The product itself need not be symmetric. For input Frobenius error $\eta$ the new error is bounded by

$$
2\bigl(N\eta+2\cdot10^{-16}\|\widehat A\|_F\bigr),\qquad
N=6(l-1)\ \text{for }H_l,\quad N=l-1\ \text{for }V_l.
$$

Here hats denote computed values. The second term covers at most five sparse products, summation and subtraction. For example the products cost at most $10^{-16}\|\widehat A\|_F$ before doubling and the additions cost at most $31\gamma_6(u_\ell)\|\widehat A\|_F$. The spare factors cover scalar roundoff as well.
* **Final products.** In `term` let $U,V$ be the two matrices supplied to the product after casting, with errors $e_U,e_V$ including $2\cdot10^{-16}$ times the respective measured norms for the casts. Bound the spectral norm of the exact left factor by $N_U=6l$ for $X$ and $N_U=12l(l-1)$ for $Y$. Expand the product difference using the computed right factor and exact left factor. For the symmetrized product divided by 20 the code allows

$$
0.101\bigl(e_U\|V\|_F+N_U e_V+3(n+2)\cdot10^{-16}\|U\|_F\|V\|_F\bigr).
$$

The two extra operations cover the transpose sum and division. Each bound is weighted by the absolute rational coefficient with an additional $10^{-14}$ times the weighted product norm for scalar conversion, scaling and the addition of at most ten terms. Compression to a subblock cannot increase the error. The partial trace accumulates bounds with positive dimension ratios, adding $10^{-14}$ times each weighted block norm for scaling and up to five additions. The returned maximum includes a final factor $1.01$ for scalar arithmetic.

### Assembly in binary64

For the remaining calculation use spectral norm for propagated errors. A direct sum keeps the largest block error. The function `left` groups rows by the first admissible intermediate path. It checks each index and zero padding before applying disjoint blocks of size at most five. A single sparse swap on the left or right introduces at most $5\cdot10^{-15}\|A\|_F$ by the size-five blocks, the entry error below $2\cdot10^{-16}$ and $\gamma_{10}$. For an exchange use $3\cdot10^{-14}\|A\|_F$, allowing absolute entry errors below $10^{-15}$. These estimates include the Racah grid. The `fro` inflation also covers $5620^2$ terms since $\gamma_{5620^2}<4\cdot10^{-9}$. Assume conventional IEEE dot products, including fused multiply-add, without reduced precision. Overflow is excluded by the size bounds and finiteness checks. Even $10^{16}$ underflows at $10^{-300}$ with subsequent amplification by $10^{40}$ are negligible here.

1. `moment_windows` subtracts the two embeddings of the shorter window. The code checks the sum of the errors in the two window sizes below $10^{-6}$ for order 3 and $0.01$ for order 5. Use an additional $2\cdot10^{-5}$ per order for at most ten one-sided swaps on the shorter block and the subtraction, with Frobenius norms below $1.01\cdot10^8$. Translating the order-3 difference inside six sites adds less than $10^{-6}$, even allowing twenty swaps and direct sum dimension 295, with input block bound 4096. The weighted error is below $0.000023$ by $|d|<0.17$ and $e<0.0018$. The symmetric part is taken before the skew contribution is added. Thus under exact subsequent conjugations this error stays symmetric and enters with multiplier one.
2. Build pair matrices by swaps on six sites. In dimension at most 295 a pair has Frobenius norm below 104 and error below $5\cdot10^{-12}$ after at most eight one-sided swaps. For dense multiplication use $3n\cdot10^{-16}\|A\|_F\|B\|_F$. Two pairs cost less than $1.2\cdot10^{-9}$ including input errors. A cube costs less than $1.5\cdot10^{-8}$ with intermediate Frobenius norm below 620. Thus an exchange word of length $k\le3$ costs below $8\cdot10^{-11}6^k$, doubling for a skew difference. The checked absolute weighted sum below 120000 limits the contribution to $0.000010$. Each of the two centered skew proposals has norm below 2500 by $\|\begin{pmatrix}U&V\end{pmatrix}\|_F<50$, since $2\|U\|_F\|V\|_F\le\|U\|_F^2+\|V\|_F^2$. With at most 32 columns in each product, the same dense-product bound gives error below $10^{-9}$ for their average, including the subtractions and averaging. The two moment densities contribute less than 2600 to the norm scale by the checks $3400$ and $2^{20}$. Conversion, symmetrization and summation of fewer than 500 words, two extra skew matrices and eight moment terms cost below $10^{-6}$ using $\gamma_{550}\cdot18\cdot160000$.
3. Each six-site window is embedded by adding spectators. The rightmost window is shifted one place at length seven and again at length eight. The middle window shifts once at length eight. A shift brings the last site to the front by descending adjacent swaps. For long pairs, $(5,6)$ moved twice gives $(1,7)$, while $(5,7)$ and $(6,7)$ moved once give $(0,6)$ and $(0,7)$. The running Frobenius norm is below $1.3\cdot10^7$ by the norm scale and $\sqrt{5620}<75$. At most 28 one-sided swaps along any contribution, tail placement, addition and the symmetric/skew split cost below $0.000003$ by the sparse bound and at most 40 further scalar roundings on this scale.
4. The combined error of items 2 and 3 is at most $0.000016$. Applying the identity to the symmetric part and $[H_8,\cdot]$ to the skew part multiplies this by at most $1+2\cdot42=85$. The seven sparse exchanges, transpose additions, symmetrization and rational constant shift cost less than another $0.00005$, using the exchange bound above and 25 roundings on Frobenius scale below $2\cdot10^9$. Including item 1 gives an error below $0.002$ so far.
5. Here are the additional costs for $J$. `dressing` checks $\sum |g'_i|<64$ and $\sum_{ik}w_{ik}<4$, where $w_{ik}=\max_d|{\tt DRESS}_{ikd}|/(6\cdot10^7)$. For the estimates write each nonzero pair term as $w_{ik}$ times a normalized pair of norm 6. Its matrix has the same input error bounds as an exchange. Indeed the recoupling error before conversion to binary64 is below $6(5\cdot10^{-24})(2+5\cdot10^{-24})$ on this normalized scale. Rounding each entry adds at most $(6+10^{-21})2^{-53}$, for a total below $10^{-15}$. Factoring out the weight here is only for estimating error. `spinweight` constructs the actual entries by exact integer and rational operations up to their single conversion to binary64. Zero weights give zero matrices. In particular $\sum\|L_i\|\le24$, $\|M_a\|\le144$ and $\|N_a\|\le528$. A four-site block has dimension at most 25. Each normalized pair there has Frobenius norm below 31 and spectral error below $10^{-12}$ after at most four one-sided swaps. The sum of the errors of the three $L_i$ is at most $4\cdot10^{-12}+4\cdot31\gamma_6<4.2\cdot10^{-12}$. Thus the error of $M_3$ is below
   $6\cdot4.2\cdot10^{-12}+25\cdot10^{-12}+3\cdot25\cdot10^{-16}\cdot124\cdot31+800\gamma_7<10^{-10}$.
   Lifting and moving the spectator through site 7 costs at most eight one-sided swaps on Frobenius scale $145\cdot75=10875$, giving error below $8\cdot10^{-10}$ for each $M_a$.

   One normalized right-hand pair multiplication, including the two extra swaps for the long edge, costs at most $1.1\cdot10^{-13}$ times the incoming Frobenius norm. Across the two half-weight placements the error is at most
   $24\cdot8\cdot10^{-10}+4\cdot1.1\cdot10^{-13}\cdot10875+3500\cdot75\gamma_{24}<3\cdot10^{-8}$.
   This error also gets the conservative factor 85 of item 4. The scale 160000 in items 2 and 3 accommodates both placements, since $120000+2500+2600+3456<160000$.

   The six-site pairs in $N_5$ cost at most $64\cdot5\cdot10^{-12}$ in total. Including $M_5$, four more one-sided swaps on Frobenius scale 40000 and $40000\gamma_{12}$ for scalar arithmetic gives an error below $4\cdot10^{-9}$ in each $N_a$. The final right-hand sums cost below
   $24\cdot4\cdot10^{-9}+4\cdot1.1\cdot10^{-13}\cdot40000+13000\cdot75\gamma_{24}<2\cdot10^{-7}$.
   The first linear sum costs below $64\cdot8\cdot10^{-10}+9400\cdot75\gamma_{12}<6\cdot10^{-8}$. With 25 further roundings on scale $2\cdot10^9$ to add these terms to the accumulating matrix, the total allowance for $J$ alone is $0.00002$.
6. The program checks $\sum_{k,a}\max_d |{\tt EXTRA}_{kad}|/10^7\le12$. In particular $\sum_k\|L^Z_{i,k}\|\le12$ and the norm of a single vector contracted with the spectator is at most 72. In `four_site_vector` the longest product involves eight pairs counting swaps, hence at most sixteen orthogonal recouplings. The error before the final cast is below $72((1+5\cdot10^{-24})^{16}-1)$. Including conversion of a block of dimension at most 25 gives a spectral error below $72\cdot10^{-21}+361\,u<10^{-13}$. Through length seven its lifted Frobenius error is below $37\cdot10^{-13}$ before swaps. The number of adjacent transpositions is at most $4+5+6=15$. The code checks a Frobenius norm below 2000 before each sequence. Thus the error after swaps is below $37\cdot10^{-13}+30\cdot5\cdot10^{-15}\cdot2001<3.4\cdot10^{-10}$. For at most four signed terms added in long double use $1.4\cdot10^{-9}$ and norm bound 288. The $4h_{0,l}-2h_{1,l}$ input for the overlaps has error below $10^{-10}$ by the sparse estimate on Frobenius scale 217. The partial trace uses the same estimates as above, and the two extra moment bounds must sum to less than $0.0006$. These errors enter with factor one since the added matrices are symmetric before embedding.

   In the six-site part, the shorter lift and the sum before reversal are checked below 12000 in Frobenius norm. Thus shifts, reversal and averaging add less than $(40\cdot5\cdot10^{-15}+\gamma_{12})12001<4\cdot10^{-9}$. On seven sites a pair has error below $1.2\cdot10^{-11}$ including at most ten one-sided swaps on scale 217. Each $M_k$ at this size has norm at most 144, Frobenius norm below 5400 and error below $8\cdot10^{-10}$ as in item 5. We have $\sum|2q_k|<80$ and $|c_*|\le2$. For fixed $i$ the sum of Frobenius norms of $V_{ki}$ is below $80\cdot218+4\cdot5400<39100$. For a normalized multiplier of norm 1, sparse multiplication including two swaps costs below $2\cdot10^{-14}$ times the input Frobenius norm, by the same normalization argument as for $J$. The seven-site errors including the 21 transpositions of a reversal are bounded in total by
   $12(80\cdot1.2\cdot10^{-11}+4\cdot8\cdot10^{-10}+39100\cdot2\cdot10^{-14}) + 500000\gamma_{60} + (42\cdot5\cdot10^{-15}+\gamma_6)12001<10^{-7}$.
   This uses the check before reversal. The norm scale of items 2 and 3 accommodates both new sums, since $120000+2500+2600+3456+2\cdot12000<160000$. Allowing eight further additions on scale $1.3\cdot10^7$ and the factor 85, the added cost beyond the moment bounds is below $85(4\cdot10^{-9}+10^{-7}+1.3\cdot10^7\gamma_8)<0.00002$.

7. The columns in `balance` have total width at most 256. The code checks $\|W_L\|_F<115$, $\|Z_c\|_F<64$ and $\|D_g\|_2<256$. The right copy needs seven sparse swaps with total Frobenius error below $6\cdot10^{-12}$. Both $H_s$ have norm at most 24. Thus the error in $H_sW_s$ is below $2\cdot10^{-10}$, including the column error multiplied by 24, seven exchange errors each at most $3\cdot10^{-14}(115.01)$ and ten roundings on scale 3000. The computed product has Frobenius norm below 3000. Multiplication by $Z_c$ propagates at most $64\cdot2\cdot10^{-10}$ and costs another $3\cdot256\cdot10^{-16}\cdot3000\cdot64$. The diagonal term and the addition together cost below $10^{-9}$, since $128\cdot6\cdot10^{-12}+230000\gamma_3<10^{-9}$. Thus the error in each $L_s$ of the seven-site calculation is below $3\cdot10^{-8}$. Its computed norm is below 230000. Finally the error in $L_sW_s^t$ is below $3\cdot10^{-8}(115.01)+230000\cdot6\cdot10^{-12}+3\cdot256\cdot10^{-16}\cdot230000(115.01)<10^{-5}$. Both sides including their transposes, 20 further roundings on scale $3\cdot10^9$, symmetrization and constant shift cost less than $0.0001$. The assembly up to this point has error at most $0.003$.

8. For the new pair the width is at most 224 and $\|W_L\|_F<16$. We check both small matrices have Frobenius norm below 400. Each side uses the exact same left proposal, with the right copy translated by seven sparse swaps. Using $7\cdot5\cdot10^{-15}(16.1)$ gives right-column error below $6\cdot10^{-13}$. With $\|H_s\|_2\le24$, the error of $H_sW_s$ is less than
$$
 24(6\cdot10^{-13})+7(3\cdot10^{-14})(16.1)+410\gamma_{10}<2\cdot10^{-11}.
$$
The computed norm is checked below 400. With $\gamma_{224}$ bounded by $224\cdot3\cdot10^{-16}$, the error of the new $L_s$ is at most
$$
 400(2\cdot10^{-11})+\gamma_{224}400^2+
 200(6\cdot10^{-13}+16.1\gamma_{224})+170000\gamma_2
 <3\cdot10^{-8}.
$$
Its computed norm is checked below 170000. Thus each product $L_sW_s^t$ costs less than
$$
 (3\cdot10^{-8})16.1+170000(6\cdot10^{-13})+
 \gamma_{224}170000(16.1)<10^{-6}.
$$
Both products and their transposes, even allowing 20 more roundings on Frobenius scale $4\cdot10^9$ for all additions and symmetrization, cost less than $0.0001$. This gives the full assembly allowance $0.0031$.


### Positivity test

`audit` symmetrizes, includes the constant in (2) and subtracts $0.0042I$. Write $A$ for this computed block. The Cholesky routine merely supplies a candidate factor $L$. The measured Frobenius residual plus $(n+2)\cdot3\cdot10^{-16}\,{\tt fro}(L)^2$ bounds $\|LL^t-A\|_2$, allowing for the product, subtraction and scalar rounding. The check demands a bound below $0.001$. As $LL^t$ is positive semidefinite, restoring $0.0042 I$ gives strict positivity even after the assembly error. The code checks all $j=0,\ldots,16$ and the full dimension $\sum_j(2j+1)n_j=5^8$.

### References

The ground-state argument uses [Lieb and Mattis, *Ordering Energy Levels of Interacting Spin Systems*](https://doi.org/10.1063/1.1724276). For the reflection argument see also Dyson, Lieb and Simon, *Phase Transitions in Quantum Spin Systems with Isotropic and Nonisotropic Interactions*, J. Stat. Phys. 18 (1978). For dot-product error bounds see Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., chapter 3. The upper proof uses only the ground energy estimate and singlet property from Part I.
