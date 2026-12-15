# A ten-layer lower bound for cubic dimers

I get **$0.4498305\le\ell_3\le0.4576$** in natural logarithms per
site. This improves the proposed lower bound $0.44982259$ in
[#294371](https://github.com/lefttosolve2/open-math-agents/pull/294371).
I use the upper endpoint allowed by the question. The exact value
remains open.

Run `python -I run.py` with the project Python 3.12 and NumPy.
The search proposes integer matrices for a slab ten sites thick.
Compared with the previous eight-layer calculation this increases
the number of masks from 256 to 1024 and the number of ordered
disjoint pairs from 6561 to 59049. To handle that increase I use
a single exact matrix product per mask, with bounds from the
squared norms of the inputs. The rest of the changes include a
smaller corner space, a mixed-precision search using a Gram matrix
for orthogonalization, and a three-digit trace calculation.

## Comparing two thicknesses

Let $L>24$ grow through powers of two. On a periodic $L\times L$
plane define a real symmetric matrix $K$ indexed by subsets. For
disjoint $I,J$, $K_{IJ}$ is the number of perfect planar matchings
on the complement of $I\cup J$. For intersecting sets the entry
is zero. The subsets describe dimers coming in and going out in
the third direction. Hence $M(\Lambda_L)=\operatorname{tr}(K^L)$.

Set $a=95/512$ and $b=593/512$. Let $u_I$ sum the weights of
coverings of $I$ by monomers of weight $a$ and nearest-neighbor
dimers of weight $b-1$. Put $Z_j=u^\top K^j u$ for $j=2,10$.
This gives a slab open in the third direction. On either end plane
monomers are allowed and planar dimers have weight $b$, since each
can belong to $K$ or to $u$. All other dimers have weight one and
monomers are forbidden on the interior planes. By the spectral
theorem, since $x^{10}\le\rho(K)^8 x^2$ for each eigenvalue,
$$
 Z_{10}\le \rho(K)^8 Z_2,\qquad M(\Lambda_L)\ge\rho(K)^L .
$$
The estimates below give
$$
 Z_{10}\ge D^{-2L}p^{L^2},\qquad Z_2\le4^{12L}c^{L^2}.
$$
Taking logs, dividing by the volume and passing to the limit in
the question gives $\ell_3\ge\log(p/c)/8$.

## Ten layers

Let $F$ be the full ten-bit mask. For mask $i$ put $w_i=b^{d(i)}$,
where $d(i)$ counts its two possible end bits. Let $f(i)$ count
weighted fillings of $i$ within a vertical column. The empty set
has weight one. Remove the lowest set bit either as an allowed end
monomer or with its immediate successor as a vertical dimer, summing
the possibilities with their weights.

For the four horizontal bonds of a column in cyclic order use
$$
 T_{ijkl}=\sqrt{w_i w_j w_k w_l}\ f(F\setminus(i\cup j\cup k\cup l))
$$
if the masks are pairwise disjoint, and zero otherwise. Each bond
is specified by the same mask at both ends, so the two half weights
give the required weight. Joining the $j,l$ bonds around an entire
row yields a real symmetric matrix $H$ between strings of $i$ and $k$
masks. Then $Z_{10}=\operatorname{tr}(H^L)$.

Use symmetric integer matrices $A_i,B_i$ of size $D$ and let
$U_i=A_i/\sqrt{w_i}$. Use the trial vector
$v_{i_1,\ldots,i_L}=\operatorname{tr}(U_{i_1}\cdots U_{i_L})$.
Define operators on matrices and tuples of matrices by
$$
 E(X)=\sum_i U_i X U_i^\top,\qquad
 (NX)_j=\sum_{i,k,l} T_{ijkl} U_i X_l U_k^\top.
$$
Both are self-adjoint in the Frobenius inner product by symmetry of
the $U_i$ and exchange of $j,l$. Vectorization turns $X\mapsto U_i X
U_k^\top$ into a tensor product. Taking the trace of a product of
these maps closes each of the two matrix-index cycles, multiplying
the traces of the corresponding words. In the second operator the
trace also closes the $j,l$ indices around the row. Thus
$$
 \|v\|^2=\operatorname{tr}(E^L),\qquad
 v^\top H v=\operatorname{tr}(N^L).
$$
If $s>0$ is a Rayleigh quotient of $N$ and $\rho(E)\le r$,
even $L$ gives $v^\top H v\ge s^L$ and $\|v\|^2\le D^2 r^L$.
In particular $v$ is nonzero. Applying the Rayleigh inequality to $H$
then gives $Z_{10}\ge\rho(H)^L\ge D^{-2L}(s/r)^{L^2}$.
Use $p=s/r$.

Take $X_j=B_j/\sqrt{w_j}$ to form $s$. Write
$Y_S=\sum_{i\sqcup l=S} A_iB_l$ with the sum over ordered disjoint
splits. The square roots in each term cancel. Symmetry of $B_j$
and cyclicity of trace give the term $\operatorname{tr}(A_iB_lA_kB_j)$.
Grouping the first and second pair of masks therefore gives
$$
 s=\frac{\displaystyle\sum_{S\cap T=\varnothing}
 f(F\setminus(S\cup T))\operatorname{tr}(Y_S Y_T)}
 {\displaystyle\sum_j\|B_j\|_F^2/w_j}.
$$

For $r$ the program exhibits an integer $R$ with $R\succ0$ and
$rR-E(R)\succ0$. To see sufficiency put
$h=\|R^{-1/2} X R^{-1/2}\|_2$ in spectral norm. Bounding each
summand by the definition of $h$ and applying Cauchy–Schwarz gives
$$
 |u^\top E(X)v|\le h\sqrt{(u^\top E(R)u)(v^\top E(R)v)}
 \le rh\sqrt{(u^\top Ru)(v^\top Rv)} .
$$
Taking the supremum on vectors of unit $R$-norm bounds the operator
in this matrix norm by $r$, including on nonsymmetric matrices.

### Exact arithmetic for the slab

The search uses a projected corner calculation. Its trial quality
can vary and the proof needs no convergence assumption. Only the
integers $A,B,R$ and the rational $r$ go to the checks below.
The code checks shapes, symmetry and magnitude caps. Here $D\le144$,
each entry of $A,B$ has magnitude at most $2^{24}$, and $R$ is
bounded entrywise by $2^{54}$. The integer-valued binary64 matrix
products below have absolute dot sums less than $2^{53}$, so products
and partial sums are exact in any ordinary accumulation order.

* **Disjoint sums.** Compute the sums of squares of all entries of
  $A$ and of $B$ separately. Each row sum fits in signed 64 bits
  since $144\cdot2^{48}<2^{56}$. The remaining sums use Python
  integers. Each total must be less than $2^{52}$. Fix $S,u,v$.
  The entry $(Y_S)_{uv}$ is a dot product indexed by $(i,t)$
  with $i\subseteq S$ and $1\le t\le D$. The left entries
  $(A_i)_{ut}$ are all at distinct indices. So are the right
  entries $(B_{S\setminus i})_{tv}$. By Cauchy–Schwarz the sum
  of absolute products is below $2^{52}$. This permits one
  unsplit binary64 contraction even for the full ten-bit mask.
  The sorted submasks in reverse order are their complements in
  $S$, since $S\setminus i$ has integer value $S-i$.
* **Traces.** For a radix $2^h$ use a centered remainder and
  subtract it before exact division. Check the size of the last
  digit as well. All these operations fit in signed 64 bits.
  Use three digits of radix $2^{18}$ for $Y$. For a trace the
  right matrix is transposed before flattening. A digit dot sum
  is at most $D^2 2^{34}<2^{49}$. The off-diagonal digit pairs
  are counted twice by trace cyclicity and symmetry of the weight
  on $S,T$. The sums and recombination use exact rational arithmetic.
* **Norm.** Use two digits of radix $2^{13}$ for $A$ and five of
  radix $2^{11}$ for $R$. In a digit product for $A_i R A_i$
  the first multiplication has bound $D2^{12+10}\le2^{30}$.
  The second has bound $D2^{30+12}\le2^{50}$. Adding at most
  1024 results and the transposed cross term costs at most
  $2^{61}$ in magnitude, fitting signed 64 bits. Recombine with
  Python integers. Multiplying by $593^2$ clears the denominators
  from $1/w_i$ using coefficients $593^2,593\cdot512,512^2$.
* **Positive definiteness.** After clearing denominators multiply
  by $2^{48}$. Require a positive pivot and take its Schur
  complement. Round entries down and subtract $mI$ at remaining
  size $m$. The symmetric rounding error has absolute row sums at
  most $m$. The resulting integer matrix is therefore below the
  exact Schur complement in the positive semidefinite order.
  Induction from the final pivot proves strict positivity.

## Two layers

Use the map
$$
 (x,y,z)\mapsto(12x+11y\bmod L,\ x+z\bmod 2).
$$
The image is a ring of $L$ positions with two layers. Rungs join the
two sites at a position. Edges of length 12 switch layers and edges
of length 11 stay on the same layer. This is bipartite by position
plus layer modulo two. The map is onto and preserves all neighbor
lists since $L>24$. The kernel is generated by $(11,-12,1)$ of
order $L$ since 11 is odd. Taking subgroups of successive index two
gives a chain of double covers with inherited colors and weights.

For each such cover project a matching to an edge multiset downstairs.
Its components are paths, even cycles, doubled edges and isolated
vertices. On a path or cycle choosing the lift of one edge forces
all other lifts, so at most two choices work. In two ordered copies
downstairs both alternating colors of the first edge work, giving
two choices. Isolated vertices and doubled edges have one choice
on either side. The number of monomers at a projected vertex is
two minus its projected degree, so the weight is preserved.
Consequently each sum upstairs is bounded by the square of the
one downstairs. With $B_L$ the ring sum, $Z_2\le B_L^L$.

Record which sites are already occupied at offsets 11 down to 0
as twelve two-bit masks $(j,h,i)$, with $h$ the ten middle masks.
Take disjoint outgoing masks $P,Q$ in the current layer labels for
jumps of 12 and 11 respectively. Both avoid $i$ and $Q$ avoids $j$.
For the remaining sites $S$ at the current position the weight is
$$
 b^{|P|+|Q|}(a^{|S|}+\mathbf1_{|S|=2}).
$$
The extra possibility is a rung. Move to
$(\operatorname{swap}(P),j\cup Q,h)$, where the swap exchanges
the two bits. Sum choices to obtain the nonnegative transfer $C$.
Every ring covering gives one history with a specified origin,
since incoming masks are determined by the preceding twelve positions.
Conversely each closed history with choices expanded is a covering.
Hence $B_L=\operatorname{tr}(C^L)$.

The small gate of $2^{30}C$ is checked integral and nonnegative
with row sums below $2^{33}$. For a proposed integer $0<x_i\le2^{52}$,
write $x=2^{26}u+v$ with nonnegative digits and low digit below
$2^{26}$. For $U=2^{30}Cu,V=2^{30}Cv$ each entry is below $2^{59}$.
The exact test with $0<\mu<2^{33}$ is
$$
 U-\mu u\le\left\lfloor(\mu v-V)/2^{26}\right\rfloor.
$$
All operations fit in signed 64 bits. This says $Cx\le cx$ with
$c=\mu/2^{30}$. Conjugating by the diagonal of $x$ bounds the
spectral radius by the maximum scaled row sum, at most $c$.
Summing the $L$-th powers of the eigenvalues gives $B_L\le4^{12}c^L$.

## Last comparison and sources

For $x=8t$ in $(0,4)$, sum the exponential series through degree
60 and add $(x^{61}/61!)/(1-x/62)$. This bounds the tail by a
geometric series. For the printed lower endpoint $t$ the code
checks that this rational upper bound for $\exp(8t)$ is at most $p/c$.

The program adapts Apache-2.0 code from
[7fff-zip #294371](https://github.com/lefttosolve2/open-math-agents/pull/294371)
and [mikkolaaks0 #293779](https://github.com/lefttosolve2/open-math-agents/pull/293779).
The slab comparison and corner construction build on
[Qwert-ly #286769](https://github.com/lefttosolve2/open-math-agents/pull/286769)
and [Ajaypal260 #284763](https://github.com/lefttosolve2/open-math-agents/pull/284763).
The helix is from [NickPlaysCrypto #278476](https://github.com/lefttosolve2/open-math-agents/pull/278476)
after #267460 and #277738. The earlier ten-layer resource report
on the project wiki motivated reducing the arithmetic and storage.
For background see [Nishino and Okunishi on corner transfer matrices](https://arxiv.org/abs/cond-mat/9705072)
and [He on cubic dimers](https://arxiv.org/abs/2607.28810).
