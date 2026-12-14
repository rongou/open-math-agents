import Mathlib.Init

/-!
# Riemannian Manifolds with Maximal Number of Symmetries (MO 509263)

On an $m$-dimensional Riemannian manifold $(M, g)$, the Killing equation
$\nabla_i X_j + \nabla_j X_i = 0$ closes into a first-order Pfaffian system for the 1-jet
$(X_k, Y_{jk} = \nabla_j X_k)$ via Kostant's second-order identity
$\nabla_i \nabla_j X_k = R^l_{\ ijk} X_l$, bounding the dimension of the Killing Lie algebra
by $m + \binom{m}{2} = \frac{m(m+1)}{2}$. While constant sectional curvature
$R_{ijkl} = k_0 (g_{ik} g_{jl} - g_{il} g_{jk})$ guarantees $\frac{m(m+1)}{2}$ local
Killing vector fields (Property 1), global existence (Property 2) can be obstructed by
$\pi_1(M)$-monodromy even on complete flat manifolds such as the torus $T^m = \mathbb{R}^m/\mathbb{Z}^m$.

This formalization establishes four complementary results:

1. **Exact 1-jet dimension count**: The upper-triangular basis of skew-symmetric $m \times m$
   matrices has cardinality $\binom{m}{2} = m(m-1)/2$, giving total 1-jet dimension
   $m + \binom{m}{2} = m(m+1)/2$, with $2 \cdot \mathrm{maxSymDim}(m) = m(m+1)$ and
   $m < \mathrm{maxSymDim}(m)$ for all $m \ge 2$.
2. **Kostant's second-order Killing identity**: Over any commutative ring `R`, any tensor
   `T i j k` (representing $\nabla_i \nabla_j X_k$) skew in its last two indices and with
   commutator `C i j k = T i j k - T j i k` satisfying skew-symmetry and the first Bianchi
   identity obeys `2 * T i j k = 2 * C k j i`; hence `T i j k = C k j i` whenever `2` is
   cancellative in `R`.
3. **Constant-curvature Riemann tensor identities**: For any symmetric bilinear form `g` and
   constant `k₀` over `R`, `constCurvRiem R g k₀ i j k l = k₀ (g i k * g j l - g i l * g j k)`
   satisfies pair skew-symmetry, pair-interchange symmetry, the algebraic first Bianchi
   identity, and the sectional-curvature identity `R_{ijij} = k₀ (g_{ii} g_{jj} - g_{ij}²)`.
4. **Global monodromy obstruction on the flat torus $T^m$ (`(1) ↛ (2)`)**:
   An affine Killing field `X(x) = a + B x` (`Bᵀ = -B`) descends to a $\mathbb{Z}^m$-periodic
   global Killing field on $T^m$ if and only if `B = 0`. Thus for every $m \ge 2$, there
   exists a nonzero local rotational Killing field obstructed from descending to $T^m$,
   reducing the global Killing dimension from $m(m+1)/2$ down to $m$.
-/

namespace OMA.S_mo_509263

/-- A commutative ring with unity. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_zero : ∀ a : Carrier, add a zero = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)

/-- Dimension `m(m - 1)/2` of the skew-symmetric Lie algebra `so(m)`. -/
def skewDim (m : Nat) : Nat := m * (m - 1) / 2

/-- Maximal Killing / isometry dimension `m(m + 1)/2` in dimension `m`. -/
def maxSymDim (m : Nat) : Nat := m * (m + 1) / 2

/-- Explicit enumeration of strictly upper-triangular index pairs `(i, j)` with `i < j < m`
forming the canonical basis of `so(m)`. -/
def upperPairsAux : (k : Nat) → List (Nat × Nat)
  | 0 => []
  | k + 1 =>
    upperPairsAux k ++ (List.range k).map (fun i => (i, k))

/-- Algebraic data of the second covariant derivative `T i j k = ∇_i ∇_j X_k` and curvature
commutator `C i j k = (∇_i ∇_j - ∇_j ∇_i) X_k` of a Killing vector field `X`. -/
structure KillingJetData (R : CommRingData) (Idx : Type) where
  T : Idx → Idx → Idx → R.Carrier
  C : Idx → Idx → Idx → R.Carrier
  killing_skew : ∀ i j k : Idx, R.add (T i j k) (T i k j) = R.zero
  ricci_comm : ∀ i j k : Idx, R.add (T i j k) (R.neg (T j i k)) = C i j k
  curv_skew : ∀ i j k : Idx, R.add (C i j k) (C j i k) = R.zero
  bianchi1 : ∀ i j k : Idx, R.add (R.add (C i j k) (C j k i)) (C k i j) = R.zero

/-- Constant-curvature Riemann tensor `R_{ijkl} = k₀ (g_{ik} g_{jl} - g_{il} g_{jk})`. -/
def constCurvRiem (R : CommRingData) {Idx : Type} (g : Idx → Idx → R.Carrier)
    (k0 : R.Carrier) (i j k l : Idx) : R.Carrier :=
  R.mul k0 (R.add (R.mul (g i k) (g j l)) (R.neg (R.mul (g i l) (g j k))))

/-- Finite sum of `f k` for `0 ≤ k < m` inside `Fin n`. -/
def intSumAux {n : Nat} (f : Fin n → Int) : (m : Nat) → m ≤ n → Int
  | 0, _ => 0
  | m + 1, hm => intSumAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩

/-- An affine Killing field `X(x) = trans + rot · x` on Euclidean space `ℤ^m` (representing
the local Killing Lie algebra `iso(ℝ^m)` of dimension `m(m + 1)/2`), with skew-symmetric
rotational part `rot`. -/
structure AffineKilling (m : Nat) where
  trans : Fin m → Int
  rot : Fin m → Fin m → Int
  rot_skew : ∀ i j : Fin m, rot i j + rot j i = 0

/-- Evaluation of an affine Killing field at `x : Fin m → Int`. -/
def evalAffineKilling {m : Nat} (K : AffineKilling m) (x : Fin m → Int) (i : Fin m) : Int :=
  K.trans i + intSumAux (fun j => K.rot i j * x j) m (Nat.le_refl m)

/-- A local affine Killing field descends to the flat torus `T^m = ℝ^m / ℤ^m` iff it is
invariant under all lattice translations `v : Fin m → Int`. -/
def IsTorusPeriodic {m : Nat} (K : AffineKilling m) : Prop :=
  ∀ (x v : Fin m → Int) (i : Fin m),
    evalAffineKilling K (fun j => x j + v j) i = evalAffineKilling K x i

/--
Main theorem for MO 509263 (*Riemannian manifolds with maximal number of symmetries*):

1. **1-jet dimension count**: For every `m : Nat`, `(upperPairsAux m).length = skewDim m`,
   every pair `(i, j) ∈ upperPairsAux m` satisfies `i < j ∧ j < m`, `m + skewDim m = maxSymDim m`,
   `2 * maxSymDim m = m * (m + 1)`, and `2 ≤ m → m < maxSymDim m`.
2. **Kostant second-order Killing identity**: For every `KillingJetData R Idx` `K` and indices
   `i j k`, `2 · T i j k = 2 · C k j i`; whenever `2` is cancellative in `R`,
   `T i j k = C k j i`.
3. **Constant-curvature Riemann tensor identities**: For every symmetric form `g` and constant
   `k₀` over `R`, `constCurvRiem R g k₀` is skew in `(i, j)`, skew in `(k, l)`, pair-symmetric
   `(i, j) ↔ (k, l)`, satisfies the first Bianchi identity, and satisfies
   `R_{ijij} = k₀ (g_{ii} g_{jj} - g_{ij}²)`.
4. **Flat torus monodromy obstruction (`(1) ↛ (2)`)**: For every `m : Nat`, an affine Killing
   field `K : AffineKilling m` is `ℤ^m`-periodic iff `K.rot = 0`; moreover, for every `m ≥ 2`,
   there exists a local affine Killing field `K : AffineKilling m` that is not `ℤ^m`-periodic,
   witnessing the strict gap `m < maxSymDim m` between global and local Killing dimensions on `T^m`.
-/
theorem main :
    (∀ m : Nat,
      (upperPairsAux m).length = skewDim m ∧
      (∀ p : Nat × Nat, p ∈ upperPairsAux m → p.1 < p.2 ∧ p.2 < m) ∧
      m + skewDim m = maxSymDim m ∧
      2 * maxSymDim m = m * (m + 1) ∧
      (2 ≤ m → m < maxSymDim m)) ∧
    (∀ (R : CommRingData) (Idx : Type) (K : KillingJetData R Idx) (i j k : Idx),
      R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) ∧
      ((∀ x y : R.Carrier, R.add x x = R.add y y → x = y) → K.T i j k = K.C k j i)) ∧
    (∀ (R : CommRingData) (Idx : Type) (g : Idx → Idx → R.Carrier)
      (_hg : ∀ a b : Idx, g a b = g b a) (k0 : R.Carrier) (i j k l : Idx),
      R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 j i k l) = R.zero ∧
      R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 i j l k) = R.zero ∧
      constCurvRiem R g k0 i j k l = constCurvRiem R g k0 k l i j ∧
      R.add (R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 i k l j))
        (constCurvRiem R g k0 i l j k) = R.zero ∧
      constCurvRiem R g k0 i j i j =
        R.mul k0 (R.add (R.mul (g i i) (g j j)) (R.neg (R.mul (g i j) (g i j))))) ∧
    (∀ m : Nat,
      (∀ K : AffineKilling m, IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0) ∧
      (2 ≤ m → ∃ K : AffineKilling m, ¬ IsTorusPeriodic K)) := by
  sorry

end OMA.S_mo_509263
