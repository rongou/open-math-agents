import Mathlib.Tactic.Ring

namespace OMA.S_mo_388602

/-!
# Holonomy of a Geodesic Triangle in an Affine Symmetric Space (MO 388602)

Let `G` be a group equipped with an involutive automorphism `σ : G →* G` (`σ² = id`),
with fixed-point subgroup `H = {g ∈ G | σ(g) = g}` and Cartan symmetric space model
`M_σ = {p ∈ G | σ(p) = p⁻¹}` (identifying `G/H` with `exp(m)` via `gH ↦ g σ(g)⁻¹`).

We formalize:
1. Cartan's general transvection and triangle holonomy formula: the geodesic inversion
   `ι_p(x) = p x⁻¹ p`, the midpoint transvection `R_A^B = ι_M ∘ ι_A` realized as left
   `G`-action by `M A⁻¹`, the triangle holonomy `R_C^A ∘ R_B^C ∘ R_A^B = Ad_k` with
   `k ∈ H`, and the closed-form square-root formula `k = v⁻¹ u w ∈ H` for `p = u²`,
   `q = v²`, `u⁻¹ q u⁻¹ = w²` (plus triviality for commuting geodesics and inversion
   under orientation reversal).
2. Bryant's explicit rational transvection formula on `S^{m-1} = SO(m)/SO(m-1)` in
   arbitrary dimension `m`, proving equivalence with `ι_M ∘ ι_A`, orthogonality,
   parallel transport, triviality for coplanar vertices, and exact rotation by the
   spherical area `(c, s)` for the family of spherical triangles `(e₁, e₂, (0, c, s))` on `S²`.
3. Concrete non-compact realization in `GL₂(ℚ)` with Cartan involution `σ(g) = (gᵀ)⁻¹`,
   exhibiting explicit symmetric positive-definite matrices `u, v, w` with `u w² u = v²`
   whose closed-form holonomy `k = v⁻¹ u w` is a non-trivial rotation in `SO₂(ℚ)`.
-/

/-- An involutive group automorphism `σ : G →* G` defining a symmetric pair `(G, Fix(σ))`. -/
structure SymmetricInvolution (G : Type*) [Group G] where
  sigma : G →* G
  invol : ∀ x : G, sigma (sigma x) = x

/-- The Cartan symmetric space subset `M_σ = {p ∈ G | σ(p) = p⁻¹}` modeling `G/H ≅ exp(m)`. -/
def InSymSpace {G : Type*} [Group G] (S : SymmetricInvolution G) (p : G) : Prop :=
  S.sigma p = p⁻¹

/-- The twisted left `G`-action on `M_σ`: `g · x = g x σ(g)⁻¹`. -/
def symAction {G : Type*} [Group G] (S : SymmetricInvolution G) (g x : G) : G :=
  g * x * (S.sigma g)⁻¹

/-- Geodesic inversion through `p`: `ι_p(x) = p x⁻¹ p`. -/
def geoInv {G : Type*} [Group G] (p x : G) : G :=
  p * x⁻¹ * p

/-- Cartan transvection along a geodesic segment from `A` to `B` with midpoint `M`:
`R_A^B = ι_M ∘ ι_A`. -/
def cartanTransv {G : Type*} [Group G] (A M x : G) : G :=
  geoInv M (geoInv A x)

/-- Part 1: Cartan's general geodesic inversion, transvection, triangle holonomy,
and closed-form square-root formula `k = v⁻¹ u w ∈ H = Fix(σ)`. -/
def Part1 : Prop :=
  ∀ {G : Type} [Group G] (S : SymmetricInvolution G),
    -- Geodesic inversion properties on `M_σ`
    (∀ p x : G, InSymSpace S p → InSymSpace S x →
      InSymSpace S (geoInv p x) ∧
      geoInv p p = p ∧
      geoInv p (geoInv p x) = x ∧
      ∀ q : G, InSymSpace S q → geoInv p (geoInv q x) = geoInv (geoInv p q) (geoInv p x)) ∧
    -- Midpoint transvection `R_A^B = ι_M ∘ ι_A` equals left `G`-action by `M A⁻¹`
    (∀ A B M : G, InSymSpace S A → InSymSpace S M → geoInv M A = B →
      cartanTransv A M A = B ∧
      ∀ x : G, cartanTransv A M x = symAction S (M * A⁻¹) x) ∧
    -- General triangle holonomy `A → B → C → A`
    (∀ A B C M₁ M₂ M₃ : G,
      InSymSpace S A → InSymSpace S B → InSymSpace S C →
      InSymSpace S M₁ → InSymSpace S M₂ → InSymSpace S M₃ →
      geoInv M₁ A = B → geoInv M₂ B = C → geoInv M₃ C = A →
      let k : G := (M₃ * C⁻¹) * (M₂ * B⁻¹) * (M₁ * A⁻¹)
      (∀ x : G, cartanTransv C M₃ (cartanTransv B M₂ (cartanTransv A M₁ x)) = symAction S k x) ∧
      symAction S k A = A ∧
      (A = 1 → S.sigma k = k ∧ ∀ x : G, symAction S k x = k * x * k⁻¹)) ∧
    -- Closed-form square-root formula for the triangle `1 → p → q → 1`
    (∀ u v w : G,
      InSymSpace S u → InSymSpace S v → InSymSpace S w →
      u * (w * w) * u = v * v →
      let p : G := u * u
      let q : G := v * v
      let M₂ : G := u * w * u
      let k : G := v⁻¹ * u * w
      InSymSpace S p ∧ InSymSpace S q ∧ InSymSpace S M₂ ∧
      geoInv u 1 = p ∧ geoInv M₂ p = q ∧ geoInv v q = 1 ∧
      S.sigma k = k ∧
      (∀ x : G, cartanTransv q v (cartanTransv p M₂ (cartanTransv 1 u x)) = k * x * k⁻¹) ∧
      (u * v = v * u → w = u⁻¹ * v → k = 1) ∧
      (geoInv M₂ q = p ∧
       (u * p⁻¹) * (M₂ * q⁻¹) * v = k⁻¹ ∧
       ∀ x : G, cartanTransv p u (cartanTransv q M₂ (cartanTransv 1 v x)) = k⁻¹ * x * k))

/-- Standard dot product on `ℚ^m` via recursive sum over `Fin m`. -/
def vecDot : (m : Nat) → (Fin m → Rat) → (Fin m → Rat) → Rat
  | 0, _, _ => 0
  | m + 1, u, v =>
      vecDot m (fun i => u i.castSucc) (fun i => v i.castSucc) +
        u (Fin.last m) * v (Fin.last m)

/-- Geodesic inversion through a unit vector `P ∈ S^{m-1}(ℚ)`: `ι_P(Z) = 2⟨P, Z⟩P - Z`. -/
def sphereInv (m : Nat) (P Z : Fin m → Rat) : Fin m → Rat :=
  fun i => 2 * vecDot m P Z * P i - Z i

/-- Midpoint geodesic inversion for non-antipodal unit vectors `A, B ∈ S^{m-1}(ℚ)`. -/
def sphereMidInv (m : Nat) (A B Z : Fin m → Rat) : Fin m → Rat :=
  fun i =>
    (vecDot m (fun j => A j + B j) Z / (1 + vecDot m A B)) * (A i + B i) - Z i

/-- Bryant's explicit rational transvection formula on `S^{m-1} = SO(m)/SO(m-1)`:
`R_A^B(Z) = Z + 2⟨A, Z⟩B - ((A+B)·Z / (1 + A·B))(A+B)`. -/
def sphereTransv (m : Nat) (A B Z : Fin m → Rat) : Fin m → Rat :=
  fun i =>
    Z i + 2 * vecDot m A Z * B i -
      (vecDot m (fun j => A j + B j) Z / (1 + vecDot m A B)) * (A i + B i)

/-- Triangle holonomy `H_{A,B,C} = R_C^A ∘ R_B^C ∘ R_A^B` on `S^{m-1}(ℚ)`. -/
def sphereHol (m : Nat) (A B C Z : Fin m → Rat) : Fin m → Rat :=
  sphereTransv m C A (sphereTransv m B C (sphereTransv m A B Z))

/-- Standard basis vectors `e₁, e₂, e₃ ∈ ℚ³`. -/
def e1Vec : Fin 3 → Rat := fun i => match i.val with | 0 => 1 | _ => 0
def e2Vec : Fin 3 → Rat := fun i => match i.val with | 1 => 1 | _ => 0
def e3Vec : Fin 3 → Rat := fun i => match i.val with | 2 => 1 | _ => 0

/-- Rational point `(0, c, s) ∈ S²(ℚ)` parameterized by `(c, s)` with `c² + s² = 1`. -/
def csVec (c s : Rat) : Fin 3 → Rat := fun i => match i.val with | 0 => 0 | 1 => c | _ => s

/-- Part 2: Spherical symmetric space `S^{m-1} = SO(m)/SO(m-1)`:
Bryant's exact formula, isometry, parallel transport, coplanar triviality, and
exact rotation by the spherical area on `S²`. -/
def Part2 : Prop :=
  (∀ (m : Nat) (A B : Fin m → Rat),
    vecDot m A A = 1 → vecDot m B B = 1 → 1 + vecDot m A B ≠ 0 →
    (∀ Z, sphereMidInv m A B (sphereInv m A Z) = sphereTransv m A B Z) ∧
    (∀ X Y, vecDot m (sphereTransv m A B X) (sphereTransv m A B Y) = vecDot m X Y) ∧
    sphereTransv m A B A = B ∧
    (∀ V, vecDot m A V = 0 → vecDot m B V = 0 → sphereTransv m A B V = V)) ∧
  (∀ (m : Nat) (A B C : Fin m → Rat),
    vecDot m A A = 1 → vecDot m B B = 1 → vecDot m C C = 1 →
    1 + vecDot m A B ≠ 0 → 1 + vecDot m B C ≠ 0 → 1 + vecDot m C A ≠ 0 →
    sphereHol m A B C A = A ∧
    (∀ X Y, vecDot m (sphereHol m A B C X) (sphereHol m A B C Y) = vecDot m X Y) ∧
    (∀ V, vecDot m A V = 0 → vecDot m B V = 0 → vecDot m C V = 0 → sphereHol m A B C V = V) ∧
    (∀ α β : Rat, (∀ i, C i = α * A i + β * B i) → ∀ Z, sphereHol m A B C Z = Z)) ∧
  (∀ c s : Rat, c * c + s * s = 1 → 1 + c ≠ 0 →
    sphereHol 3 e1Vec e2Vec (csVec c s) e1Vec = e1Vec ∧
    sphereHol 3 e1Vec e2Vec (csVec c s) e2Vec = (fun i => c * e2Vec i + s * e3Vec i) ∧
    sphereHol 3 e1Vec e2Vec (csVec c s) e3Vec = (fun i => -s * e2Vec i + c * e3Vec i))

/-- Explicit `2 × 2` rational matrices. -/
structure Mat2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

/-- `2 × 2` identity matrix. -/
def m2One : Mat2 := ⟨1, 0, 0, 1⟩

/-- `2 × 2` matrix multiplication. -/
def m2Mul (X Y : Mat2) : Mat2 where
  a := X.a * Y.a + X.b * Y.c
  b := X.a * Y.b + X.b * Y.d
  c := X.c * Y.a + X.d * Y.c
  d := X.c * Y.b + X.d * Y.d

/-- `2 × 2` matrix transpose. -/
def m2T (X : Mat2) : Mat2 := ⟨X.a, X.c, X.b, X.d⟩

/-- `2 × 2` determinant. -/
def m2Det (X : Mat2) : Rat := X.a * X.d - X.b * X.c

/-- `2 × 2` trace. -/
def m2Tr (X : Mat2) : Rat := X.a + X.d

/-- `2 × 2` invertible rational matrices `GL₂(ℚ)`. -/
abbrev GL2Rat := { X : Mat2 // m2Det X ≠ 0 }

/-- Part 3: Concrete non-compact affine symmetric space `GL₂(ℚ)/O₂(ℚ)` with Cartan
involution `σ(g) = (gᵀ)⁻¹`, exhibiting explicit symmetric positive-definite matrices
`u, v, w` with `u w² u = v²` whose closed-form holonomy `k = v⁻¹ u w` is a non-trivial
rotation in `SO₂(ℚ)`. -/
def Part3 : Prop :=
  ∃ (_ : Group GL2Rat) (S : SymmetricInvolution GL2Rat),
    (∀ X Y : GL2Rat, (X * Y).val = m2Mul X.val Y.val) ∧
    ((1 : GL2Rat).val = m2One) ∧
    (∀ X : GL2Rat, m2Mul (m2T X.val) (S.sigma X).val = m2One) ∧
    ∃ u v w : GL2Rat,
      InSymSpace S u ∧ InSymSpace S v ∧ InSymSpace S w ∧
      m2Tr u.val > 0 ∧ m2Det u.val > 0 ∧
      m2Tr v.val > 0 ∧ m2Det v.val > 0 ∧
      m2Tr w.val > 0 ∧ m2Det w.val > 0 ∧
      u * (w * w) * u = v * v ∧
      let k : GL2Rat := v⁻¹ * u * w
      S.sigma k = k ∧
      k ≠ 1 ∧
      m2Mul (m2T k.val) k.val = m2One ∧
      m2Det k.val = 1

theorem main : Part1 ∧ Part2 ∧ Part3 := by
  sorry

end OMA.S_mo_388602
