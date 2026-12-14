import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_141318

/-!
# Fixed-Point-Free Isometric S¹ Actions on Compact-Type Symmetric Spaces (`mo-141318`)

Consider a compact-type symmetric space `G / H` with `rank(G) > rank(H)`.
When `G` is a compact connected Lie group of rank `r` with maximal torus `T ≃ (ℝ / ℤ)^r`
and `H ≤ G` is a closed subgroup of rank `s < r`, every fixed point of a circle subgroup
`φ_v : ℝ / ℤ → T` acting by left translation on `G / H` forces a `G`-conjugate of `φ_v`
into `H`, hence a Weyl-group translate of `v` into the `s`-dimensional cocharacter subspace
of `H`. Since `s < r`, the Weyl orbit of that subspace lies in finitely many proper
rational hyperplanes of `ℤ^r`, so primitive lattice avoidance produces a faithful
circle subgroup `φ_v : ℝ / ℤ ↪ G` whose left-translation action on `G / H` is isometric
for every `G`-invariant metric and fixed-point-free.

We formalize:
1. Rank-drop orthogonal covector existence for any `s < r` integer vectors in `ℤ^r`.
2. Primitive lattice avoidance of finitely many proper hyperplanes in `ℤ^r`.
3. General existence of a faithful, fixed-point-free, isometric `S¹` action on `G / H`
   whenever `rank(G) = r > s = rank(H)`.
4. Explicit free isometric `S¹` action (Hopf rotation) on the odd-dimensional compact
   symmetric spaces `S^{2n-1} = SO(2n) / SO(2n-1)` (`rank = n > n - 1`).
5. Equal-rank contrast: every block-diagonal `S¹` rotation on the even-dimensional
   symmetric space `S^{2n} = SO(2n+1) / SO(2n)` (`rank = n = n`) admits a fixed point.
-/

/-- Standard integer dot product on `ℤ^r`. -/
def intDot {r : ℕ} (u v : Fin r → ℤ) : ℤ :=
  ∑ i : Fin r, u i * v i

/-- A vector `v ∈ ℤ^r` is primitive (unimodular) if some integer covector pairs with it to `1`. -/
def IsPrimitiveVec {r : ℕ} (v : Fin r → ℤ) : Prop :=
  ∃ u : Fin r → ℤ, intDot u v = 1

/-- Membership of `v ∈ ℤ^r` in the `ℚ`-linear span of `s` integer vectors `B 0, ..., B (s-1)`. -/
def InRationalSpan {r s : ℕ} (B : Fin s → Fin r → ℤ) (v : Fin r → ℤ) : Prop :=
  ∃ (d : ℤ) (c : Fin s → ℤ), d ≠ 0 ∧ ∀ i : Fin r, d * v i = ∑ j : Fin s, c j * B j i

/-- Action of an `r × r` integer matrix on `ℤ^r`. -/
def intMatMulVec {r : ℕ} (M : Fin r → Fin r → ℤ) (v : Fin r → ℤ) : Fin r → ℤ :=
  fun i => ∑ j : Fin r, M i j * v j

/-- Invertibility of an `r × r` integer matrix over `ℤ` (elements of `GL_r(ℤ)`). -/
def IsUnimodular {r : ℕ} (M : Fin r → Fin r → ℤ) : Prop :=
  ∃ N : Fin r → Fin r → ℤ,
    (∀ v : Fin r → ℤ, intMatMulVec N (intMatMulVec M v) = v) ∧
    (∀ v : Fin r → ℤ, intMatMulVec M (intMatMulVec N v) = v)

/-- Parameterization `exp_T : ℝ^r → G` of a rank-`r` maximal torus `T ≃ (ℝ / ℤ)^r` in `G`. -/
structure MaximalTorusParam (G : Type*) [Group G] (r : ℕ) where
  toFun : (Fin r → ℝ) → G
  map_add : ∀ x y : Fin r → ℝ, toFun (x + y) = toFun x * toFun y
  ker_eq_int : ∀ x : Fin r → ℝ, toFun x = 1 ↔ ∀ i : Fin r, ∃ z : ℤ, x i = (z : ℝ)

/-- One-parameter circle subgroup `t ↦ exp_T(t • v)` associated to `v ∈ ℤ^r`. -/
def circleSubgroup {G : Type*} [Group G] {r : ℕ}
    (T : MaximalTorusParam G r) (v : Fin r → ℤ) (t : ℝ) : G :=
  T.toFun (fun i => t * (v i : ℝ))

/-- A distance function on `G / H` is `G`-left-invariant. -/
def IsGInvariantMetric {G : Type*} [Group G] (H : Subgroup G)
    (d : (G ⧸ H) → (G ⧸ H) → ℝ) : Prop :=
  ∀ (g : G) (x y : G ⧸ H), d (g • x) (g • y) = d x y

/-- A homomorphism `φ : ℝ → G` defines a faithful `S¹ = ℝ / ℤ` subgroup of `G`. -/
def IsFaithfulCircleAction {G : Type*} [Group G] (φ : ℝ → G) : Prop :=
  (∀ s t : ℝ, φ (s + t) = φ s * φ t) ∧
  (∀ t : ℝ, φ t = 1 ↔ ∃ z : ℤ, t = (z : ℝ))

/-- The left-translation action of `φ` on `G / H` has no global fixed point. -/
def HasNoFixedPoint {G : Type*} [Group G] (H : Subgroup G) (φ : ℝ → G) : Prop :=
  ∀ x : G ⧸ H, ∃ t : ℝ, φ t • x ≠ x

/-- Squared Euclidean distance on `ℝ^m`. -/
def euclidDistSq {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i - y i) ^ 2

/-- Standard Hopf `S¹` rotation on `ℝ^{2n}` rotating each coordinate pair `(2k, 2k+1)` by `2πt`. -/
noncomputable def hopfRotation (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) : Fin (2 * n) → ℝ :=
  fun i =>
    if h : i.1 % 2 = 0 then
      Real.cos (2 * Real.pi * t) * x i -
        Real.sin (2 * Real.pi * t) * x ⟨i.1 + 1, by omega⟩
    else
      Real.sin (2 * Real.pi * t) * x ⟨i.1 - 1, by omega⟩ +
        Real.cos (2 * Real.pi * t) * x i

/-- Block-diagonal `S¹` rotation on `ℝ^{2n+1}` with integer frequencies on the first `n` planes. -/
noncomputable def evenSphereRotation (n : ℕ) (freq : Fin n → ℤ) (t : ℝ)
    (x : Fin (2 * n + 1) → ℝ) : Fin (2 * n + 1) → ℝ :=
  fun i =>
    if h : i.1 < 2 * n then
      let k : Fin n := ⟨i.1 / 2, by omega⟩
      let θ : ℝ := 2 * Real.pi * (freq k : ℝ) * t
      if i.1 % 2 = 0 then
        Real.cos θ * x i - Real.sin θ * x ⟨i.1 + 1, by omega⟩
      else
        Real.sin θ * x ⟨i.1 - 1, by omega⟩ + Real.cos θ * x i
    else
      x i

theorem main :
    -- (1) Rank-drop orthogonal covector in `ℤ^r` for `s < r`
    (∀ (r s : ℕ), s < r → ∀ (B : Fin s → Fin r → ℤ),
      ∃ α : Fin r → ℤ, (∃ i : Fin r, α i ≠ 0) ∧ ∀ j : Fin s, intDot α (B j) = 0) ∧
    -- (2) Primitive lattice avoidance of finitely many proper hyperplanes in `ℤ^r`
    (∀ (r m : ℕ), 0 < r → ∀ (A : Fin m → Fin r → ℤ),
      (∀ k : Fin m, ∃ i : Fin r, A k i ≠ 0) →
      ∃ v : Fin r → ℤ, IsPrimitiveVec v ∧ ∀ k : Fin m, intDot (A k) v ≠ 0) ∧
    -- (3) General existence of a faithful, isometric, fixed-point-free `S¹` action on `G / H`
    (∀ (G : Type) [Group G] (H : Subgroup G) (r s m : ℕ), s < r →
      ∀ (T : MaximalTorusParam G r)
        (B : Fin s → Fin r → ℤ)
        (W : Fin m → Fin r → Fin r → ℤ),
        (∀ k : Fin m, IsUnimodular (W k)) →
        (∀ (v : Fin r → ℤ) (g : G),
          (∀ t : ℝ, g⁻¹ * circleSubgroup T v t * g ∈ H) →
          ∃ k : Fin m, InRationalSpan B (intMatMulVec (W k) v)) →
        ∃ v : Fin r → ℤ,
          IsPrimitiveVec v ∧
          IsFaithfulCircleAction (circleSubgroup T v) ∧
          (∀ d : (G ⧸ H) → (G ⧸ H) → ℝ, IsGInvariantMetric H d →
            ∀ (t : ℝ) (x y : G ⧸ H),
              d (circleSubgroup T v t • x) (circleSubgroup T v t • y) = d x y) ∧
          HasNoFixedPoint H (circleSubgroup T v)) ∧
    -- (4) Explicit free isometric `S¹` action on `S^{2n-1} = SO(2n) / SO(2n-1)`
    (∀ (n : ℕ), 0 < n →
      (∀ (t : ℝ) (x y : Fin (2 * n) → ℝ),
        euclidDistSq (hopfRotation n t x) (hopfRotation n t y) = euclidDistSq x y) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        (∑ i : Fin (2 * n), (hopfRotation n t x i) ^ 2) = ∑ i : Fin (2 * n), (x i) ^ 2) ∧
      (∀ (x : Fin (2 * n) → ℝ), hopfRotation n 0 x = x) ∧
      (∀ (s t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (s + t) x = hopfRotation n s (hopfRotation n t x)) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (t + 1) x = hopfRotation n t x) ∧
      (∀ (x : Fin (2 * n) → ℝ) (t : ℝ),
        (∑ i : Fin (2 * n), (x i) ^ 2 = 1) →
        hopfRotation n t x = x →
        ∃ z : ℤ, t = (z : ℝ))) ∧
    -- (5) Equal-rank contrast: every block-diagonal `S¹` rotation on `S^{2n}` fixes a point
    (∀ (n : ℕ) (freq : Fin n → ℤ),
      ∃ x : Fin (2 * n + 1) → ℝ,
        (∑ i : Fin (2 * n + 1), (x i) ^ 2 = 1) ∧
        ∀ t : ℝ, evenSphereRotation n freq t x = x) := by
  sorry

end OMA.S_mo_141318
