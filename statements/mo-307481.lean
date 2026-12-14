import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Cohomology of the Hilbert Square of a Degree 14 K3 Surface (`mo-307481`, Beauville–Donagi)

In Beauville–Donagi (*La variété des droites d'une hypersurface cubique de dimension 4*, 1985):
- Let `V = K^6` be a `6`-dimensional vector space (over a field `K` with `2 ≠ 0`), so `Λ²V` and
  `Λ²V*` are identified with the `15`-dimensional space `Skew6 K` of `6 × 6` skew-symmetric
  matrices (`Aᵀ = -A`), paired via the canonical trace pairing `skewPair A B = (1/2) tr(Aᵀ B)`.
- `G ⊂ ℙ(Λ²V)` is the Grassmannian of rank-`2` decomposable tensors `u ∧ v = u vᵀ - v uᵀ`.
- `Δ* ⊂ ℙ(Λ²V*)` is the Pfaffian cubic hypersurface `{[A] | pfaffian6 A = 0}` of skew forms of
  rank `≤ 4` (satisfying `pfaffian6 A ^ 2 = det A`).
- Choosing a `9`-dimensional subspace `L ⊂ Λ²V` (i.e. `ℙ(L) ≅ ℙ⁸`) gives a K3 surface `S = G ∩ L`
  of degree `deg Gr(2, 6) = 14` and a Pfaffian cubic fourfold `X = Δ* ∩ L⊥` in `L⊥ ≅ ℙ⁵`.
- Under the Beauville–Donagi isomorphism `F(X) ≅ S^[2]`, `H²(F, ℤ) = H²(S, ℤ) ⊕ ℤ δ`, where
  `l ∈ H²(S, ℤ)` is the hyperplane class (`l² = 14`), `2δ` is the exceptional divisor (`δ² = -2`),
  and `g ∈ H²(F, ℤ)` is the Plücker hyperplane class.

This file formalizes both the **linear-algebraic Beauville–Donagi incidence geometry** (Part 1)
and the **Beauville–Bogomolov–Fujiki (BBF) lattice determination `g = 2l - 5δ`** (Part 2):
1. For any two disjoint `2`-planes `P₁, P₂ ⊂ K⁶` whose Plücker tensors lie in `L`, every
   `A ∈ L⊥` already vanishes on `P₁` and `P₂`; imposing `A(P₁, P₂) = 0` cuts out a subspace
   `ℓ(P₁, P₂) ⊂ L⊥` of dimension `≥ 2` (and `= 2` generically, giving a line in `ℙ(L⊥)`)
   on which `det A = 0` and `pfaffian6 A = 0`, so `ℓ(P₁, P₂) ⊂ X`.
2. In the BBF cohomology lattice `H²(S^[2], ℤ) = H_S ⊕ ℤ δ` with `l² = 14`, `q(x + t δ) = x² - 2 t²`,
   and Fujiki quartic form `fujiki(α) = 3 q(α)²`, the class `g = 2l - 5δ` is primitive
   (`gcd 2 5 = 1`), satisfies `q(g) = 6`, `fujiki(g) = 108 = deg_Plücker(F(X))`,
   `⟨g, l⟩_q = 28`, `⟨g, δ⟩_q = 10`, and `g · C_δ = 5`; moreover, any class `g = a l - b δ`
   with `l`-coefficient `a = 2` (from `c₁(U₁∨ ⊗ U₂∨) = 2(l₁ + l₂)`), `q(g) = 6`, and
   `g · C_δ = b > 0` is uniquely `g = 2l - 5δ`.
-/

namespace OMA.S_mo_307481

/-- The `15`-dimensional space of `6 × 6` skew-symmetric matrices over `K`, modeling both
`Λ²(K⁶)` and `Λ²(K⁶)*`. -/
def Skew6 (K : Type*) [Field K] : Submodule K (Matrix (Fin 6) (Fin 6) K) where
  carrier := {A | A.transpose = -A}
  add_mem' := by
    intro A B hA hB
    change (A + B).transpose = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin 6) (Fin 6) K).transpose = -0
    simp
  smul_mem' := by
    intro c A hA
    change (c • A).transpose = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- The decomposable rank-`2` wedge tensor `u ∧ v = u vᵀ - v uᵀ` in `Skew6 K`. -/
def wedge2 {K : Type*} [Field K] (u v : Fin 6 → K) : Skew6 K :=
  ⟨Matrix.of (fun i j => u i * v j - v i * u j), by
    ext i j
    change u j * v i - v j * u i = -(u i * v j - v i * u j)
    ring⟩

/-- The canonical pairing between `A ∈ Λ²(K⁶)*` and `B ∈ Λ²(K⁶)`: `(1/2) tr(Aᵀ B)`. -/
def skewPair {K : Type*} [Field K] (A B : Skew6 K) : K :=
  (2 : K)⁻¹ * ∑ i : Fin 6, ∑ j : Fin 6, A.1 i j * B.1 i j

/-- The Pfaffian cubic polynomial on `6 × 6` skew-symmetric matrices, cutting out the
Pfaffian cubic hypersurface `Δ* = {A | pfaffian6 A = 0}` of matrices of rank `≤ 4`. -/
def pfaffian6 {K : Type*} [Field K] (A : Skew6 K) : K :=
  A.1 0 1 * A.1 2 3 * A.1 4 5 - A.1 0 1 * A.1 2 4 * A.1 3 5 + A.1 0 1 * A.1 2 5 * A.1 3 4 -
  A.1 0 2 * A.1 1 3 * A.1 4 5 + A.1 0 2 * A.1 1 4 * A.1 3 5 - A.1 0 2 * A.1 1 5 * A.1 3 4 +
  A.1 0 3 * A.1 1 2 * A.1 4 5 - A.1 0 3 * A.1 1 4 * A.1 2 5 + A.1 0 3 * A.1 1 5 * A.1 2 4 -
  A.1 0 4 * A.1 1 2 * A.1 3 5 + A.1 0 4 * A.1 1 3 * A.1 2 5 - A.1 0 4 * A.1 1 5 * A.1 2 3 +
  A.1 0 5 * A.1 1 2 * A.1 3 4 - A.1 0 5 * A.1 1 3 * A.1 2 4 + A.1 0 5 * A.1 1 4 * A.1 2 3

/-- The bilinear evaluation `uᵀ A v` of a skew form `A ∈ Skew6 K` on vectors `u, v ∈ K⁶`. -/
def skewEval {K : Type*} [Field K] (A : Skew6 K) (u v : Fin 6 → K) : K :=
  ∑ i : Fin 6, ∑ j : Fin 6, u i * A.1 i j * v j

/-- The orthogonal complement `L⊥ ⊂ Skew6 K` of a subspace `L ⊂ Skew6 K` under `skewPair`. -/
def skewPerp {K : Type*} [Field K] (L : Submodule K (Skew6 K)) : Submodule K (Skew6 K) where
  carrier := {A | ∀ B ∈ L, skewPair A B = 0}
  add_mem' := by
    intro A₁ A₂ h₁ h₂ B hB
    have s1 := h₁ B hB
    have s2 := h₂ B hB
    simp only [skewPair, Submodule.coe_add, Matrix.add_apply] at s1 s2 ⊢
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [mul_add, s1, s2, add_zero]
  zero_mem' := by
    intro B _
    simp [skewPair]
  smul_mem' := by
    intro c A hA B hB
    have s := hA B hB
    simp only [skewPair, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at s ⊢
    simp_rw [mul_assoc c, ← Finset.mul_sum]
    rw [mul_left_comm, s, mul_zero]

/-- The Beauville–Donagi incidence subspace `ℓ(P₁, P₂) ⊂ L⊥` associated to two `2`-planes
`P₁ = span(u₁, v₁)` and `P₂ = span(u₂, v₂)` in `K⁶`, consisting of all `A ∈ L⊥` vanishing
on `P₁ × P₂`. -/
def incidenceLine {K : Type*} [Field K] (L : Submodule K (Skew6 K))
    (u₁ v₁ u₂ v₂ : Fin 6 → K) : Submodule K (skewPerp L) where
  carrier := {A |
    skewEval A.1 u₁ u₂ = 0 ∧ skewEval A.1 u₁ v₂ = 0 ∧
    skewEval A.1 v₁ u₂ = 0 ∧ skewEval A.1 v₁ v₂ = 0}
  add_mem' := by
    intro A B hA hB
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [skewEval, AddMemClass.coe_add, Matrix.add_apply]
      simp only [skewEval] at hA hB
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      first | rw [hA.1, hB.1, add_zero] | rw [hA.2.1, hB.2.1, add_zero]
            | rw [hA.2.2.1, hB.2.2.1, add_zero] | rw [hA.2.2.2, hB.2.2.2, add_zero]
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [skewEval]
  smul_mem' := by
    intro c A hA
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [skewEval, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
      simp only [skewEval] at hA
      simp_rw [mul_left_comm _ c, ← mul_assoc, mul_assoc c, ← Finset.mul_sum]
      first | rw [hA.1, mul_zero] | rw [hA.2.1, mul_zero]
            | rw [hA.2.2.1, mul_zero] | rw [hA.2.2.2, mul_zero]

/-- A K3-type integer lattice `(H_S, b_S)` with a primitive polarization `l` of degree `14`
(`b_S l l = 14`), modeling `H²(S, ℤ)`. -/
structure K3Degree14Lattice (H : Type) [AddCommGroup H] where
  b : H → H → ℤ
  b_add_left : ∀ x y z, b (x + y) z = b x z + b y z
  b_add_right : ∀ x y z, b x (y + z) = b x y + b x z
  b_smul_left : ∀ (c : ℤ) x y, b (c • x) y = c * b x y
  b_smul_right : ∀ (c : ℤ) x y, b x (c • y) = c * b x y
  l : H
  l_deg14 : b l l = 14

/-- The Beauville–Bogomolov–Fujiki (BBF) bilinear pairing on `H²(S^[2], ℤ) = H_S ⊕ ℤ δ`,
where `(x, t)` represents `x + t δ` with `δ² = -2` and `H_S ⊥ δ`. -/
def bbfBilinear {H : Type} [AddCommGroup H] (Λ : K3Degree14Lattice H) (α β : H × ℤ) : ℤ :=
  Λ.b α.1 β.1 - 2 * α.2 * β.2

/-- The BBF quadratic form `q(x + t δ) = x² - 2 t²` on `H²(S^[2], ℤ)`. -/
def bbfQuad {H : Type} [AddCommGroup H] (Λ : K3Degree14Lattice H) (α : H × ℤ) : ℤ :=
  bbfBilinear Λ α α

/-- The Fujiki quartic intersection form `∫ α⁴ = 3 q(α)²` on `H²(S^[2], ℤ)`. -/
def fujikiQuartic {H : Type} [AddCommGroup H] (Λ : K3Degree14Lattice H) (α : H × ℤ) : ℤ :=
  3 * (bbfQuad Λ α) ^ 2

/-- Intersection pairing with the exceptional curve `C_δ` (`l · C_δ = 0`, `δ · C_δ = -1`). -/
def excCurvePairing {H : Type} [AddCommGroup H] (_Λ : K3Degree14Lattice H) (α : H × ℤ) : ℤ :=
  -α.2

theorem main :
    -- Part 1 (Beauville–Donagi incidence geometry in `Λ²(K⁶)` and `Λ²(K⁶)*`):
    -- (a) `pfaffian6 A ^ 2 = det A` for every `6 × 6` skew-symmetric matrix `A`.
    -- (b) For any `9`-dimensional subspace `L ⊂ Skew6 K` (`ℙ(L) ≅ ℙ⁸`) with `finrank L⊥ = 6`
    --     and any two `2`-planes `P₁ = span(u₁, v₁)`, `P₂ = span(u₂, v₂)` with `P₁ ∩ P₂ = 0`
    --     whose Plücker tensors `u₁ ∧ v₁, u₂ ∧ v₂` lie in `L`:
    --     * every `A ∈ L⊥` automatically vanishes on `P₁` and `P₂`;
    --     * the incidence locus `ℓ(P₁, P₂) ⊂ L⊥` has `finrank ≥ 2`;
    --     * every `A ∈ ℓ(P₁, P₂)` vanishes identically on `P₁ ⊕ P₂` and satisfies
    --       `pfaffian6 A = 0` and `det A = 0` (so `ℓ(P₁, P₂) ⊂ X = Δ* ∩ L⊥`).
    (∀ {K : Type} [Field K] [NeZero (2 : K)],
        (∀ A : Skew6 K, pfaffian6 A ^ 2 = Matrix.det A.1) ∧
        (∀ (L : Submodule K (Skew6 K)),
          Module.finrank K (skewPerp L) = 6 →
          ∀ (u₁ v₁ u₂ v₂ : Fin 6 → K),
            LinearIndependent K ![u₁, v₁, u₂, v₂] →
            wedge2 u₁ v₁ ∈ L → wedge2 u₂ v₂ ∈ L →
            2 ≤ Module.finrank K (incidenceLine L u₁ v₁ u₂ v₂) ∧
            (∀ A ∈ skewPerp L, skewEval A u₁ v₁ = 0 ∧ skewEval A u₂ v₂ = 0) ∧
            (∀ A ∈ incidenceLine L u₁ v₁ u₂ v₂,
              (∀ x ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
                ∀ y ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
                  skewEval A.1 x y = 0) ∧
              pfaffian6 A.1 = 0 ∧ Matrix.det A.1.1 = 0))) ∧
    -- Part 2 (BBF cohomology lattice & determination of `g = 2l - 5δ` in `H²(S^[2], ℤ)`):
    -- On any K3 degree-`14` lattice `Λ`:
    -- (a) `g = 2l - 5δ` is primitive (`Nat.gcd 2 5 = 1`), satisfies `q(g) = 6`,
    --     `fujikiQuartic Λ g = 108`, `⟨g, l⟩_q = 28`, `⟨g, δ⟩_q = 10`, and `g · C_δ = 5`.
    -- (b) Uniqueness: any class `a • l - b • δ` with `a = 2` (the `c₁(U₁∨ ⊗ U₂∨)` weight),
    --     `q(a • l - b • δ) = 6` (equivalently `fujiki = 108`), and `b > 0` (`g · C_δ > 0`)
    --     necessarily has `(a, b) = (2, 5)`, i.e. `g = 2l - 5δ`.
    (∀ {H : Type} [AddCommGroup H] (Λ : K3Degree14Lattice H),
        let lClass : H × ℤ := (Λ.l, 0)
        let deltaClass : H × ℤ := (0, 1)
        let gClass : H × ℤ := ((2 : ℤ) • Λ.l, -5)
        Nat.gcd 2 5 = 1 ∧
        bbfQuad Λ gClass = 6 ∧
        fujikiQuartic Λ gClass = 108 ∧
        bbfBilinear Λ gClass lClass = 28 ∧
        bbfBilinear Λ gClass deltaClass = 10 ∧
        excCurvePairing Λ gClass = 5 ∧
        (∀ a b : ℤ, a = 2 → 0 < b → bbfQuad Λ (a • Λ.l, -b) = 6 →
          a = 2 ∧ b = 5 ∧ (a • Λ.l, -b) = gClass)) := by
  sorry

end OMA.S_mo_307481
