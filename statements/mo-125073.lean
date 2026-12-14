import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace OMA.S_mo_125073

/-- Matrix Lie bracket `[X, Y] = X * Y - Y * X` on `n × n` complex matrices. -/
noncomputable def matBr (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X :=
    { toFun := fun Y => X * Y - Y * X
      map_add' := fun Y Z => by
        rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
      map_smul' := fun c Y => by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  map_add' X₁ X₂ := by
    ext Y i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_apply, Matrix.add_apply, LinearMap.add_apply]
    exact add_sub_add_comm _ _ _ _
  map_smul' c X := by
    ext Y i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]
    exact (mul_sub c _ _).symm

/-- Center of a Lie algebra `(L, br)` over `K`. -/
def lieCenter (K L : Type) [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) : Submodule K L where
  carrier := {z : L | ∀ x : L, br z x = 0}
  add_mem' ha hb x := by rw [map_add, LinearMap.add_apply, ha x, hb x, add_zero]
  zero_mem' x := by rw [map_zero, LinearMap.zero_apply]
  smul_mem' c a ha x := by rw [map_smul, LinearMap.smul_apply, ha x, smul_zero]

/-- Derived ideal `[L, L]` of a Lie algebra `(L, br)` over `K`. -/
def derivedIdeal (K L : Type) [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) : Submodule K L :=
  Submodule.span K {z : L | ∃ u v : L, z = br u v}

/-- A Lie algebra is reductive if it splits as `[L, L] ⊕ Z(L)`. -/
def isReductiveLieAlg (K L : Type) [CommRing K] [AddCommGroup L] [Module K L]
    (br : L →ₗ[K] L →ₗ[K] L) : Prop :=
  derivedIdeal K L br ⊔ lieCenter K L br = ⊤ ∧
  derivedIdeal K L br ⊓ lieCenter K L br = ⊥

/-- Skew-Hermitian condition `A.conjTranspose = -A` defining the compact Lie algebra `u(n)`. -/
def isSkewHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.conjTranspose = -A

/-- Unitary condition `A.conjTranspose * A = 1` defining the compact Lie group `U(n)`. -/
def isUnitary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.conjTranspose * A = 1

/-- Additive group `G_a ≅ (ℂ, +)` embedded as `2 × 2` unipotent upper-triangular matrices. -/
def unipMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, z; 0, 1]

/-- Lie algebra `g_a` of `G_a` embedded in `gl_2(ℂ)`. -/
def unipLie (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, z; 0, 0]

/-- Concrete block-matrix model of a split central unipotent extension `(ℂ^k, +) × GL_m(ℂ)`
    inside `M_{k + 1 + m}(ℂ)`, where the upper-left `(k+1)×(k+1)` block is unipotent
    `[[I_k, v], [0, 1]]` and the lower-right `m×m` block is `A`. -/
def blockExt (k m : ℕ) (v : Fin k → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin k ⊕ Unit ⊕ Fin m) (Fin k ⊕ Unit ⊕ Fin m) ℂ :=
  fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inl i, Sum.inr (Sum.inl _) => v i
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl _), Sum.inl _ => 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => A i j

/-- Reductive Lie groups vs. complexifications of compact Lie groups (MO 125073):
    1. Compact real form `u(n)` complexifies to `gl_n(ℂ)`, and `gl_n(ℂ)` is reductive for `n ≥ 1`.
    2. Counterexample (`G_a ≅ (ℂ, +)`): `{unipMat z | z ∈ ℂ}` has abelian (hence reductive)
       Lie algebra `unipLie`, yet contains no nontrivial unitary or finite-order element, and
       any group homomorphism `(ℂˣ, *) → (ℂ, +)` vanishes on all roots of unity.
    3. Non-algebraic torus `ℂ / ℤ[i]` has no nontrivial homomorphism to `ℂ` on `ℚ[i]`.
    4. Exact structure of linear algebraic groups with reductive Lie algebra: in the concrete
       model `blockExt k m v A` of `(ℂ^k, +) × GL_m(ℂ)`, the unipotent kernel `U = {blockExt k m v 1}`
       is central, unipotent (`(u - 1)^2 = 0`), and fits in a split short exact sequence
       `1 → U → G → GL_m(ℂ) → 1` whose quotient `GL_m(ℂ)` has compact real form `U(m)`. -/
theorem main :
    -- 1. Compact real form u(n) complexifies to gl_n(ℂ), and gl_n(ℂ) is reductive for n ≥ 1
    (∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
      ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
        isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
      isSkewHermitian A → isSkewHermitian B →
      ((A + Complex.I • B).trace = 0 ↔ A.trace = 0 ∧ B.trace = 0)) ∧
    (∀ n : ℕ, 1 ≤ n → isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)) ∧
    -- 2. G_a ≅ (ℂ, +) has reductive Lie algebra, no unitary/torsion ≠ 1, and no map from roots of 1
    ((∀ z₁ z₂ : ℂ, unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) ∧
        matBr 2 (unipLie z₁) (unipLie z₂) = 0) ∧
     (∀ z : ℂ, (isUnitary (unipMat z) ∨ ∃ m : ℕ, 0 < m ∧ unipMat z ^ m = 1) → z = 0) ∧
     (∀ (φ : ℂ → ℂ), (∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → φ (w₁ * w₂) = φ w₁ + φ w₂) →
        ∀ (w : ℂ) (m : ℕ), 0 < m → w ^ m = 1 → φ w = 0)) ∧
    -- 3. Non-algebraic torus ℂ / ℤ[i] has no nontrivial homomorphism to ℂ on ℚ[i]
    (∀ (ψ : ℂ → ℂ), (∀ z₁ z₂ : ℂ, ψ (z₁ + z₂) = ψ z₁ + ψ z₂) →
      ψ 1 = 0 → ψ Complex.I = 0 →
      ∀ (a b : ℚ), ψ ((a : ℂ) + (b : ℂ) * Complex.I) = 0) ∧
    -- 4. Central unipotent extension 1 → U → G → GL_m(ℂ) → 1
    (∀ (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ),
      blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) ∧
      blockExt k m 0 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 ∧
      blockExt k m v₁ 1 * blockExt k m v₂ A₂ = blockExt k m v₂ A₂ * blockExt k m v₁ 1 ∧
      (blockExt k m v₁ 1 - 1) ^ 2 = 0 ∧
      (blockExt k m v₁ A₁ = blockExt k m v₂ A₂ ↔ v₁ = v₂ ∧ A₁ = A₂)) := by
  sorry

end OMA.S_mo_125073
