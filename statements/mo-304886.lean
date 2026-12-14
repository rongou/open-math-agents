import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations

namespace OMA.S_mo_304886

/-!
# Fenchel Conjugate and Primal-Dual Duality on a Hadamard Manifold (`mo-304886`)

On a Hadamard manifold `M`, the exponential map `exp_p : T_p M → M` at any basepoint
`p ∈ M` is a global diffeomorphism with inverse `log_p = exp_p⁻¹ : M → T_p M`. Following
Ferreira-Oliveira and Bergmann-Herzog-Silva Louzeiro-Tenbrinck-Vidal-Núñez, the
Riemannian Fenchel-Young conjugate of `F : M → ℝ` relative to `p` is defined on `T_p M` by
  `F_p*(ξ) := ⨆ y : M, (⟨ξ, log_p y⟩ - F y : EReal)`,
and the biconjugate is
  `F_p**(x) := ⨆ ξ : T_p M, (⟨ξ, log_p x⟩ - F_p*(ξ) : EReal)`.

1. **Riemannian Fenchel-Young Inequality**: `⟨ξ, log_p y⟩ ≤ F y + F_p*(ξ)` for all `y, ξ`.
2. **Exact Subgradient Characterization (Ferreira-Oliveira)**:
   `F_p*(ξ) = (-F p : ℝ) ↔ ∀ y : M, F p + ⟨ξ, log_p y⟩ ≤ F y`.
3. **Order-Reversing & Convexity of `F_p*` on `T_p M`**:
   - `(∀ y, F y ≤ G y) → G_p*(ξ) ≤ F_p*(ξ)`.
   - For `t ∈ [0, 1]` and finite upper bounds `F_p*(ξ₁) ≤ a₁`, `F_p*(ξ₂) ≤ a₂`,
     `F_p*(t • ξ₁ + (1 - t) • ξ₂) ≤ (t * a₁ + (1 - t) * a₂ : ℝ)`.
4. **Biconjugate Inequality & Exactness**: `F_p**(x) ≤ F x` for all `x ∈ M`, and if `F`
   admits a Ferreira-Oliveira subgradient at `p`, then `F_p**(p) = F p`.
5. **Primal-Dual Weak Duality**: For `F, G : M → ℝ`, all `x ∈ M`, and all `ξ ∈ T_p M`,
   `-F_p*(ξ) + (-G_p*(-ξ)) ≤ (F x + G x : ℝ)`.
6. **Non-Euclidean Hadamard Manifold Witness**: On the multiplicative positive real line
   `M = (0, ∞)` with hyperbolic metric `ds = dx / x`, basepoint `p = 1`, `exp_1(v) = exp v`,
   and `log_1(y) = log y`, the squared Riemannian distance `F(y) = (1/2) (log y)²` satisfies
   `F_1*(ξ) = (1/2) ξ²` and `F_1**(x) = F(x)` identically.
-/

/-- A Hadamard manifold `M` localized at a basepoint `p : M` with tangent inner product
space `(V, inner)` and global diffeomorphism `exp : V → M`, `log : M → V` (`log p = 0`). -/
structure HadamardBasepoint (M V : Type) [AddCommGroup V] [Module ℝ V] where
  p : M
  inner : V → V → ℝ
  inner_add_left : ∀ u₁ u₂ v, inner (u₁ + u₂) v = inner u₁ v + inner u₂ v
  inner_smul_left : ∀ (a : ℝ) (u v : V), inner (a • u) v = a * inner u v
  inner_symm : ∀ u v, inner u v = inner v u
  exp : V → M
  log : M → V
  exp_log : ∀ y : M, exp (log y) = y
  log_exp : ∀ v : V, log (exp v) = v
  log_p : log p = 0

/-- Ferreira-Oliveira subgradient of `F : M → ℝ` at the basepoint `H.p`:
`F(y) ≥ F(p) + ⟨ξ, exp_p⁻¹ y⟩` for all `y ∈ M`. -/
def IsSubgradient {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (ξ : V) : Prop :=
  ∀ y : M, F H.p + H.inner ξ (H.log y) ≤ F y

/-- Riemannian Fenchel-Young conjugate `F_p*(ξ) = sup_{y ∈ M} (⟨ξ, log_p y⟩ - F y)` in `EReal`. -/
noncomputable def fenchelConj {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (ξ : V) : EReal :=
  ⨆ y : M, ((H.inner ξ (H.log y) - F y : ℝ) : EReal)

/-- Riemannian Fenchel biconjugate `F_p**(x) = sup_{ξ ∈ T_p M} (⟨ξ, log_p x⟩ - F_p*(ξ))`. -/
noncomputable def fenchelBiconj {M V : Type} [AddCommGroup V] [Module ℝ V]
    (H : HadamardBasepoint M V) (F : M → ℝ) (x : M) : EReal :=
  ⨆ ξ : V, (((H.inner ξ (H.log x) : ℝ) : EReal) - fenchelConj H F ξ)

/-- The Hadamard manifold `M = (0, ∞)` with Riemannian metric `ds = dx / x`, basepoint
`p = 1`, `exp_1(v) = Real.exp v`, and `log_1(y) = Real.log y`. -/
noncomputable def posRealHadamard : HadamardBasepoint {x : ℝ // 0 < x} ℝ where
  p := ⟨1, zero_lt_one⟩
  inner := fun u v => u * v
  inner_add_left := fun u₁ u₂ v => add_mul u₁ u₂ v
  inner_smul_left := fun a u v => mul_assoc a u v
  inner_symm := fun u v => mul_comm u v
  exp := fun v => ⟨Real.exp v, Real.exp_pos v⟩
  log := fun y => Real.log y.1
  exp_log := fun y => Subtype.ext (Real.exp_log y.2)
  log_exp := fun v => Real.log_exp v
  log_p := Real.log_one

/-- Half squared Riemannian distance `F(y) = (1/2) (log y)²` from `p = 1` on `((0, ∞), dx/x)`. -/
noncomputable def halfLogSq (y : {x : ℝ // 0 < x}) : ℝ :=
  (Real.log y.1) ^ 2 / 2

/-- Main theorem for `mo-304886`:
1. Riemannian Fenchel-Young inequality, exact Ferreira-Oliveira subgradient equality
   characterization, monotonicity, convexity on `T_p M`, biconjugate inequality and
   exactness at subdifferentiable points, and primal-dual weak duality on any Hadamard
   manifold basepoint.
2. Explicit non-Euclidean Hadamard witness `posRealHadamard` (`((0, ∞), dx / x)`):
   `fenchelConj posRealHadamard halfLogSq ξ = (ξ² / 2 : ℝ)` and
   `fenchelBiconj posRealHadamard halfLogSq x = (halfLogSq x : ℝ)` for all `ξ, x`. -/
theorem main :
    (∀ {M V : Type} [AddCommGroup V] [Module ℝ V]
      (H : HadamardBasepoint M V) (F G : M → ℝ),
      (∀ (y : M) (ξ : V),
        ((H.inner ξ (H.log y) : ℝ) : EReal) ≤ (F y : EReal) + fenchelConj H F ξ) ∧
      (∀ ξ : V, fenchelConj H F ξ = ((-F H.p : ℝ) : EReal) ↔ IsSubgradient H F ξ) ∧
      ((∀ y : M, F y ≤ G y) → ∀ ξ : V, fenchelConj H G ξ ≤ fenchelConj H F ξ) ∧
      (∀ (ξ₁ ξ₂ : V) (t a₁ a₂ : ℝ), 0 ≤ t → t ≤ 1 →
        fenchelConj H F ξ₁ ≤ (a₁ : EReal) → fenchelConj H F ξ₂ ≤ (a₂ : EReal) →
        fenchelConj H F (t • ξ₁ + (1 - t) • ξ₂) ≤ ((t * a₁ + (1 - t) * a₂ : ℝ) : EReal)) ∧
      (∀ x : M, fenchelBiconj H F x ≤ (F x : EReal)) ∧
      ((∃ ξ : V, IsSubgradient H F ξ) → fenchelBiconj H F H.p = (F H.p : EReal)) ∧
      (∀ (x : M) (ξ : V),
        (-fenchelConj H F ξ) + (-fenchelConj H G (-ξ)) ≤ ((F x + G x : ℝ) : EReal))) ∧
    ((∀ ξ : ℝ, fenchelConj posRealHadamard halfLogSq ξ = ((ξ ^ 2 / 2 : ℝ) : EReal)) ∧
      (∀ x : {x : ℝ // 0 < x},
        fenchelBiconj posRealHadamard halfLogSq x = (halfLogSq x : EReal))) := by
  sorry

end OMA.S_mo_304886
