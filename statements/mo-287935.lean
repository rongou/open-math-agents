import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Dual space of entire functions of exponential type (Fourier-Borel duality)

Let `Exp(C)` be the space of entire functions `phi : C -> C` of exponential type,
equipped with its standard inductive limit topology `Exp(C) = colim_{R >= 0} Exp_R(C)`
where `‖phi‖_R = sup_z e^{-R |z|} |phi(z)|`.
1. An entire function `phi` has exponential type iff its Taylor coefficients `phi^{(n)}(0)`
   grow at most exponentially (`‖phi^{(n)}(0)‖ <= C * R^n`).
2. The continuous dual space `Exp(C)'` is canonically linearly isomorphic to the space
   `O(C)` of ALL entire functions via the Fourier-Borel transform `Lambda ↦ (w ↦ Lambda(z ↦ e^{w z}))`,
   with explicit inverse pairing `<F, phi> = sum_{n=0}^infty (F^{(n)}(0) / n!) * phi^{(n)}(0)`.
3. The Gaussian functional `phi ↦ int_{-infty}^infty phi(x) e^{-x^2} dx` lies in `Exp(C)'`
   and corresponds under Fourier-Borel duality to `w ↦ sqrt(pi) * exp(w^2 / 4) ∈ O(C) \ Exp(C)`.
-/

namespace OMA.S_mo_287935

/-- The complex vector space `O(C)` of entire functions `C -> C`. -/
def entireSubmodule : Submodule ℂ (ℂ → ℂ) where
  carrier := { F | Differentiable ℂ F }
  add_mem' hF hG := hF.add hG
  zero_mem' := differentiable_const 0
  smul_mem' c _ hF := hF.const_smul c

/-- An entire function `phi : C -> C` has exponential type if `‖phi(z)‖ <= C * exp(R * ‖z‖)`. -/
def IsExpType (φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ φ ∧
    ∃ (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧ ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp (R * ‖z‖)

/-- The complex vector space `Exp(C)` of entire functions of exponential type. -/
def expTypeSubmodule : Submodule ℂ (ℂ → ℂ) where
  carrier := { φ | IsExpType φ }
  add_mem' := by
    rintro φ ψ ⟨hφ, C₁, R₁, hC₁, hR₁, hbd₁⟩ ⟨hψ, C₂, R₂, hC₂, hR₂, hbd₂⟩
    refine ⟨hφ.add hψ, C₁ + C₂, max R₁ R₂, add_nonneg hC₁ hC₂, le_max_of_le_left hR₁, fun z => ?_⟩
    have h1 : Real.exp (R₁ * ‖z‖) ≤ Real.exp (max R₁ R₂ * ‖z‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left R₁ R₂) (norm_nonneg z))
    have h2 : Real.exp (R₂ * ‖z‖) ≤ Real.exp (max R₁ R₂ * ‖z‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right R₁ R₂) (norm_nonneg z))
    calc
      ‖(φ + ψ) z‖ = ‖φ z + ψ z‖ := rfl
      _ ≤ ‖φ z‖ + ‖ψ z‖ := norm_add_le _ _
      _ ≤ C₁ * Real.exp (R₁ * ‖z‖) + C₂ * Real.exp (R₂ * ‖z‖) := add_le_add (hbd₁ z) (hbd₂ z)
      _ ≤ C₁ * Real.exp (max R₁ R₂ * ‖z‖) + C₂ * Real.exp (max R₁ R₂ * ‖z‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
      _ = (C₁ + C₂) * Real.exp (max R₁ R₂ * ‖z‖) := by ring
  zero_mem' := ⟨differentiable_const 0, 0, 0, le_rfl, le_rfl, fun _ => by simp⟩
  smul_mem' := by
    rintro c φ ⟨hφ, C, R, hC, hR, hbd⟩
    refine ⟨hφ.const_smul c, ‖c‖ * C, R, mul_nonneg (norm_nonneg c) hC, hR, fun z => ?_⟩
    calc
      ‖(c • φ) z‖ = ‖c‖ * ‖φ z‖ := norm_smul c (φ z)
      _ ≤ ‖c‖ * (C * Real.exp (R * ‖z‖)) := mul_le_mul_of_nonneg_left (hbd z) (norm_nonneg c)
      _ = (‖c‖ * C) * Real.exp (R * ‖z‖) := by ring

/-- Inductive-limit continuity of a linear functional on `Exp(C) = colim_{R >= 0} Exp_R(C)`:
for every exponential type bound `R >= 0`, `Lambda` is bounded with respect to the
`Exp_R` norm `sup_z e^{-R |z|} |phi(z)|`. -/
def IsExpTypeDual (Λ : expTypeSubmodule →ₗ[ℂ] ℂ) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (φ : expTypeSubmodule) (C : ℝ), 0 ≤ C →
        (∀ z : ℂ, ‖φ.1 z‖ ≤ C * Real.exp (R * ‖z‖)) → ‖Λ φ‖ ≤ M * C

/-- The continuous dual space `Exp(C)'` of entire functions of exponential type. -/
def expTypeDualSubmodule : Submodule ℂ (expTypeSubmodule →ₗ[ℂ] ℂ) where
  carrier := { Λ | IsExpTypeDual Λ }
  add_mem' := by
    intro Λ₁ Λ₂ h₁ h₂ R hR
    rcases h₁ R hR with ⟨M₁, hM₁, hb₁⟩
    rcases h₂ R hR with ⟨M₂, hM₂, hb₂⟩
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun φ C hC hφ => ?_⟩
    calc
      ‖(Λ₁ + Λ₂) φ‖ = ‖Λ₁ φ + Λ₂ φ‖ := rfl
      _ ≤ ‖Λ₁ φ‖ + ‖Λ₂ φ‖ := norm_add_le _ _
      _ ≤ M₁ * C + M₂ * C := add_le_add (hb₁ φ C hC hφ) (hb₂ φ C hC hφ)
      _ = (M₁ + M₂) * C := by ring
  zero_mem' := fun _ _ => ⟨0, le_rfl, fun _ _ _ _ => by simp⟩
  smul_mem' := by
    intro c Λ hΛ R hR
    rcases hΛ R hR with ⟨M, hM, hb⟩
    refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM, fun φ C hC hφ => ?_⟩
    calc
      ‖(c • Λ) φ‖ = ‖c‖ * ‖Λ φ‖ := norm_smul c (Λ φ)
      _ ≤ ‖c‖ * (M * C) := mul_le_mul_of_nonneg_left (hb φ C hC hφ) (norm_nonneg c)
      _ = (‖c‖ * M) * C := by ring

/-- The exponential function `z ↦ exp(w * z)` as an element of `Exp(C)`. -/
noncomputable def expKernel (w : ℂ) : expTypeSubmodule :=
  ⟨fun z => Complex.exp (w * z),
    ⟨(differentiable_id.const_mul w).cexp, 1, ‖w‖, zero_le_one, norm_nonneg w, fun z => by
      rw [one_mul, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        (w * z).re ≤ ‖w * z‖ := Complex.re_le_norm _
        _ = ‖w‖ * ‖z‖ := norm_mul w z⟩⟩

/-- The monomial `z ↦ z^n` as an element of `Exp(C)`. -/
def monomialExp (n : ℕ) : expTypeSubmodule :=
  ⟨fun z => z ^ n,
    ⟨differentiable_id.pow n, (n.factorial : ℝ), 1, Nat.cast_nonneg _, zero_le_one, fun z => by
      rw [one_mul, norm_pow]
      have hterm := Real.pow_div_factorial_le_exp ‖z‖ (norm_nonneg z) n
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc
        ‖z‖ ^ n = (n.factorial : ℝ) * (‖z‖ ^ n / (n.factorial : ℝ)) := by
          field_simp [ne_of_gt hfac]
        _ ≤ (n.factorial : ℝ) * Real.exp ‖z‖ :=
          mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)⟩⟩

/-- Complete characterization of the dual space of entire functions of exponential type:
1. Taylor coefficient characterization: an entire function `phi` has exponential type iff
   `‖iteratedDeriv n phi 0‖ <= C * R^n`.
2. Fourier-Borel duality: `Exp(C)' ≃_C O(C)` via `Lambda ↦ (w ↦ Lambda(z ↦ exp(w * z)))`,
   with Taylor expansion `sum_n (Lambda(z^n) / n!) * w^n` and explicit inverse pairing
   `<F, phi> = sum_n (F^{(n)}(0) / n!) * phi^{(n)}(0)`.
3. The Gaussian functional `phi ↦ int_{-infty}^infty phi(x) e^{-x^2} dx` belongs to `Exp(C)'`,
   has Fourier-Borel transform `w ↦ sqrt(pi) * exp(w^2 / 4)`, and this transform is not of
   exponential type. -/
theorem main :
    (∀ φ : ℂ → ℂ, Differentiable ℂ φ →
      (IsExpType φ ↔ ∃ (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧ ∀ n : ℕ, ‖iteratedDeriv n φ 0‖ ≤ C * R ^ n)) ∧
    (∃ Φ : expTypeDualSubmodule ≃ₗ[ℂ] entireSubmodule,
      (∀ (Λ : expTypeDualSubmodule) (w : ℂ), (Φ Λ).1 w = Λ.1 (expKernel w)) ∧
      (∀ (Λ : expTypeDualSubmodule) (w : ℂ),
        HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)) * w ^ n) ((Φ Λ).1 w)) ∧
      (∀ (F : entireSubmodule) (φ : expTypeSubmodule),
        HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * iteratedDeriv n φ.1 0)
          ((Φ.symm F).1 φ))) ∧
    (∃ Λg : expTypeDualSubmodule,
      (∀ φ : expTypeSubmodule, Λg.1 φ = ∫ x : ℝ, φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) ∧
      (∀ w : ℂ, Λg.1 (expKernel w) = (Real.sqrt Real.pi : ℂ) * Complex.exp (w ^ 2 / 4)) ∧
      ¬ IsExpType (fun w : ℂ => Λg.1 (expKernel w))) := by
  sorry

end OMA.S_mo_287935
