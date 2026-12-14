import OMAStatements.S_arxiv_1912_08983
import Mathlib

-- The Example of Section 4 of arXiv:1912.08983. v' = r^(-α), and since (q - 1) α = d - 1 the
-- weighted flux |v'|^(q-2) v' r^(d-1) is identically 1 on (0, R); the integral is then
-- κ (φ R - φ 0) = 0 by the fundamental theorem of calculus.

namespace OMA.Proof_arxiv_1912_08983

theorem main_proof : ∀ p q N α κ d : ℝ, 1 < q → 1 < N → N < p →
    α = (N - 1) / (p - 1) → κ = (p - 1) / (q - 1) → d = (N - 1) * (q - 1) / (p - 1) + 1 →
    (∀ r : ℝ, 0 < r →
        HasDerivAt (fun s : ℝ => s ^ (1 - α) / (1 - α)) (r ^ (-α)) r) ∧
      -α * q + d - 1 > -1 ∧
      ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 → φ R = 0 →
        ∫ r in (0 : ℝ)..R,
          κ * |deriv (fun s : ℝ => s ^ (1 - α) / (1 - α)) r| ^ (q - 2) *
            deriv (fun s : ℝ => s ^ (1 - α) / (1 - α)) r * deriv φ r * r ^ (d - 1) = 0 := by
  intro p q N α κ d hq hN hNp hα hκ hd
  have hp1 : 0 < p - 1 := by linarith
  have hα1 : α < 1 := by
    rw [hα, div_lt_one hp1]; linarith
  have h1α : (1 - α) ≠ 0 := by linarith
  have hd' : d = α * q - α + 1 := by
    rw [hd, hα]; field_simp
  have hderiv : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s : ℝ => s ^ (1 - α) / (1 - α)) (r ^ (-α)) r := by
    intro r hr
    have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hr.ne')).div_const (1 - α)
    refine h.congr_deriv ?_
    rw [show 1 - α - 1 = -α by ring]
    field_simp
  refine ⟨hderiv, ?_, ?_⟩
  · rw [hd']; linarith
  · intro R hR φ hφ h0 hR0
    have hcongr : ∀ r ∈ Set.uIoc (0 : ℝ) R,
        κ * |deriv (fun s : ℝ => s ^ (1 - α) / (1 - α)) r| ^ (q - 2) *
            deriv (fun s : ℝ => s ^ (1 - α) / (1 - α)) r * deriv φ r * r ^ (d - 1) =
          κ * deriv φ r := by
      intro r hr
      rw [Set.uIoc_of_le hR.le] at hr
      have hr0 : 0 < r := hr.1
      rw [(hderiv r hr0).deriv]
      have hpos : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr0 _
      rw [abs_of_pos hpos, ← Real.rpow_mul hr0.le]
      have key : r ^ (-α * (q - 2)) * r ^ (-α) * r ^ (d - 1) = 1 := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
        rw [show -α * (q - 2) + -α + (d - 1) = 0 by rw [hd']; ring, Real.rpow_zero]
      calc κ * r ^ (-α * (q - 2)) * r ^ (-α) * deriv φ r * r ^ (d - 1)
          = κ * deriv φ r * (r ^ (-α * (q - 2)) * r ^ (-α) * r ^ (d - 1)) := by ring
        _ = κ * deriv φ r := by rw [key, mul_one]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr)]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (hφ.differentiable one_ne_zero) x)
      ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)]
    rw [h0, hR0]; ring

end OMA.Proof_arxiv_1912_08983

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08983.main := OMA.Proof_arxiv_1912_08983.main_proof
