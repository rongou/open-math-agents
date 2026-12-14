import OMAStatements.S_mo_277650
import Mathlib

namespace OMA.P277650

lemma beta_eq (x y : ℂ) (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y) =
      ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((1 / 2 : ℂ) - (t : ℂ)) ^ (x - 1) * ((1 / 2 : ℂ) + (t : ℂ)) ^ (y - 1) := by
  rw [Complex.Gamma_mul_Gamma_eq_betaIntegral hx hy, mul_div_cancel_left₀ _
    (Complex.Gamma_ne_zero_of_re_pos (by simpa using add_pos hx hy))]
  have h2 := intervalIntegral.integral_comp_add_right
    (fun s : ℝ => ((1 : ℂ) - (s : ℂ)) ^ (x - 1) * (s : ℂ) ^ (y - 1)) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (1 / 2 : ℝ)
  have e : (∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ((1 / 2 : ℂ) - (t : ℂ)) ^ (x - 1) * ((1 / 2 : ℂ) + (t : ℂ)) ^ (y - 1)) =
      ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((1 : ℂ) - ((t + 1 / 2 : ℝ) : ℂ)) ^ (x - 1) * ((t + 1 / 2 : ℝ) : ℂ) ^ (y - 1) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    push_cast
    ring_nf
  rw [e, h2, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ← Complex.betaIntegral_symm x y]
  unfold Complex.betaIntegral
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  show _ = _
  ring

end OMA.P277650

open OMA.S_mo_277650

theorem OMA.solution : type_of% @OMA.S_mo_277650.main := by
  refine ⟨OMA.P277650.beta_eq, ?_⟩
  intro x y z hx hy hz
  have hxy : 0 < (x + y).re := by simpa using add_pos hx hy
  rw [← OMA.P277650.beta_eq x y hx hy, ← OMA.P277650.beta_eq (x + y) z hxy hz]
  have g1 : Complex.Gamma (x + y) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hxy
  field_simp
