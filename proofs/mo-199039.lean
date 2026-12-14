import OMAStatements.S_mo_199039
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators
open OMA.S_mo_199039

namespace OMA.P_mo_199039

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma integrable_exp_eval {E : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace (E →ₗ[ℝ] ℝ)] (P : Measure (E →ₗ[ℝ] ℝ)) [IsProbabilityMeasure P]
    (hmeas : ∀ f : E, AEStronglyMeasurable (fun u : E →ₗ[ℝ] ℝ => u f) P) (f : E) :
    Integrable (fun u : E →ₗ[ℝ] ℝ => Complex.exp (Complex.I * (u f : ℂ))) P := by
  have hsm : AEStronglyMeasurable
      (fun u : E →ₗ[ℝ] ℝ => Complex.exp (Complex.I * (u f : ℂ))) P := by
    have hc : Continuous (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hc.comp_aestronglyMeasurable (hmeas f)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hsm ?_
  filter_upwards with u
  rw [norm_exp_I_ofReal]

private lemma star_exp_I_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (Complex.I * ((-r : ℝ) : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal]

end OMA.P_mo_199039

theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  intro E _ _ _ P _ hmeas
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold charFunc
    simp [Measure.real]
  · intro f
    unfold charFunc
    calc
      ‖∫ u, Complex.exp (Complex.I * (u f : ℂ)) ∂P‖
          ≤ ∫ u, ‖Complex.exp (Complex.I * (u f : ℂ))‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ _u, (1 : ℝ) ∂P := by simp_rw [OMA.P_mo_199039.norm_exp_I_ofReal]
      _ = 1 := by simp [Measure.real]
  · intro f
    unfold charFunc
    change _ = starRingEnd ℂ _
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [map_neg]
    exact (OMA.P_mo_199039.star_exp_I_ofReal (u f)).symm
  · intro n c f
    have hint : ∀ j k : Fin n,
        Integrable (fun u : E →ₗ[ℝ] ℝ =>
          c j * star (c k) * Complex.exp (Complex.I * (u (f j - f k) : ℂ))) P :=
      fun j k => (OMA.P_mo_199039.integrable_exp_eval P hmeas (f j - f k)).const_mul _
    have hsum :
        ∑ j : Fin n, ∑ k : Fin n, c j * star (c k) * charFunc P (f j - f k) =
          ∫ u : E →ₗ[ℝ] ℝ,
            (∑ j : Fin n, ∑ k : Fin n,
              c j * star (c k) * Complex.exp (Complex.I * (u (f j - f k) : ℂ))) ∂P := by
      unfold charFunc
      simp_rw [← integral_const_mul]
      symm
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hint j k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun k _ => hint j k)]
    rw [hsum]
    have hpt : ∀ u : E →ₗ[ℝ] ℝ,
        ∑ j : Fin n, ∑ k : Fin n,
          c j * star (c k) * Complex.exp (Complex.I * (u (f j - f k) : ℂ)) =
        (∑ j : Fin n, c j * Complex.exp (Complex.I * (u (f j) : ℂ))) *
          star (∑ k : Fin n, c k * Complex.exp (Complex.I * (u (f k) : ℂ))) := by
      intro u
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul', OMA.P_mo_199039.star_exp_I_ofReal, map_sub]
      have hexp :
          Complex.exp (Complex.I * ((u (f j) - u (f k) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (u (f j) : ℂ)) *
              Complex.exp (Complex.I * ((-u (f k) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    have hint_tot :
        Integrable (fun u : E →ₗ[ℝ] ℝ =>
          ∑ j : Fin n, ∑ k : Fin n,
            c j * star (c k) * Complex.exp (Complex.I * (u (f j - f k) : ℂ))) P :=
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
    have hre :
        (∫ u : E →ₗ[ℝ] ℝ,
          (∑ j : Fin n, ∑ k : Fin n,
            c j * star (c k) * Complex.exp (Complex.I * (u (f j - f k) : ℂ))) ∂P).re =
        ∫ u : E →ₗ[ℝ] ℝ,
          (∑ j : Fin n, ∑ k : Fin n,
            c j * star (c k) * Complex.exp (Complex.I * (u (f j - f k) : ℂ))).re ∂P := by
      simpa using (Complex.reCLM.integral_comp_comm hint_tot).symm
    rw [hre]
    refine integral_nonneg fun u => ?_
    rw [hpt u]
    set z := ∑ j : Fin n, c j * Complex.exp (Complex.I * (u (f j) : ℂ))
    change 0 ≤ (z * starRingEnd ℂ z).re
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
