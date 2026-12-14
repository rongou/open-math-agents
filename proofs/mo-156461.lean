import OMAStatements.S_mo_156461
import Mathlib
open MeasureTheory Set Real
theorem OMA.solution : type_of% @OMA.S_mo_156461.main := by
  intro X Y _ _ μ ν _ s hs L _ g Z he hZ p
  have hpi : IntegrableOn (fun x => exp (g x) / Z) s μ := he.div_const Z
  have hp : Integrable p μ := hpi.integrable_indicator hs
  have hn : (∫ x, p x ∂μ) = 1 := by
    rw [integral_indicator hs, integral_div]
    exact div_self hZ.ne'
  have hout (x) (hx : x ∉ s) : p x = 0 := indicator_of_notMem hx _
  have hnon (x) : 0 ≤ p x := by
    by_cases hx : x ∈ s
    · simpa only [p, indicator_of_mem hx] using (div_nonneg (exp_pos _).le hZ.le)
    · rw [hout x hx]
  have hlog (x) (hx : x ∈ s) : log (p x) = g x - log Z := by
    simp only [p, indicator_of_mem hx, log_div (exp_pos _).ne' hZ.ne', log_exp]
  have heq : (fun x => p x * (g x - log (p x))) = fun x => p x * log Z := by
    ext x
    by_cases hx : x ∈ s
    · rw [hlog x hx]
      ring
    · simp [hout x hx]
  have hval : (∫ x, p x * (g x - log (p x)) ∂μ) = log Z := by
    rw [heq, integral_mul_const, hn, one_mul]
  have hobjp : Integrable (fun x => p x * (g x - log (p x))) μ := heq ▸ hp.mul_const _
  refine ⟨hnon, hout, hp, hn, hobjp, hval, ?_⟩
  intro q hq hqo hqi hqn hobj
  rw [hval]
  have hb (x) : q x * (g x - log (q x)) ≤ p x - q x + q x * log Z := by
    by_cases hx : x ∈ s
    · rcases (hq x).eq_or_lt with hz | hpos
      · simp [← hz, hnon x]
      · have hp' : 0 < p x := by
          simpa only [p, indicator_of_mem hx] using div_pos (exp_pos _) hZ
        have hh := log_le_sub_one_of_pos (div_pos hp' hpos)
        rw [log_div hp'.ne' hpos.ne', hlog x hx] at hh
        have hh' := mul_le_mul_of_nonneg_left hh hpos.le
        simp only [mul_sub, mul_one] at hh'
        rw [mul_div_cancel₀ _ hpos.ne'] at hh'
        nlinarith
    · simp [hout x hx, hqo x hx]
  calc
    _ ≤ ∫ x, (p x - q x + q x * log Z) ∂μ :=
      integral_mono hobj ((hp.sub hqi).add (hqi.mul_const _)) hb
    _ = _ := by
      rw [integral_add (f := fun x => p x - q x) (g := fun x => q x * log Z) (hp.sub hqi) (hqi.mul_const _), integral_sub hp hqi, integral_mul_const, hn, hqn]
      ring

