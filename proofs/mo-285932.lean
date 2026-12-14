import OMAStatements.S_mo_285932
import Mathlib

-- Credit: @Genbox (statement); adapted from the accepted upstream proof,
-- blob 0c64e2feac811b27f22bca6af9584eb6210b77ae.
-- Remove the unused boundedness lemma and evaluate the inner expectation
-- directly, without a separate sum congruence proof.
open MeasureTheory ProbabilityTheory Finset in
theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk hkn X Y hXm hYm hX01 hY01 hXp hYp hind
  have hexp (Z : Ω → ℝ) (hZm : Measurable Z) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
      (hZp : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / k)) : ∫ ω, Z ω ∂P = 1 / k := by
    have hZeq : Z = (Z ⁻¹' {1}).indicator 1 := by
      funext ω
      rcases hZ01 ω with h | h <;> simp [Set.indicator, h]
    rw [hZeq, integral_indicator_one (hZm (measurableSet_singleton 1)), measureReal_def, hZp,
      ENNReal.toReal_ofReal (by positivity)]
  have hprod (i l : ZMod n) : ∫ ω, X i ω * Y l ω ∂P = 1 / k * (1 / k) := by
    have hi := hind.indepFun (i := Sum.inl i) (j := Sum.inr l) (by simp)
    simp only [Sum.elim_inl, Sum.elim_inr] at hi
    rw [hi.integral_fun_mul_eq_mul_integral (hXm i).aestronglyMeasurable
      (hYm l).aestronglyMeasurable, hexp _ (hXm i) (hX01 i) (hXp i),
      hexp _ (hYm l) (hY01 l) (hYp l)]
  have hint (i l : ZMod n) : Integrable (fun ω => X i ω * Y l ω) P := by
    refine Integrable.of_mem_Icc 0 1 ((hXm i).mul (hYm l)).aemeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rcases hX01 i ω with h | h <;> rcases hY01 l ω with h' | h' <;> simp [h, h']
  have inner (i : ZMod n) : (∫ ω, ∑ j ∈ range k, X i ω * Y (i + (j : ZMod n)) ω ∂P)
      = k * (1 / k * (1 / k)) := by
    rw [integral_finsetSum _ (fun j _ => hint i _)]
    simp [hprod]
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i _))]
  simp only [inner, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp
