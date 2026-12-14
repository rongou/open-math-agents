import OMAStatements.S_mo_386737
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_386737.main := by
  intro ν k α p hα h
  set g : ℝ → ℝ := fun v => (v + 1) ^ ν * (2 * v + 1) ^ k * Real.exp (-p * v) with hg
  have gpos : ∀ v, 0 ≤ v → 0 < g v := by
    intro v hv
    simp only [hg]
    have h1 : 0 < v + 1 := by linarith
    have h2 : 0 < 2 * v + 1 := by linarith
    positivity
  have gcont : ContinuousOn g (Icc 0 1) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · apply ContinuousOn.zpow₀ (by fun_prop)
        intro v hv; left; linarith [hv.1]
      · apply ContinuousOn.zpow₀ (by fun_prop)
        intro v hv; left; linarith [hv.1]
    · fun_prop
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) gcont
  set m := g x0
  have hm : 0 < m := gpos x0 hx0.1
  have h' : IntegrableOn (fun v : ℝ => (1 / m) *
      ((v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v))) (Ioo 0 1) :=
    (h.mono_set Ioo_subset_Ioi_self).const_mul _
  have hinv : IntegrableOn (fun v : ℝ => v⁻¹) (Ioo 0 1) := by
    refine Integrable.mono h' measurable_inv.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall (fun v hv => ?_)
    have hv0 : 0 < v := hv.1
    have hgv : m ≤ g v := hmin ⟨hv.1.le, hv.2.le⟩
    have hz : v ^ (-1 : ℤ) ≤ v ^ α := zpow_le_zpow_right_of_le_one₀ hv0 hv.2.le hα
    have hza : 0 < v ^ α := zpow_pos hv0 α
    have e : (1 / m) * ((v + 1) ^ ν * (2 * v + 1) ^ k * v ^ α * Real.exp (-p * v))
        = (g v / m) * v ^ α := by
      simp only [hg]; field_simp
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv0)]
    have hq : 1 ≤ g v / m := by rw [le_div_iff₀ hm]; linarith
    rw [abs_of_pos (by positivity)]
    rw [zpow_neg_one] at hz
    nlinarith
  have := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hinv
  rw [intervalIntegrable_inv_iff] at this
  rcases this with h0 | h0
  · norm_num at h0
  · exact h0 (by simp)
