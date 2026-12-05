import OMAStatements.S_arxiv_2209_07352
import Mathlib

open scoped ContDiff Topology
open Set Filter MeasureTheory

/-- FTC for a continuous integrand on an order-connected set, derivative taken within the set. -/
theorem OMA.ftc_within {I : Set ℝ} (hI : I.OrdConnected) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    {x₀ z : ℝ} (hx₀ : x₀ ∈ I) (hz : z ∈ I) :
    HasDerivWithinAt (fun u => ∫ t in x₀..u, g t) (g z) I z := by
  have hmeasI : MeasurableSet I := hI.measurableSet
  haveI : I.OrdConnected := hI
  haveI : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
    tendstoIxxClass_of_subset (Ixx' := Icc) fun _ _ => Ioc_subset_Icc_self
  haveI : TendstoIxxClass Ioc (𝓝[I] z) (𝓝[I] z) := inferInstance
  haveI : (𝓝[I] z).IsMeasurablyGenerated := hmeasI.nhdsWithin_isMeasurablyGenerated z
  haveI : intervalIntegral.FTCFilter z (𝓝[I] z) (𝓝[I] z) :=
    { pure_le := pure_le_nhdsWithin hz
      le_nhds := inf_le_left }
  have hint : IntervalIntegrable g volume x₀ z :=
    (hg.mono (hI.uIcc_subset hx₀ hz)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin hmeasI z) (hg z hz)

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI h0 V hV
  have hne : ∀ x ∈ I, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  by_cases hsub : I.Subsingleton
  · refine ⟨fun _ => 0, contDiffOn_const, fun z _ => ?_⟩
    exact HasFDerivWithinAt.of_subsingleton hsub
  -- two distinct points of `I`
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ I, ∃ b ∈ I, a < b := by
    simp only [Set.Subsingleton] at hsub
    push_neg at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  have hint : (interior I).Nonempty := by
    refine ⟨(a + b) / 2, ?_⟩
    have hsubs : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans (hI.out ha hb)
    exact interior_mono hsubs (by rw [interior_Ioo]; constructor <;> linarith)
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_convex hI.convex hint
  set g : ℝ → ℝ := fun t => V t * t ^ B with hgdef
  have hg : ContDiffOn ℝ ∞ g I := hV.mul (contDiff_id.pow B).contDiffOn
  have hgc : ContinuousOn g I := hg.continuousOn
  set F : ℝ → ℝ := fun u => ∫ t in a..u, g t with hFdef
  have hF : ∀ z ∈ I, HasDerivWithinAt F (g z) I z := fun z hz => OMA.ftc_within hI hgc ha hz
  have hFc : ContDiffOn ℝ ∞ F I := by
    rw [contDiffOn_infty_iff_derivWithin hU]
    refine ⟨fun z hz => (hF z hz).differentiableWithinAt, hg.congr ?_⟩
    intro z hz
    exact (hF z hz).derivWithin (hU z hz)
  refine ⟨fun x => F x / x ^ (B + 1), ?_, ?_⟩
  · exact hFc.div (contDiff_id.pow (B + 1)).contDiffOn (fun x hx => pow_ne_zero _ (hne x hx))
  · intro z hz
    refine (hF z hz).congr (fun x hx => ?_) ?_
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (hne x hx))
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (hne z hz))
