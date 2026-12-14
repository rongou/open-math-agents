import OMAStatements.S_mo_489658
import Mathlib

open OMA.S_mo_489658 Filter MeasureTheory Set
open scoped Topology

namespace OMA_Helpers

private theorem capacity_eq_zero {n : ℕ} (hn : 0 < n) {K : Set (Space n)}
    (hK : (0 : Space n) ∈ K) : capacity K = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Space n) := inferInstance
  rw [capacity]
  suffices he : {r | ∃ φ : Space n → ℝ,
      ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ (∀ x ∈ K, 1 ≤ φ x) ∧
        r = ∫ x, ‖fderiv ℝ φ x‖ ^ 2} = ∅ by
    rw [he, Real.sInf_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro r ⟨φ, hφ, hc, hdom, _⟩
  have hfar : ∀ᶠ x in Bornology.cobounded (Space n), x ∉ tsupport φ :=
    hc.isBounded
  obtain ⟨x, hx⟩ := hfar.exists
  have hz : φ =ᶠ[𝓝 x] (0 : Space n → ℝ) := by
    filter_upwards [(isClosed_tsupport φ).compl_mem_nhds hx] with y hy
    change φ y = 0
    by_contra h
    exact hy (subset_tsupport φ h)
  have ha : AnalyticOnNhd ℝ φ univ := hφ.analyticOnNhd
  have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ x) hz
  have h := hdom 0 hK
  rw [hzero (mem_univ (0 : Space n))] at h
  norm_num at h

private theorem poincare_nonneg {n : ℕ} (Ω K : Set (Space n)) :
    0 ≤ poincareConstant Ω K := by
  unfold poincareConstant
  apply Real.sInf_nonneg
  rintro r ⟨u, g, hu, hg, hw, hzero, hp, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) hp.le

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_489658.main := by
  intro n hn Ω ω _ _ _ _ _ hω _ _ δ hδ
  rw [OMA_Helpers.capacity_eq_zero (by omega) (subset_closure hω)]
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (by simpa using hδ.le : 0 / (volume Ω).toReal - δ ≤ 0).trans
    (div_nonneg (OMA_Helpers.poincare_nonneg _ _) (pow_nonneg hε.le _))
