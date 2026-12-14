import OMAStatements.S_mo_308070
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.S_mo_308070.Pf

theorem open_upward (U : Set FullMeasureSet)
    (hU : @IsOpen FullMeasureSet fullMeasureTopology U) :
    ∀ X Y : FullMeasureSet, X ∈ U → X.1 ⊆ Y.1 → Y ∈ U := by
  induction hU with
  | basic s hs =>
    obtain ⟨r, rfl⟩ := hs
    intro X Y hX hXY
    exact hXY hX
  | univ => intro X Y _ _; trivial
  | inter s t _ _ ihs iht =>
    intro X Y hX hXY
    exact ⟨ihs X Y hX.1 hXY, iht X Y hX.2 hXY⟩
  | sUnion S _ ih =>
    intro X Y hX hXY
    obtain ⟨s, hs, hXs⟩ := hX
    exact ⟨s, hs, ih s hs X Y hXs hXY⟩

theorem t0 : @T0Space FullMeasureSet fullMeasureTopology := by
  letI : TopologicalSpace FullMeasureSet := fullMeasureTopology
  rw [t0Space_iff_exists_isOpen_xor'_mem]
  intro X Y hXY
  have h1 : X.1 ≠ Y.1 := fun h => hXY (Subtype.ext h)
  obtain ⟨r, hr⟩ : ∃ r, ¬ (r ∈ X.1 ↔ r ∈ Y.1) := by
    by_contra hc
    push_neg at hc
    exact h1 (Set.ext hc)
  refine ⟨{Z : FullMeasureSet | r ∈ Z.1}, ?_, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨r, rfl⟩
  · simp only [Set.mem_setOf_eq]
    rw [xor_iff_not_iff]
    exact hr

theorem not_t1 : ¬ @T1Space FullMeasureSet fullMeasureTopology := by
  letI : TopologicalSpace FullMeasureSet := fullMeasureTopology
  intro h
  rw [t1Space_iff_exists_open] at h
  let X : FullMeasureSet := ⟨({0} : Set ℝ)ᶜ, by simp⟩
  let Y : FullMeasureSet := ⟨Set.univ, by simp⟩
  have hne : X ≠ Y := by
    intro hc
    have : (0 : ℝ) ∈ X.1 := by rw [hc]; trivial
    exact this rfl
  obtain ⟨U, hU, hXU, hYU⟩ := h hne
  exact hYU (open_upward U hU X Y hXU (Set.subset_univ _))

end OMA.S_mo_308070.Pf

theorem OMA.solution : type_of% @OMA.S_mo_308070.main :=
  ⟨OMA.S_mo_308070.Pf.t0, OMA.S_mo_308070.Pf.not_t1⟩
