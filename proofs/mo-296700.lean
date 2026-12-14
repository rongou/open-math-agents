import OMAStatements.S_mo_296700
import Mathlib


namespace OMA.Helpers.Mo296700
open OMA.S_mo_296700

theorem part1 (A : Type) [TopologicalSpace A] (h : FixedPointProperty A) : ConnectedSpace A := by
  classical
  obtain ⟨x0, -⟩ := h id continuous_id
  have : Nonempty A := ⟨x0⟩
  have hpre : PreconnectedSpace A := by
    rw [preconnectedSpace_iff_clopen]
    intro U hU
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne.1
    obtain ⟨b, hb⟩ : ∃ b, b ∉ U := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hne.2 (Set.eq_univ_of_forall hall)
    have hc : Continuous (U.piecewise (fun _ => b) (fun _ => a)) := by
      apply Continuous.piecewise _ continuous_const continuous_const
      intro x hx
      rw [hU.frontier_eq] at hx
      exact hx.elim
    obtain ⟨x, hx⟩ := h _ hc
    by_cases hxU : x ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hxU] at hx
      exact hb (hx ▸ hxU)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hxU] at hx
      exact hxU (hx ▸ ha)
  exact { toPreconnectedSpace := hpre, toNonempty := inferInstance }

theorem part2 (A : Type) [TopologicalSpace A]
    (h : ∀ C : Set A, IsClosed C → C.Nonempty → FixedPointProperty C)
    (C D : Set A) (hC : IsClosed C) (hD : IsClosed D) (hCn : C.Nonempty) (hDn : D.Nonempty) :
    (C ∩ D).Nonempty := by
  by_contra hdis
  rw [Set.not_nonempty_iff_eq_empty] at hdis
  have hU : IsClosed (C ∪ D) := hC.union hD
  have := part1 _ (h (C ∪ D) hU (hCn.mono Set.subset_union_left))
  let V : Set ↥(C ∪ D) := Subtype.val ⁻¹' C
  have hVc : IsClosed V := hC.preimage continuous_subtype_val
  have hVcompl : Vᶜ = Subtype.val ⁻¹' D := by
    ext ⟨x, hx⟩
    simp only [V, Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · intro hxC
      rcases hx with h1 | h1
      · exact absurd h1 hxC
      · exact h1
    · intro hxD hxC
      have : x ∈ C ∩ D := ⟨hxC, hxD⟩
      rw [hdis] at this
      exact this
  have hVo : IsOpen V := by
    rw [← isClosed_compl_iff, hVcompl]
    exact hD.preimage continuous_subtype_val
  rcases isClopen_iff.mp ⟨hVc, hVo⟩ with h0 | h0
  · obtain ⟨c, hc⟩ := hCn
    have : (⟨c, Or.inl hc⟩ : ↥(C ∪ D)) ∈ V := hc
    rw [h0] at this
    exact this
  · obtain ⟨d, hd⟩ := hDn
    have : (⟨d, Or.inr hd⟩ : ↥(C ∪ D)) ∈ Vᶜ := by rw [hVcompl]; exact hd
    rw [h0] at this
    exact this (Set.mem_univ _)

end OMA.Helpers.Mo296700

open OMA.Helpers.Mo296700 in
theorem OMA.solution : type_of% @OMA.S_mo_296700.main := by
  refine ⟨fun A _ h => part1 A h, fun A _ h => part2 A h, ?_⟩
  intro A _ _ _ h
  have : Nonempty {C : Set A // IsClosed C ∧ C.Nonempty} :=
    ⟨⟨Set.univ, isClosed_univ, Set.univ_nonempty⟩⟩
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
  · intro i j
    refine ⟨⟨(i : Set A) ∩ j, i.2.1.inter j.2.1, part2 A h _ _ i.2.1 j.2.1 i.2.2 j.2.2⟩, ?_, ?_⟩
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right
  · exact fun i => i.2.2
  · exact fun i => i.2.1.isCompact
  · exact fun i => i.2.1
