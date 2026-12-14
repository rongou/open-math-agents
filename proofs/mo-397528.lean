import OMAStatements.S_mo_397528
import Mathlib
open Finset

namespace OMA.P397528

theorem gap_lt (g : ℕ) (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).encard = g) (x : ℕ)
    (hx : x ∉ S) : x < 2 * g := by
  classical
  have hfin : ((S : Set ℕ)ᶜ).Finite := Set.finite_of_encard_eq_coe hS
  have hcard : hfin.toFinset.card = g := by
    have h := Set.encard_coe_eq_coe_finsetCard hfin.toFinset
    rw [Set.Finite.coe_toFinset, hS] at h
    exact_mod_cast h.symm
  have memG : ∀ y, y ∈ hfin.toFinset ↔ y ∉ S := fun y => by
    rw [Set.Finite.mem_toFinset, Set.mem_compl_iff, SetLike.mem_coe]
  have hA : ((range (x + 1)).filter (fun i => i ∈ hfin.toFinset)).card ≤ g :=
    hcard ▸ card_le_card (fun i hi => (mem_filter.1 hi).2)
  have hB : ((range (x + 1)).filter (fun i => x - i ∈ hfin.toFinset)).card ≤ g := by
    rw [← hcard]
    apply card_le_card_of_injOn (fun i => x - i)
    · intro i hi
      exact (mem_filter.1 hi).2
    · intro i hi j hj hij
      have hi' := mem_range.1 (mem_filter.1 hi).1
      have hj' := mem_range.1 (mem_filter.1 hj).1
      simp only at hij
      omega
  have hsub : range (x + 1) ⊆
      (range (x + 1)).filter (fun i => i ∈ hfin.toFinset) ∪
        (range (x + 1)).filter (fun i => x - i ∈ hfin.toFinset) := by
    intro i hi
    have hi' := mem_range.1 hi
    rcases Classical.em (i ∈ S) with h1 | h1
    · rcases Classical.em (x - i ∈ S) with h2 | h2
      · exfalso
        apply hx
        have h3 := S.add_mem h1 h2
        rwa [Nat.add_sub_cancel' (by omega)] at h3
      · exact mem_union_right _ (mem_filter.2 ⟨hi, (memG _).2 h2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hi, (memG _).2 h1⟩)
  have h4 := card_le_card hsub
  have h5 := card_union_le ((range (x + 1)).filter (fun i => i ∈ hfin.toFinset))
    ((range (x + 1)).filter (fun i => x - i ∈ hfin.toFinset))
  rw [card_range] at h4
  omega

end OMA.P397528

open OMA.P397528 in
theorem OMA.solution : type_of% @OMA.S_mo_397528.main := by
  intro g
  classical
  let f : AddSubmonoid ℕ → Finset ℕ := fun S => (range (2 * g)).filter (fun i => i ∈ S)
  apply Set.Finite.of_finite_image (f := f)
  · apply (range (2 * g)).powerset.finite_toSet.subset
    rintro _ ⟨S, _, rfl⟩
    exact mem_coe.2 (mem_powerset.2 (filter_subset _ _))
  · intro S hS T hT hST
    ext y
    by_cases hy : y < 2 * g
    · have h := Finset.ext_iff.1 hST y
      simp only [f, mem_filter, mem_range, hy, true_and] at h
      exact h
    · have h1 : y ∈ S := by
        by_contra h
        exact hy (gap_lt g S hS y h)
      have h2 : y ∈ T := by
        by_contra h
        exact hy (gap_lt g T hT y h)
      exact iff_of_true h1 h2
