import OMAStatements.S_mo_385922
import Mathlib
open OMA.S_mo_385922
theorem OMA.solution : type_of% @OMA.S_mo_385922.main := by
  let d : Set Bool → Set Bool := fun A => A ∪ Bool.not ⁻¹' A
  refine ⟨⟨id, d, ⟨fun _ => subset_rfl, monotone_id, fun _ => rfl⟩, ⟨fun _ => Set.subset_union_left, fun A B h => Set.union_subset_union h (Set.preimage_mono h), fun A => by ext x; simp [d]; tauto⟩,
    fun h => by have := congrFun h {true}; simp [d, Set.ext_iff] at this, fun _ => rfl, fun _ => rfl, fun A h => by simp [d, h]⟩, fun C hc hn => ?_⟩
  by_cases hu : () ∈ C Unit ∅
  · exact .inr fun α A => Set.eq_univ_of_forall fun x => by simpa [hn] using (hc Unit).2.1 (Set.empty_subset ((fun _ => x) ⁻¹' A)) hu
  · refine .inl fun α A => Set.Subset.antisymm (fun x hx => by_contra fun ha => hu ?_) ((hc α).1 A)
    have h := hn Unit α (fun _ => x) A
    rw [show (fun _ : Unit => x) ⁻¹' A = ∅ by ext; simp [ha]] at h
    simpa [h]
