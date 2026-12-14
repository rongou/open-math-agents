import OMAStatements.S_arxiv_2505_16529
import Mathlib

open OMA.S_arxiv_2505_16529 in
def OMA.SS : Finset Mat :=
  {!![1,0;0,1], !![2,0;0,2], !![4,0;0,4], !![3,0;0,3],
   !![0,1;2,0], !![0,2;4,0], !![0,4;3,0], !![0,3;1,0],
   !![4,0;0,1], !![3,0;0,2], !![1,0;0,4], !![2,0;0,3],
   !![0,1;3,0], !![0,2;1,0], !![0,4;2,0], !![0,3;4,0]}

theorem OMA.SS_mul : ∀ x ∈ OMA.SS, ∀ y ∈ OMA.SS, x * y ∈ OMA.SS := by
  decide +kernel

open OMA.S_arxiv_2505_16529 in
theorem OMA.SS_words : ∀ x ∈ OMA.SS, ∃ i ∈ Finset.range 8, ∃ j ∈ Finset.range 2, a ^ i * b ^ j = x := by
  decide +kernel

theorem OMA.SS_count : 4 * (OMA.SS.filter (fun m => Matrix.trace m = 0)).card = 3 * OMA.SS.card := by
  decide +kernel

theorem OMA.SS_one : (1 : OMA.S_arxiv_2505_16529.Mat) ∈ OMA.SS := by
  decide +kernel

theorem OMA.SS_ab : OMA.S_arxiv_2505_16529.a ∈ OMA.SS ∧ OMA.S_arxiv_2505_16529.b ∈ OMA.SS := by
  decide +kernel

open OMA.S_arxiv_2505_16529 in
theorem OMA.G_eq : (G : Set Mat) = ↑OMA.SS := by
  apply Set.Subset.antisymm
  · let T : Submonoid Mat :=
      { carrier := ↑OMA.SS
        mul_mem' := fun hx hy => OMA.SS_mul _ hx _ hy
        one_mem' := OMA.SS_one }
    have h : G ≤ T := by
      unfold G
      rw [Submonoid.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact OMA.SS_ab.1
      · exact OMA.SS_ab.2
    exact h
  · intro x hx
    obtain ⟨i, -, j, -, rfl⟩ := OMA.SS_words x hx
    exact G.mul_mem (G.pow_mem (Submonoid.subset_closure (by simp)) i)
      (G.pow_mem (Submonoid.subset_closure (by simp)) j)

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16529.main := by
  rw [OMA.G_eq]
  have e : {m ∈ (↑OMA.SS : Set OMA.S_arxiv_2505_16529.Mat) | Matrix.trace m = 0}
      = ↑(OMA.SS.filter (fun m => Matrix.trace m = 0)) := by
    ext m
    simp
  rw [e, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact OMA.SS_count
