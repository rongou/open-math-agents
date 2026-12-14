import OMAStatements.S_mo_344821
open Finset
open OMA.S_mo_344821
theorem OMA.solution : type_of% @OMA.S_mo_344821.main := by
  intro N a b c ha hab hbc hc S T E
  have hsub : S ⊆ T := by
    intro d hd
    change d ∈ pieri N a (b-1) (c+1) at hd
    change d ∈ pieri N a b c
    simp only [pieri, mem_filter, mem_univ, true_and] at hd ⊢
    obtain ⟨hx, hy, hz, hw, hs⟩ := hd
    have : b ≤ d.1.val := by omega
    exact ⟨this, by omega, hz, hw, by omega⟩
  have hdif : T \ S = E := by
    ext d
    change d ∈ (pieri N a b c) \ (pieri N a (b-1) (c+1)) ↔ d ∈ (pieri N a b c).filter _
    simp only [mem_sdiff, mem_filter, pieri, mem_univ, true_and]
    omega
  refine ⟨hsub, hdif, ?_⟩
  have hsum := sum_sdiff_eq_sub hsub (f := fun d => ((tableaux d).card : ℤ))
  rw [hdif] at hsum
  linarith
