import OMAStatements.S_mo_96057
import Mathlib

open OMA.S_mo_96057

theorem OMA.solution : type_of% @OMA.S_mo_96057.main := by
  classical
  intro m n D _ _ _
  let choices := (Finset.univ : Finset ((Fin m → ZMod 2) × (Fin n → ZMod 2))).filter
    fun p => (∑ i, p.1 i) = ∑ j, p.2 j
  have nonempty : choices.Nonempty := ⟨(0,0), by simp [choices]⟩
  obtain ⟨⟨r,c⟩,h,best⟩ := choices.exists_max_image (fun p => score D p.1 p.2) nonempty
  have parity := (Finset.mem_filter.mp h).2
  have optimal (u : Fin m → ZMod 2) (v : Fin n → ZMod 2)
      (hu : (∑ i, u i) = ∑ j, v j) : score D u v ≤ score D r c :=
    best (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  let b := majority D r
  have point (j : Fin n) : hits D r j (c j) ≤ hits D r j (b j) := by
    dsimp [b, majority]
    split <;> rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (c j) with hc|hc <;> rw [hc] <;> omega
  by_cases hs : (∑ i, r i) = ∑ j, b j
  · refine ⟨r,b,hs,Or.inl rfl,fun u v huv => (optimal u v huv).trans ?_⟩
    exact Finset.sum_le_sum fun j _ => point j
  · have diff : ∃ j, b j ≠ c j := by
      by_contra! he
      exact hs (by simpa only [he] using parity)
    obtain ⟨j,hj⟩ := diff
    have t : ∀ a z : ZMod 2, a ≠ z → a+1 = z := by decide
    have fixed : (∑ i, r i) = ∑ k, flip b j k := by
      simpa [OMA.S_mo_96057.flip, Finset.sum_add_distrib] using (t _ _ (Ne.symm hs)).symm
    refine ⟨r,flip b j,fixed,Or.inr ⟨j,rfl⟩,fun u v huv => (optimal u v huv).trans ?_⟩
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k=j
    · subst k
      simp [OMA.S_mo_96057.flip,t _ _ hj]
    · simpa [OMA.S_mo_96057.flip,hk] using point k

