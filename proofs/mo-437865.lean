import OMAStatements.S_mo_437865
import Mathlib.Data.Nat.Find

open OMA.S_mo_437865

theorem OMA.solution : type_of% @OMA.S_mo_437865.main := by
  classical
  constructor
  · intro f l r hlr
    exact Finset.sum_Ico_eq_sub f hlr
  · intro N f β
    let σ := Tuple.sort β
    have hmono : Monotone (β ∘ σ) := Tuple.monotone_sort β
    refine ⟨σ, hmono, ?_⟩
    intro γ
    let P (n : ℕ) : Prop := n = N ∨ ∃ j : Fin N, j.val = n ∧ ¬ β (σ j) ≤ γ
    have hex : ∃ n, P n := ⟨N, Or.inl rfl⟩
    let k := Nat.find hex
    have hk : k ≤ N := Nat.find_min' hex (show P N from Or.inl rfl)
    have hprefix (j : Fin N) : β (σ j) ≤ γ ↔ j.val < k := by
      constructor
      · intro hj
        by_contra h
        have hkj : k ≤ j.val := le_of_not_gt h
        rcases (show P k from Nat.find_spec hex) with hN | ⟨i, hi, hbad⟩
        · exact (not_le_of_gt j.isLt) (hN.symm.trans_le hkj)
        · have hij : i ≤ j := show i.val ≤ j.val from hi.trans_le hkj
          exact hbad ((hmono hij).trans hj)
      · intro hj
        by_contra hbad
        exact Nat.find_min hex hj (show P j.val from Or.inr ⟨j, rfl, hbad⟩)
    refine ⟨k, hk, hprefix, ?_⟩
    symm
    apply Finset.sum_bij (fun j _ => σ j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprefix j).mpr (Finset.mem_filter.mp hj).2⟩
    · intro i hi j hj hij
      exact σ.injective hij
    · intro i hi
      refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
      apply (hprefix (σ.symm i)).mp
      simpa only [σ.apply_symm_apply] using (Finset.mem_filter.mp hi).2
    · intro j hj
      rfl
