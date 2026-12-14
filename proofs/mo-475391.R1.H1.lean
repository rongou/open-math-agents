import OMAReductions.R_mo_475391_R1

/-!
For fixed column order `σ`, `bestForColumns A σ` lists the rows in descending lexicographic
order, and any row order `ρ` gives a permutation of that list. A permutation of a
descending-sorted list is lexicographically at most the list itself; and `bestForColumns A σ`
is at most `largest A`.
-/

namespace OMA.P_mo475391H1F1h

open OMA.S_mo_475391

theorem key {α : Type*} [LinearOrder α] :
    ∀ (l2 l1 : List α), l1.Perm l2 → l2.Pairwise (· ≥ ·) → l1 ≤ l2
  | [], l1, hp, _ => le_of_eq (List.Perm.eq_nil hp)
  | a :: t, l1, hp, hs => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    cases l1 with
    | nil => exact absurd hp.length_eq (by simp)
    | cons b s =>
      have hb : b ∈ a :: t := hp.subset (List.mem_cons_self ..)
      have hba : b ≤ a := by
        rcases List.mem_cons.mp hb with h | h
        · exact h.le
        · exact ha b h
      rcases lt_or_eq_of_le hba with hlt | heq
      · exact le_of_lt (List.Lex.rel hlt)
      · subst heq
        have hst : s.Perm t := hp.cons_inv
        have ih := key t s hst ht
        rcases eq_or_lt_of_le ih with h | h
        · exact le_of_eq (by rw [h])
        · exact le_of_lt (List.Lex.cons h)

theorem sol : OMA.R_mo_475391_R1.H1 := by
  intro m n A ρ σ
  have h1 : matrixWord A ρ σ ≤ bestForColumns A σ := by
    unfold bestForColumns matrixWord
    apply key
    · exact (Equiv.Perm.ofFn_comp_perm ρ (rowWord A σ)).trans
        (Equiv.Perm.ofFn_comp_perm (descendingRows A σ) (rowWord A σ)).symm
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact Tuple.monotone_sort (fun i => OrderDual.toDual (rowWord A σ i)) hij.le
  exact h1.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))

end OMA.P_mo475391H1F1h

theorem OMA.solution : OMA.R_mo_475391_R1.H1 := OMA.P_mo475391H1F1h.sol
