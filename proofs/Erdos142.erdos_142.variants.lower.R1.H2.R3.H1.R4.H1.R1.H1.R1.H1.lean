import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R1

-- Induction in steps of 4: the last four integers are not all in `S` (the argument of the first
-- merged proof, by @weed1231).
open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R1.H1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S s f
    have c : #S ≤ N := by simpa using card_le_card s
    by_cases h : N < 4
    · omega
    have a := ih (N - 4) (by omega) (S.filter (· ≤ N - 4))
      (fun x y => by have := s (mem_filter.1 y).1; simp_all) fun T t => f T (t.trans (coe_subset.2 (filter_subset _ S)))
    have u : #(S.filter (¬ · ≤ N - 4)) ≤ 3 := by
      by_contra n
      have e : S.filter (¬ · ≤ N - 4) = Icc (N - 3) N := eq_of_subset_of_card_le
        (fun x y => by have := s (mem_filter.1 y).1; simp_all; omega) (by rw [Nat.card_Icc]; omega)
      have v := f (Icc (N - 3) N : Finset ℕ) (e ▸ coe_subset.2 (filter_subset _ S)) ⟨N - 3, 1, by simp; norm_cast; omega, by
        ext x
        simp
        constructor
        · rintro ⟨p, q⟩
          exact ⟨x - (N - 3), by norm_cast; omega, by omega⟩
        · rintro ⟨j, p, rfl⟩
          norm_cast at p
          omega⟩
      norm_num at v
    have := S.card_filter_add_card_filter_not (· ≤ N - 4)
    omega
