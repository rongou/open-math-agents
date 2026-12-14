import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2.H1 := by
  classical
  intro a c u S hc ha hp E
  let B := S.filter (fun p => p % 3 ≠ 1)
  let F := fun r : ℕ => S.filter (fun p => r ∣ p + 1)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1.shift_count hc.pos.ne' (fun p h => (hp p h).1) hr h2 E
  have cap (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) : (F r).card ≤ c := by
    have h := budget r hr h2
    have := Nat.factorization_lt r hc.pos.ne'
    change (S.filter _).card ≤ c
    split_ifs at h <;> omega
  have hB : B.card ≤ c + 1 := by
    have sub : B ⊆ insert 3 (F 3) := by
      intro p h
      obtain ⟨hS, hmod⟩ := Finset.mem_filter.mp h
      by_cases hd : 3 ∣ p
      · exact Finset.mem_insert.mpr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hS).1).mp hd).symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS, by omega⟩)
    exact (Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (by have := cap 3 Nat.prime_three (by decide); omega))
  let R := c.primeFactors ∪ B
  have countF : (R.biUnion F).card ≤ (c.primeFactors.card + (c + 1)) * c := by
    apply (Finset.card_biUnion_le_card_mul R F c ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hB _))
    · intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · apply cap r (Nat.prime_of_mem_primeFactors h)
        rintro rfl
        exact hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
      · have hs := (Finset.mem_filter.mp h).1
        apply cap r (hp r hs).1
        rintro rfl
        exact (hp 2 hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  apply le_trans (Finset.card_le_card ?_) countF
  intro p h
  obtain ⟨hS, r, hr, hr2, hmod, hd⟩ := Finset.mem_filter.mp h
  have hF : p ∈ F r := Finset.mem_filter.mpr ⟨hS, hd⟩
  refine Finset.mem_biUnion.mpr ⟨r, ?_, hF⟩
  by_cases hs : r ∈ S
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hmod⟩)
  · apply Finset.mem_union_left
    apply Nat.mem_primeFactors.mpr
    refine ⟨hr, ?_, hc.pos.ne'⟩
    by_contra hn
    have h := budget r hr hr2
    rw [Nat.factorization_eq_zero_of_not_dvd hn, if_neg hs] at h
    have hpos := Finset.card_pos.mpr ⟨p, hF⟩
    change 0 < (S.filter _).card at hpos
    omega
