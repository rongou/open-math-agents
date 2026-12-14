import OMAStatements.S_mo_365264

open OMA.S_mo_365264

theorem OMA.solution : type_of% @OMA.S_mo_365264.main := by
  intro R _ n u v ⟨hu_diag, hu_low⟩ ⟨hv_diag, hv_low⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu_diag, hv_diag, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hu_low i k hlt, zero_mul]
      · rw [hv_low k i hgt, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro i j hji
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [hu_low i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hv_low k j hjk, mul_zero]
  · unfold superdiagSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    have hne : i.castSucc ≠ i.succ := ne_of_lt i.castSucc_lt_succ
    have hpair : ∑ k : Fin (n + 1), u i.castSucc k * v k i.succ =
        ∑ k ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1))), u i.castSucc k * v k i.succ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases h1 : k < i.castSucc
      · rw [hu_low i.castSucc k h1, zero_mul]
      · have h2 : i.succ < k := by
          have : i.castSucc.val ≤ k.val := not_lt.mp h1
          have hne1 : k.val ≠ i.castSucc.val := fun h => hk.1 (Fin.ext h)
          have hne2 : k.val ≠ i.succ.val := fun h => hk.2 (Fin.ext h)
          show i.succ.val < k.val
          simp only [Fin.val_castSucc, Fin.val_succ] at *
          omega
        rw [hv_low k i.succ h2, mul_zero]
    rw [hpair, Finset.sum_pair hne, hu_diag, hv_diag, one_mul, mul_one, add_comm]
