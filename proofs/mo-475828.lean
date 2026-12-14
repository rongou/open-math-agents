import OMAStatements.S_mo_475828

theorem OMA.solution : type_of% @OMA.S_mo_475828.main := by
  intro d m Γ
  dsimp only
  set S : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin m, Γ i
  constructor
  · -- Second moment
    have hsplit : ∀ i j : Fin m,
        OMA.S_mo_475828.wishartE2 Γ i j =
          Γ i * Γ j + if i = j then (Matrix.trace (Γ i)) • Γ i else 0 := by
      intro i j
      unfold OMA.S_mo_475828.wishartE2
      split_ifs with h <;> simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · simp only [← Finset.mul_sum, ← Finset.sum_mul, S]
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · -- Third moment
    have hsplit3 : ∀ i j k : Fin m,
        OMA.S_mo_475828.wishartE3 Γ i j k =
          Γ i * Γ j * Γ k
            + (if i = j then (Matrix.trace (Γ i)) • (Γ i * Γ k) else 0)
            + (if j = k then (Matrix.trace (Γ j)) • (Γ i * Γ j) else 0)
            + (if i = k then (Matrix.trace (Γ i * Γ j)) • Γ i else 0)
            + (if i = j ∧ j = k then
                (Matrix.trace (Γ i * Γ i)) • Γ i + (Matrix.trace (Γ i) ^ 2) • Γ i
              else 0) := by
      intro i j k
      unfold OMA.S_mo_475828.wishartE3
      by_cases hij : i = j
      · subst hij
        by_cases hjk : i = k
        · subst hjk
          simp only [and_self, if_true, two_mul, add_smul]
          abel
        · simp only [hjk, and_false, if_false, if_true, add_zero, add_mul, smul_mul_assoc]
      · by_cases hjk : j = k
        · subst hjk
          simp only [hij, false_and, if_false, if_true, add_zero, mul_add, mul_smul_comm, mul_assoc]
        · by_cases hik : i = k
          · subst hik
            simp only [hij, hjk, false_and, if_false, if_true, add_zero]
          · simp only [hij, hjk, hik, false_and, if_false, add_zero]
    simp_rw [hsplit3, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, Γ i * Γ j * Γ k = S * S * S := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, S]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (if i = j then (Matrix.trace (Γ i)) • (Γ i * Γ k) else 0) =
        ∑ i : Fin m, (Matrix.trace (Γ i)) • (Γ i * S) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.smul_sum, ← Finset.mul_sum, S]
    have h3 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (if j = k then (Matrix.trace (Γ j)) • (Γ i * Γ j) else 0) =
        ∑ j : Fin m, (Matrix.trace (Γ j)) • (S * Γ j) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [← Finset.smul_sum, ← Finset.sum_mul, S]
    have h4 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (if i = k then (Matrix.trace (Γ i * Γ j)) • Γ i else 0) =
        ∑ i : Fin m, (Matrix.trace (Γ i * S)) • Γ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_smul]
      congr 1
      rw [← Matrix.trace_sum, ← Finset.mul_sum]
    have h5 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (if i = j ∧ j = k then
          (Matrix.trace (Γ i * Γ i)) • Γ i + (Matrix.trace (Γ i) ^ 2) • Γ i
        else 0) =
        ∑ i : Fin m, ((Matrix.trace (Γ i * Γ i)) • Γ i + (Matrix.trace (Γ i) ^ 2) • Γ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : ∀ j : Fin m,
          (∑ k : Fin m, if i = j ∧ j = k then
            (Matrix.trace (Γ i * Γ i)) • Γ i + (Matrix.trace (Γ i) ^ 2) • Γ i else 0) =
          if i = j then
            (Matrix.trace (Γ i * Γ i)) • Γ i + (Matrix.trace (Γ i) ^ 2) • Γ i else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [true_and, if_true, Finset.sum_ite_eq, Finset.mem_univ]
        · simp only [hij, false_and, if_false, Finset.sum_const_zero]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, h2, h3, h4, h5]
    simp only [Finset.sum_add_distrib]
    abel
