import OMAStatements.S_mo_476536

open OMA.S_mo_476536

theorem OMA.solution : type_of% @OMA.S_mo_476536.main := by
  intro X Y _ _ _ _ A B hA hB
  have hGen : IsMarkovGenerator (randomEvolutionMatrix A B) := by
    constructor
    · intro p q hpq
      unfold randomEvolutionMatrix
      have h1 : 0 ≤ if p.2 = q.2 then A p.2 p.1 q.1 else 0 := by
        split_ifs with h2
        · have hne : p.1 ≠ q.1 := by
            intro h1
            exact hpq (Prod.ext h1 h2)
          exact (hA p.2).1 p.1 q.1 hne
        · exact le_rfl
      have h2 : 0 ≤ if p.1 = q.1 then B p.2 q.2 else 0 := by
        split_ifs with h1
        · have hne : p.2 ≠ q.2 := by
            intro h2
            exact hpq (Prod.ext h1 h2)
          exact hB.1 p.2 q.2 hne
        · exact le_rfl
      exact add_nonneg h1 h2
    · intro p
      unfold randomEvolutionMatrix
      rw [Finset.sum_add_distrib]
      have hsum1 :
          ∑ q : X × Y, (if p.2 = q.2 then A p.2 p.1 q.1 else 0) = 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact (hA p.2).2 p.1
      have hsum2 :
          ∑ q : X × Y, (if p.1 = q.1 then B p.2 q.2 else 0) = 0 := by
        rw [Fintype.sum_prod_type_right]
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact hB.2 p.2
      rw [hsum1, hsum2, add_zero]
  refine ⟨hGen, ?_, ?_⟩
  · intro f x y
    simp only [Matrix.mulVec, dotProduct, randomEvolutionMatrix]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · rw [Fintype.sum_prod_type_right]
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · intro f p hmax
    simp only [Matrix.mulVec, dotProduct]
    have hrow : ∑ q : X × Y, randomEvolutionMatrix A B p q * f p = 0 := by
      rw [← Finset.sum_mul, hGen.2 p, zero_mul]
    have hle :
        ∑ q : X × Y, randomEvolutionMatrix A B p q * (f q - f p) ≤ 0 := by
      apply Finset.sum_nonpos
      intro q _
      by_cases hpq : p = q
      · subst hpq
        simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hGen.1 p q hpq) (sub_nonpos.mpr (hmax q))
    have hsub :
        ∑ q : X × Y, randomEvolutionMatrix A B p q * f q -
          ∑ q : X × Y, randomEvolutionMatrix A B p q * f p ≤ 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa [mul_sub] using hle
    linarith
