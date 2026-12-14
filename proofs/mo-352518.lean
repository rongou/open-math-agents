import OMAStatements.S_mo_352518

open OMA.S_mo_352518

namespace OMA.P_mo_352518
end OMA.P_mo_352518

theorem OMA.solution : type_of% @OMA.S_mo_352518.main := by
  refine ⟨fun c => Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C c), ?_,
    fun c => Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C c), ?_⟩
  · intro c
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have h2 : (2 : ℕ) ≤ (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).natDegree := by
        rw [Polynomial.natDegree_X_pow_add_C]
      have h3 : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).natDegree ≤ 3 := by
        rw [Polynomial.natDegree_X_pow_add_C]; norm_num
      rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3] at h
      have hne : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ) ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at h2
        omega
      have hmem : Real.sqrt (-c) ∈ (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).roots := by
        rw [Polynomial.mem_roots hne]
        simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [Real.sq_sqrt (by linarith)]
        ring
      rw [h] at hmem
      simp at hmem
    · intro hc
      apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · rw [Polynomial.natDegree_X_pow_add_C]; simp
      · intro x hx
        simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] at hx
        nlinarith [sq_nonneg x]
  · intro c h
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible ℂ h
    rw [Polynomial.degree_X_pow_add_C (by norm_num)] at h1
    norm_num at h1
