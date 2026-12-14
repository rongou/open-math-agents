import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R2

/-! Proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2.R3.H2: strict upper bounds on odd abundancy and simple-prime product. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R2.H2 := by
  intro n
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _ha hEq
  have hPR : (1 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.one_le_prod fun q _ => by
      have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
      linarith
  have hPS_pos : (0 : ℚ) < ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_pos fun p _ => by
      have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
      linarith
  have h2inv : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hEq' : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))) = 2 := by
    rw [← mul_assoc]
    exact hEq
  have hRS_lt : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith
  have hS_lt : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith
  have hS_nat : ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p := by
    have hden_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
      Finset.prod_pos fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hrewrite : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = (∏ p ∈ S, (1 + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (0 : ℚ) < p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      field_simp
      ring
    rw [hrewrite, div_lt_iff₀ hden_pos] at hS_lt
    have hL : (∏ p ∈ S, (1 + (p : ℚ))) = ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) := by push_cast; rfl
    have hR : 2 * (∏ p ∈ S, (p : ℚ)) = ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by push_cast; rfl
    rw [hL, hR] at hS_lt
    exact Nat.cast_lt.mp hS_lt
  exact ⟨hRS_lt, hS_lt, hS_nat⟩
