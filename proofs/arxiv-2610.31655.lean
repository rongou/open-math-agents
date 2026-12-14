import OMAStatements.S_arxiv_2610_31655

-- Problem: Commutation of structural minors with right-cleared columns
-- Upstream: formal-conjectures statements/arxiv-2610.31655.lean:0 (declaration OMA.S_arxiv_2610_31655.main)
-- Credit: @Faisven22

open OMA.S_arxiv_2610_31655

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31655.main := by
  intro K A _ _ _ m q X E hq hEE hEX hdiag
  have hEE_gt : ∀ i j, j < i → i < m → E i * E j = q • (E j * E i) := by
    intro i j hji him
    have h := hEE j i hji him
    have h2 := congrArg (fun x => q • x) h
    simpa [smul_smul, mul_inv_cancel₀ hq] using h2.symm
  have hmain : ∀ j, j ≤ m → ∀ i, i < m →
      E i * numerator q X E j = (if i < j then q⁻¹ else q) • (numerator q X E j * E i) := by
    intro j
    induction j with
    | zero =>
      intro _ i _
      simp [numerator]
    | succ j ih =>
      intro hjm i him
      have hj : j < m := Nat.lt_of_succ_le hjm
      have hIH := ih (Nat.le_of_lt hj) i him
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h1 : i < j + 1 := Nat.lt_succ_of_lt hij
        simp only [h1, hij, ↓reduceIte] at hIH ⊢
        simp only [numerator, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        rw [← mul_assoc, hEX i j him hj hij.ne, mul_assoc, hEE i j hij hj, mul_smul_comm, hIH,
          smul_sub, mul_assoc]
      · have h1 : i < i + 1 := Nat.lt_succ_self i
        have h2 : ¬ i < i := lt_irrefl i
        simp only [h1, h2, ↓reduceIte] at hIH ⊢
        simp only [numerator, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        rw [← mul_assoc, hdiag i hj, add_mul, smul_mul_assoc, smul_mul_assoc, hIH, smul_smul,
          inv_mul_cancel₀ hq, one_smul, sub_smul, one_smul, smul_sub, smul_smul]
        abel
      · have h1 : ¬ i < j + 1 := by omega
        have h2 : ¬ i < j := by omega
        simp only [h1, h2, ↓reduceIte] at hIH ⊢
        simp only [numerator, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        rw [← mul_assoc, hEX i j him hj hji.ne', mul_assoc, hEE_gt i j hji him, mul_smul_comm,
          hIH, smul_sub, smul_comm, mul_assoc]
  intro i j him hjm
  have h := hmain (j + 1) (Nat.succ_le_of_lt hjm) i him
  simpa [Nat.lt_succ_iff] using h
