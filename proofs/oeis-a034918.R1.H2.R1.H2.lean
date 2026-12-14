import OMAReductions.R_oeis_a034918_R1_H2_R1

-- Credit: @mrcoven94
-- The order-two seed and its Kronecker powers also appear in desk note
-- #1650878 from @circular-reference-101.
open Matrix OMA.S_oeis_a034918
open scoped Kronecker

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4cc9f8ec0aa65558a50cafca7d553beac4cbff4f/proofs/mo-476424.lean#L20-L30 (via LTS Wiki)
private lemma rev_e {m n : ℕ} (i : Fin (m * n)) :
    finProdFinEquiv.symm (Fin.rev i) =
      (Fin.rev (finProdFinEquiv.symm i).1, Fin.rev (finProdFinEquiv.symm i).2) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  apply Fin.ext; simp only [Fin.val_rev, finProdFinEquiv_apply_val]
  obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_lt a.isLt
  obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_lt b.isLt
  generalize (a : ℕ) = x, (b : ℕ) = y at *
  rw [ha', hb', show x + a' + 1 - (x + 1) = a' by omega, show y + b' + 1 - (y + 1) = b' by omega]
  exact Nat.sub_eq_of_eq_add (by ring)

private def GoodOrder (n : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ, IsPersymmetric A ∧ A.IsHadamard ∧ 0 < A.det

private theorem good_mul {m n : ℕ} (hm : GoodOrder m) (hn : GoodOrder n) :
    GoodOrder (m*n) := by
  obtain ⟨A,hA,hadA,posA⟩ := hm
  obtain ⟨B,hB,hadB,posB⟩ := hn
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  refine ⟨reindex e e (A ⊗ₖ B), ?_, (hadA.kronecker hadB).reindex e e, ?_⟩
  · intro i j
    change A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 =
      A (finProdFinEquiv.symm j.rev).1 (finProdFinEquiv.symm i.rev).1 *
        B (finProdFinEquiv.symm j.rev).2 (finProdFinEquiv.symm i.rev).2
    rw [rev_e j, rev_e i]
    exact congrArg₂ (· * ·) (hA _ _) (hB _ _)
  · rw [det_reindex_self, det_kronecker]
    exact mul_pos (pow_pos posA _) (pow_pos posB _)

private theorem good_two : GoodOrder 2 := by
  let K : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;-1,1]
  refine ⟨K, ?_, ⟨?_, by decide +kernel, by decide +kernel⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [K, Unitary.mem_iff]
  · norm_num [K, det_fin_two]

theorem OMA.solution : OMA.R_oeis_a034918_R1_H2_R1.H2 := by
  intro k hk
  change GoodOrder (2^k)
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k with
    | zero => exact good_two
    | succ k ih =>
      rw [pow_succ]
      exact good_mul ih good_two
