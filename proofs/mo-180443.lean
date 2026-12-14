import OMAStatements.S_mo_180443

private lemma kalmanPredict_closed {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ)
    (s : ℕ)
    (xhat0 : Fin d → ℝ) :
    ∀ N : ℕ,
      OMA.S_mo_180443.kalmanPredict A B u s xhat0 N =
        (A ^ N).mulVec xhat0 +
          ∑ k : Fin N, (A ^ (N - 1 - k.val)).mulVec (B.mulVec (u (s + k.val)))
  | 0 => by
    simp [OMA.S_mo_180443.kalmanPredict]
  | N + 1 => by
    rw [OMA.S_mo_180443.kalmanPredict, kalmanPredict_closed A B u s xhat0 N]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ']
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mulVec]
    rw [add_assoc]
    congr 1
    rw [Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    have hk : N - k.val = N - 1 - k.val + 1 := by omega
    rw [hk]

private lemma kalmanError_closed {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ)
    (w x : ℕ → Fin d → ℝ)
    (hx : ∀ k, x (k + 1) = A.mulVec (x k) + B.mulVec (u k) + w k)
    (s : ℕ)
    (xhat0 : Fin d → ℝ) :
    ∀ N : ℕ,
      x (s + N) - OMA.S_mo_180443.kalmanPredict A B u s xhat0 N =
        (A ^ N).mulVec (x s - xhat0) +
          ∑ k : Fin N, (A ^ (N - 1 - k.val)).mulVec (w (s + k.val))
  | 0 => by
    simp [OMA.S_mo_180443.kalmanPredict]
  | N + 1 => by
    rw [← add_assoc, hx (s + N), OMA.S_mo_180443.kalmanPredict]
    have hstep :
        A.mulVec (x (s + N)) + B.mulVec (u (s + N)) + w (s + N) -
          (A.mulVec (OMA.S_mo_180443.kalmanPredict A B u s xhat0 N) + B.mulVec (u (s + N))) =
        A.mulVec (x (s + N) - OMA.S_mo_180443.kalmanPredict A B u s xhat0 N) + w (s + N) := by
      rw [Matrix.mulVec_sub]
      abel
    rw [hstep, kalmanError_closed A B u w x hx s xhat0 N]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ']
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mulVec]
    rw [add_assoc]
    congr 1
    rw [Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    have hk : N - k.val = N - 1 - k.val + 1 := by omega
    rw [hk]

private lemma kalmanCov_closed {d : ℕ}
    (A Q P0 : Matrix (Fin d) (Fin d) ℝ) :
    ∀ N : ℕ,
      OMA.S_mo_180443.kalmanCov A Q P0 N =
        A ^ N * P0 * A.transpose ^ N +
          ∑ k : Fin N, A ^ (N - 1 - k.val) * Q * A.transpose ^ (N - 1 - k.val)
  | 0 => by
    simp [OMA.S_mo_180443.kalmanCov]
  | N + 1 => by
    rw [OMA.S_mo_180443.kalmanCov, kalmanCov_closed A Q P0 N]
    rw [Matrix.mul_add, Matrix.add_mul]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mul, Matrix.mul_one]
    rw [add_assoc]
    have h1 : A * (A ^ N * P0 * A.transpose ^ N) * A.transpose =
        A ^ (N + 1) * P0 * A.transpose ^ (N + 1) := by
      rw [pow_succ', pow_succ]
      simp only [Matrix.mul_assoc]
    rw [h1]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : N - k.val = N - 1 - k.val + 1 := by omega
    rw [hk, pow_succ', pow_succ]
    simp only [Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_180443.main := by
  intro d m A B Q P0 u w x s N xhat0 hx
  exact ⟨kalmanPredict_closed A B u s xhat0 N,
    kalmanError_closed A B u w x hx s xhat0 N,
    kalmanCov_closed A Q P0 N⟩
