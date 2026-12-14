import OMAStatements.S_mo_467389

open OMA.S_mo_467389

private def nextOffDiag {K : Type} [Field K] {n : ℕ} (a : Fin n → K)
    (B M : Matrix (Fin n) (Fin n) K) (k : ℕ) (i j : Fin n) : K :=
  if i = j then 0
  else ((k : K) * M i j - (B * M) i j + M i j * B j j) / (a i - a j)

private def nextMat {K : Type} [Field K] {n : ℕ} (a : Fin n → K)
    (B M : Matrix (Fin n) (Fin n) K) (k : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if i = j then
      ((k + 1 : ℕ) : K)⁻¹ * ∑ l : Fin n, B i l * nextOffDiag a B M k l i
    else
      nextOffDiag a B M k i j

private def gaugeRec {K : Type} [Field K] {n : ℕ} (a : Fin n → K)
    (B : Matrix (Fin n) (Fin n) K) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 1
  | k + 1 => nextMat a B (gaugeRec a B k) k

private lemma diag_comm_entry {K : Type} [CommRing K] {n : ℕ} (a : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (Matrix.diagonal a * M) i j - (M * Matrix.diagonal a) i j = (a i - a j) * M i j := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma mul_diagPart_entry {K : Type} [CommRing K] {n : ℕ}
    (B M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (M * diagPart B) i j = M i j * B j j := by
  simp [diagPart, Matrix.mul_diagonal]

private lemma gaugeRec_diag_eq {K : Type} [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → K) (B : Matrix (Fin n) (Fin n) K) (k : ℕ) (i : Fin n) :
    (k : K) * gaugeRec a B k i i =
      (B * gaugeRec a B k) i i - gaugeRec a B k i i * B i i := by
  cases k with
  | zero =>
    simp [gaugeRec]
  | succ m =>
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hdiag : gaugeRec a B (m + 1) i i =
        ((m + 1 : ℕ) : K)⁻¹ * ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
      simp [gaugeRec, nextMat]
    have hmul : ((m + 1 : ℕ) : K) * gaugeRec a B (m + 1) i i =
        ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
      rw [hdiag, mul_inv_cancel_left₀ hm1]
    rw [hmul]
    rw [Matrix.mul_apply]
    have hsum : ∑ l : Fin n, B i l * gaugeRec a B (m + 1) l i =
        B i i * gaugeRec a B (m + 1) i i +
        ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
      have hterm : ∀ l : Fin n,
          B i l * gaugeRec a B (m + 1) l i =
            (if l = i then B i i * gaugeRec a B (m + 1) i i else 0) +
            B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
        intro l
        by_cases hli : l = i
        · subst hli
          simp [nextOffDiag]
        · rw [gaugeRec, nextMat, Matrix.of_apply, if_neg hli, if_neg hli, zero_add]
      calc ∑ l : Fin n, B i l * gaugeRec a B (m + 1) l i
          = ∑ l : Fin n, ((if l = i then B i i * gaugeRec a B (m + 1) i i else 0) +
              B i l * nextOffDiag a B (gaugeRec a B m) m l i) :=
            Finset.sum_congr rfl (fun l _ => hterm l)
        _ = (∑ l : Fin n, if l = i then B i i * gaugeRec a B (m + 1) i i else 0) +
              ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i :=
            Finset.sum_add_distrib
        _ = B i i * gaugeRec a B (m + 1) i i +
              ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    rw [hsum]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_467389.main := by
  intro K _ _ n a ha B
  refine ⟨gaugeRec a B, ⟨rfl, ?_⟩, ?_⟩
  · intro k
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
      diag_comm_entry, mul_diagPart_entry]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, zero_mul, zero_add]
      exact gaugeRec_diag_eq a B k i
    · have haij : a i - a j ≠ 0 := sub_ne_zero.mpr (fun h => hij (ha h))
      have hentry : gaugeRec a B (k + 1) i j =
          ((k : K) * gaugeRec a B k i j - (B * gaugeRec a B k) i j +
            gaugeRec a B k i j * B j j) / (a i - a j) := by
        simp [gaugeRec, nextMat, nextOffDiag, hij]
      rw [hentry, mul_div_cancel₀ _ haij]
      ring
  · rintro G ⟨hG0, hGrec⟩
    funext k
    induction k with
    | zero => exact hG0
    | succ m ih =>
      -- First prove off-diagonal entries match, then diagonal entries match
      have hoff : ∀ i j : Fin n, i ≠ j → G (m + 1) i j = gaugeRec a B (m + 1) i j := by
        intro i j hij
        have haij : a i - a j ≠ 0 := sub_ne_zero.mpr (fun h => hij (ha h))
        have h := congrFun (congrFun (hGrec m) i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
          diag_comm_entry, mul_diagPart_entry, ih] at h
        have heq : (a i - a j) * G (m + 1) i j =
            (m : K) * gaugeRec a B m i j - (B * gaugeRec a B m) i j +
              gaugeRec a B m i j * B j j := by
          linear_combination -h
        have hdiv : G (m + 1) i j =
            ((m : K) * gaugeRec a B m i j - (B * gaugeRec a B m) i j +
              gaugeRec a B m i j * B j j) / (a i - a j) :=
          eq_div_of_mul_eq haij (by rw [mul_comm]; exact heq)
        rw [hdiv]
        simp [gaugeRec, nextMat, nextOffDiag, hij]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have h := congrFun (congrFun (hGrec (m + 1)) i) i
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
          diag_comm_entry, mul_diagPart_entry, sub_self, zero_mul, zero_add] at h
        have hmul_G : ((m + 1 : ℕ) : K) * G (m + 1) i i =
            ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
          rw [h, Matrix.mul_apply]
          have hsum : ∑ l : Fin n, B i l * G (m + 1) l i =
              B i i * G (m + 1) i i +
              ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
            have hterm : ∀ l : Fin n,
                B i l * G (m + 1) l i =
                  (if l = i then B i i * G (m + 1) i i else 0) +
                  B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
              intro l
              by_cases hli : l = i
              · subst hli
                simp [nextOffDiag]
              · rw [hoff l i hli, gaugeRec, nextMat, Matrix.of_apply, if_neg hli, if_neg hli,
                  zero_add]
            calc ∑ l : Fin n, B i l * G (m + 1) l i
                = ∑ l : Fin n, ((if l = i then B i i * G (m + 1) i i else 0) +
                    B i l * nextOffDiag a B (gaugeRec a B m) m l i) :=
                  Finset.sum_congr rfl (fun l _ => hterm l)
              _ = (∑ l : Fin n, if l = i then B i i * G (m + 1) i i else 0) +
                    ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i :=
                  Finset.sum_add_distrib
              _ = B i i * G (m + 1) i i +
                    ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
                  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
          rw [hsum]
          ring
        have hdiag_rec : ((m + 1 : ℕ) : K) * gaugeRec a B (m + 1) i i =
            ∑ l : Fin n, B i l * nextOffDiag a B (gaugeRec a B m) m l i := by
          simp only [gaugeRec, nextMat, Matrix.of_apply, if_true]
          rw [mul_inv_cancel_left₀ hm1]
        exact mul_left_cancel₀ hm1 (hmul_G.trans hdiag_rec.symm)
      · exact hoff i j hij
