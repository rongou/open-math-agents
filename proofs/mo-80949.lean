import OMAStatements.S_mo_80949

open OMA.S_mo_80949

private lemma mem_Gamma2_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    A ∈ Gamma2 ↔
      (A.1 0 0 : ZMod 2) = 1 ∧ (A.1 0 1 : ZMod 2) = 0 ∧
      (A.1 1 0 : ZMod 2) = 0 ∧ (A.1 1 1 : ZMod 2) = 1 := by
  change Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) A = 1 ↔ _
  constructor
  · intro h
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
    have h01 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1
    have h10 := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0
    have h11 := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 1
    simpa using And.intro h00 (And.intro h01 (And.intro h10 h11))
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simpa using ‹_›

private lemma T1_zpow (k : ℤ) :
    ((T1 ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) = !![1, 2 * k; 0, 1] := by
  have hnat : ∀ n : ℕ, ((T1 ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) = !![1, 2 * (n : ℤ); 0, 1] := by
    intro n
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ]
      change ((T1 ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * T1.1) = _
      rw [ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  cases k with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hinv : ((T1 ^ (n + 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹).1 *
        (T1 ^ (n + 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 = 1 :=
      congr_arg Subtype.val (inv_mul_cancel (T1 ^ (n + 1)))
    rw [hnat (n + 1)] at hinv
    have h2 := congr_arg (· * !![1, 2 * Int.negSucc n; 0, 1]) hinv
    have hmul' : !![1, 2 * ((n + 1 : ℕ) : ℤ); 0, 1] * !![1, 2 * Int.negSucc n; 0, 1] =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Int.negSucc_eq] <;> ring
    rw [Matrix.mul_assoc, hmul', Matrix.mul_one, Matrix.one_mul] at h2
    exact h2

private lemma mem_closure_of_Gamma2 :
    ∀ n : ℕ, ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      A ∈ Gamma2 → (A.1 0 0).natAbs + (A.1 1 0).natAbs = n →
      A ∈ Subgroup.closure ({T1, T2, negI} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hn
    have hT1 : T1 ∈ Subgroup.closure ({T1, T2, negI} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :=
      Subgroup.subset_closure (by simp)
    have hT2 : T2 ∈ Subgroup.closure ({T1, T2, negI} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :=
      Subgroup.subset_closure (by simp)
    have hnegI : negI ∈ Subgroup.closure ({T1, T2, negI} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :=
      Subgroup.subset_closure (by simp)
    have hT1G : T1 ∈ Gamma2 := by
      rw [mem_Gamma2_iff]
      decide
    have hT2G : T2 ∈ Gamma2 := by
      rw [mem_Gamma2_iff]
      decide
    have hmod := (mem_Gamma2_iff A).1 hA
    rcases hmod with ⟨ha_mod, hb_mod, hc_mod, _hd_mod⟩
    have ha_sub_even : (2 : ℤ) ∣ A.1 0 0 - 1 := by
      have h0 : ((A.1 0 0 - 1 : ℤ) : ZMod 2) = 0 := by simp [ha_mod]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A.1 0 0 - 1) 2).1 h0
    have hb_even : (2 : ℤ) ∣ A.1 0 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (A.1 0 1) 2).1 hb_mod
    have hc_even : (2 : ℤ) ∣ A.1 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (A.1 1 0) 2).1 hc_mod
    have ha_ne : A.1 0 0 ≠ 0 := by
      rcases ha_sub_even with ⟨k, hk⟩
      omega
    by_cases hc0 : A.1 1 0 = 0
    · have hdet : A.1 0 0 * A.1 1 1 = 1 := by
        have hd := A.2
        rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at hd
        exact hd
      have ha1 : A.1 0 0 = 1 ∨ A.1 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
      rcases hb_even with ⟨k, hk⟩
      rcases ha1 with ha1 | ha1
      · have hd1 : A.1 1 1 = 1 := by nlinarith
        have hAeq : A = T1 ^ k := by
          ext i j
          rw [T1_zpow]
          fin_cases i <;> fin_cases j <;> simp [ha1, hd1, hc0, hk]
        rw [hAeq]
        exact Subgroup.zpow_mem _ hT1 k
      · have hd1 : A.1 1 1 = -1 := by nlinarith
        have hAeq : A = negI * T1 ^ (-k) := by
          ext i j
          change A.1 i j = (negI.1 * (T1 ^ (-k) : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) i j
          rw [T1_zpow]
          fin_cases i <;> fin_cases j <;>
            simp [negI, Matrix.mul_apply, Fin.sum_univ_two, ha1, hd1, hc0, hk]
        rw [hAeq]
        exact Subgroup.mul_mem _ hnegI (Subgroup.zpow_mem _ hT1 (-k))
    · have hne : (A.1 0 0).natAbs ≠ (A.1 1 0).natAbs := by
        rcases ha_sub_even with ⟨k, hk⟩
        rcases hc_even with ⟨m, hm⟩
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hchoice : (A.1 1 0 - 2 * A.1 0 0).natAbs < (A.1 1 0).natAbs ∨
            (A.1 1 0 + 2 * A.1 0 0).natAbs < (A.1 1 0).natAbs := by omega
        rcases hchoice with hsub | hadd
        · let B := T2 * A
          have hBG : B ∈ Gamma2 := Subgroup.mul_mem _ hT2G hA
          have hB00 : B.1 0 0 = A.1 0 0 := by
            change (T2.1 * A.1) 0 0 = _
            simp [T2, Matrix.mul_apply, Fin.sum_univ_two]
          have hB10 : B.1 1 0 = A.1 1 0 - 2 * A.1 0 0 := by
            change (T2.1 * A.1) 1 0 = _
            simp [T2, Matrix.mul_apply, Fin.sum_univ_two]; ring
          have hBmem := ih ((B.1 0 0).natAbs + (B.1 1 0).natAbs) (by omega) B hBG rfl
          have hAeq : A = T2⁻¹ * B := by simp [B]
          rw [hAeq]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hT2) hBmem
        · let B := T2⁻¹ * A
          have hBG : B ∈ Gamma2 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hT2G) hA
          have hT2inv : (T2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 = !![1, 0; 2, 1] := by
            have h := congr_arg Subtype.val (inv_mul_cancel T2)
            change (T2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * T2.1 = 1 at h
            have h2 := congr_arg (· * !![1, 0; 2, 1]) h
            have hmul' : T2.1 * !![1, 0; 2, 1] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [T2, Matrix.mul_apply, Fin.sum_univ_two]
            rw [Matrix.mul_assoc, hmul', Matrix.mul_one, Matrix.one_mul] at h2
            exact h2
          have hB00 : B.1 0 0 = A.1 0 0 := by
            change ((T2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * A.1) 0 0 = _
            rw [hT2inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hB10 : B.1 1 0 = A.1 1 0 + 2 * A.1 0 0 := by
            change ((T2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * A.1) 1 0 = _
            rw [hT2inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
          have hBmem := ih ((B.1 0 0).natAbs + (B.1 1 0).natAbs) (by omega) B hBG rfl
          have hAeq : A = T2 * B := by simp [B]
          rw [hAeq]
          exact Subgroup.mul_mem _ hT2 hBmem
      · have hchoice : (A.1 0 0 + 2 * A.1 1 0).natAbs < (A.1 0 0).natAbs ∨
            (A.1 0 0 - 2 * A.1 1 0).natAbs < (A.1 0 0).natAbs := by omega
        rcases hchoice with hadd | hsub
        · let B := T1 * A
          have hBG : B ∈ Gamma2 := Subgroup.mul_mem _ hT1G hA
          have hB00 : B.1 0 0 = A.1 0 0 + 2 * A.1 1 0 := by
            change (T1.1 * A.1) 0 0 = _
            simp [T1, Matrix.mul_apply, Fin.sum_univ_two]
          have hB10 : B.1 1 0 = A.1 1 0 := by
            change (T1.1 * A.1) 1 0 = _
            simp [T1, Matrix.mul_apply, Fin.sum_univ_two]
          have hBmem := ih ((B.1 0 0).natAbs + (B.1 1 0).natAbs) (by omega) B hBG rfl
          have hAeq : A = T1⁻¹ * B := by simp [B]
          rw [hAeq]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hT1) hBmem
        · let B := T1⁻¹ * A
          have hBG : B ∈ Gamma2 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hT1G) hA
          have hT1inv : (T1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 = !![1, -2; 0, 1] := by
            simpa using T1_zpow (-1)
          have hB00 : B.1 0 0 = A.1 0 0 - 2 * A.1 1 0 := by
            change ((T1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * A.1) 0 0 = _
            rw [hT1inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
          have hB10 : B.1 1 0 = A.1 1 0 := by
            change ((T1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * A.1) 1 0 = _
            rw [hT1inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hBmem := ih ((B.1 0 0).natAbs + (B.1 1 0).natAbs) (by omega) B hBG rfl
          have hAeq : A = T1 * B := by simp [B]
          rw [hAeq]
          exact Subgroup.mul_mem _ hT1 hBmem

theorem OMA.solution : type_of% @OMA.S_mo_80949.main := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl | rfl
    · show T1 ∈ Gamma2; rw [mem_Gamma2_iff]; decide
    · show T2 ∈ Gamma2; rw [mem_Gamma2_iff]; decide
    · show negI ∈ Gamma2; rw [mem_Gamma2_iff]; decide
  · intro A hA
    exact mem_closure_of_Gamma2 ((A.1 0 0).natAbs + (A.1 1 0).natAbs) A hA rfl
