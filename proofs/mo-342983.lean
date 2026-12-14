import OMAStatements.S_mo_342983
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

private lemma prob_GL_eq {F : Type} [Field F] [Fintype F] (m : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (m ^ 2) =
      ∏ i ∈ Finset.Icc 1 m, (1 - (Fintype.card F : ℚ) ^ (-(i : ℤ))) := by
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  rw [Matrix.card_GL_field, Nat.cast_prod]
  have hq_sq : (q : ℚ) ^ (m ^ 2) = ∏ _ : Fin m, (q : ℚ) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
  rw [hq_sq, ← Finset.prod_div_distrib]
  have hstep : ∏ i : Fin m, ((q ^ m - q ^ (i : ℕ) : ℕ) : ℚ) / (q : ℚ) ^ m =
      ∏ i : Fin m, (1 - (q : ℚ) ^ (-((m - (i : ℕ) : ℕ) : ℤ))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hle : q ^ (i : ℕ) ≤ q ^ m := Nat.pow_le_pow_right (by omega) i.2.le
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_div,
      div_self (pow_ne_zero m hq0)]
    congr 1
    rw [zpow_neg, zpow_natCast]
    have hpow : (q : ℚ) ^ m = (q : ℚ) ^ (i : ℕ) * (q : ℚ) ^ (m - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le i.2.le]
    rw [hpow]
    field_simp [hq0]
  rw [hstep]
  refine Finset.prod_bij (fun (i : Fin m) _ => m - i.1)
    (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i _ j _ h => Fin.ext (by omega))
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨m - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun i _ => rfl)

private lemma prod_Icc_ne_zero (q : ℚ) (hq1 : 1 < q) (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 m, (1 - q ^ (-(i : ℤ)))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have hpos : 0 < q := by linarith
  have hlt : q ^ (-(i : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]
    right
    exact one_lt_pow₀ hq1 (by omega)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_342983.main := by
  intro F _ _
  refine ⟨fun m => Matrix.card_GL_field m, prob_GL_eq, fun n hn => ?_⟩
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℚ) ≠ 0 := by linarith
  have hqsub : (q : ℚ) - 1 ≠ 0 := by linarith
  have hgl1 : (Nat.card (Matrix.GeneralLinearGroup (Fin (n - 1)) F) : ℚ) =
      (q : ℚ) ^ ((n - 1) ^ 2) * ∏ i ∈ Finset.Icc 1 (n - 1), (1 - (q : ℚ) ^ (-(i : ℤ))) := by
    have h := prob_GL_eq (F := F) (n - 1)
    rw [div_eq_iff (pow_ne_zero _ hq0)] at h
    linarith
  have hgl2 : (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) =
      (q : ℚ) ^ (n ^ 2) * ∏ i ∈ Finset.Icc 1 n, (1 - (q : ℚ) ^ (-(i : ℤ))) := by
    have h := prob_GL_eq (F := F) n
    rw [div_eq_iff (pow_ne_zero _ hq0)] at h
    linarith
  rw [hgl1, hgl2]
  have hprod_split :
      ∏ i ∈ Finset.Icc 2 n,
        ((1 - (q : ℚ) ^ (-(i : ℤ))) * (1 - (q : ℚ) ^ (1 - (i : ℤ))))⁻¹ =
      (∏ i ∈ Finset.Icc 2 n, (1 - (q : ℚ) ^ (-(i : ℤ))))⁻¹ *
      (∏ i ∈ Finset.Icc 1 (n - 1), (1 - (q : ℚ) ^ (-(i : ℤ))))⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, mul_inv]
    congr 1
    congr 1
    refine Finset.prod_bij (fun i _ => i - 1)
      (fun i hi => by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun i hi j hj h => by rw [Finset.mem_Icc] at hi hj; omega)
      (fun k hk => by
        rw [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi => by
        rw [Finset.mem_Icc] at hi
        congr 2
        omega)
  rw [hprod_split]
  have hIcc_n : ∏ i ∈ Finset.Icc 1 n, (1 - (q : ℚ) ^ (-(i : ℤ))) =
      (1 - (q : ℚ) ^ (-(1 : ℤ))) * ∏ i ∈ Finset.Icc 2 n, (1 - (q : ℚ) ^ (-(i : ℤ))) := by
    have hset : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.prod_insert (by simp)]
    simp
  have h1q : 1 - (q : ℚ) ^ (-(1 : ℤ)) = ((q : ℚ) - 1) / (q : ℚ) := by
    rw [zpow_neg_one]
    field_simp
  have hpow_z : (q : ℚ) ^ (1 - (n : ℤ) ^ 2) = (q : ℚ) / (q : ℚ) ^ (n ^ 2) := by
    rw [zpow_sub₀ hq0, zpow_one]
    congr 1
  have hp1 : (∏ i ∈ Finset.Icc 1 (n - 1), (1 - (q : ℚ) ^ (-(i : ℤ)))) ≠ 0 :=
    prod_Icc_ne_zero (q : ℚ) hq1 (n - 1)
  have hp2 : (∏ i ∈ Finset.Icc 2 n, (1 - (q : ℚ) ^ (-(i : ℤ)))) ≠ 0 := by
    have h := prod_Icc_ne_zero (q : ℚ) hq1 n
    rw [hIcc_n] at h
    exact right_ne_zero_of_mul h
  have hqn : (q : ℚ) ^ (n ^ 2) ≠ 0 := pow_ne_zero _ hq0
  have hqn1 : (q : ℚ) ^ ((n - 1) ^ 2) ≠ 0 := pow_ne_zero _ hq0
  rw [hIcc_n, h1q, hpow_z]
  field_simp [hq0, hqsub, hp1, hp2, hqn, hqn1]
