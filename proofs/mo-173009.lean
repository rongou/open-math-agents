import OMAStatements.S_mo_173009
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_173009

theorem x196a_det_one_one {K : Type} [Field K] (x : K) :
    (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) => x)).det = x := by
  simp [Matrix.det_unique]

theorem x196a_kron_det {K : Type} [Field K] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin r) (Fin r) K) :
    (Matrix.kroneckerMap (· * ·) A B).det = A.det ^ r * B.det ^ n := by
  have := Matrix.det_kronecker A B
  simpa [Fintype.card_fin] using this

theorem x196a_part2a {K : Type} [Field K] {m r : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) :
    twistedComplexDet (twistByLocalSystem D M) =
      (complexDet D) ^ r * ∏ i : Fin (m + 1), (M i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
  unfold twistedComplexDet twistByLocalSystem complexDet
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [x196a_kron_det, mul_zpow]
  congr 1
  · rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm]

theorem x196a_part2b {K : Type} [Field K] {m r : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M : Fin (m + 1) → Matrix (Fin r) (Fin r) K) (hr : 1 ≤ r) :
    twistedComplexDet (twistByLocalSystem D M) =
      (complexDet D) ^ (r - 1) * twistedComplexDet (twistByDetBundle D M) := by
  rw [x196a_part2a]
  have h1 : twistedComplexDet (twistByDetBundle D M) =
      complexDet D * ∏ i : Fin (m + 1), (M i).det ^ ((-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
    unfold twistedComplexDet twistByDetBundle complexDet
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    erw [x196a_kron_det (D i) (fun (_ : Fin 1) (_ : Fin 1) => (M i).det)]
    have : (Matrix.det (fun (_ : Fin 1) (_ : Fin 1) => (M i).det)) = (M i).det :=
      x196a_det_one_one _
    rw [this, pow_one, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (c i : ℤ)]
  rw [h1, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]

theorem x196a_zpow_sum {K : Type} [Field K] {ι : Type} [DecidableEq ι] (x : K) (hx : x ≠ 0)
    (e : ι → ℤ) (s : Finset ι) : ∏ i ∈ s, x ^ (e i) = x ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

theorem x196a_part3 {K : Type} [Field K] {m r : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (M₀ : Matrix (Fin r) (Fin r) K) (h : M₀.det ≠ 0) :
    twistedComplexDet (twistByLocalSystem D (fun _ => M₀)) =
      (complexDet D) ^ r * M₀.det ^ (complexEulerChar c) := by
  rw [x196a_part2a]
  congr 1
  unfold complexEulerChar
  exact x196a_zpow_sum _ h _ _

theorem x196a_rev_sign (m : ℕ) (hm : m % 2 = 1) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) = -(-1 : ℤ) ^ (i : ℕ) := by
  rw [Fin.val_rev]
  have hi := i.isLt
  have h2 : (i : ℕ) + (m + 1 - (i + 1)) = m := by omega
  have : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (m + 1 - (i + 1)) = -1 := by
    rw [← pow_add, h2]; exact Odd.neg_one_pow (Nat.odd_iff.mpr hm)
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rw [h] at this ⊢ <;> linarith

theorem x196a_sign_law (m : ℕ) (i : Fin (m + 1)) :
    (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) =
      (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) := by
  rw [Fin.val_rev, ← pow_succ, ← pow_add]
  have hi := i.isLt
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := m + 1 + _)]
  congr 1
  omega

theorem x196a_euler (m : ℕ) (c : Fin (m + 1) → ℕ) (hm : m % 2 = 1)
    (hc : ∀ i : Fin (m + 1), c (Fin.rev i) = c i) : complexEulerChar c = 0 := by
  unfold complexEulerChar
  have h : ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ) =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ) * (c (Fin.rev i) : ℤ) :=
    (Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)).symm
  simp only [x196a_rev_sign m hm, hc, neg_mul, Finset.sum_neg_distrib] at h
  linarith

theorem x196a_inv {K : Type} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K) (hm : m % 2 = 1)
    (f : Fin (m + 1) → K) (hf : ∀ i, f (Fin.rev i) = f i) :
    ∏ i : Fin (m + 1), f i ^ ((-1 : ℤ) ^ (i : ℕ)) =
      (∏ i : Fin (m + 1), f i ^ ((-1 : ℤ) ^ (i : ℕ)))⁻¹ := by
  have h : ∏ i : Fin (m + 1), f i ^ ((-1 : ℤ) ^ (i : ℕ)) =
      ∏ i : Fin (m + 1), f (Fin.rev i) ^ ((-1 : ℤ) ^ ((Fin.rev i : Fin (m + 1)) : ℕ)) :=
    (Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)).symm
  conv_lhs => rw [h]
  simp only [x196a_rev_sign m hm, hf, zpow_neg, Finset.prod_inv_distrib]

theorem x196a_sq {K : Type} [Field K] (x : K) (hx : x ≠ 0) (h : x = x⁻¹) : x ^ 2 = 1 := by
  have : x * x = 1 := by
    calc x * x = x * x⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hx
  rw [sq, this]

theorem x196a_part4c {K : Type} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (hm : m % 2 = 1) (hD : ∀ i, (D i).det ≠ 0)
    (hs : ∀ i : Fin (m + 1), (D (Fin.rev i)).det = (D i).det) :
    (complexDet D) ^ 2 = 1 := by
  apply x196a_sq
  · unfold complexDet
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hD i))
  · exact x196a_inv c D hm (fun i => (D i).det) hs

theorem x196a_part4d {K : Type} [Field K] {m : ℕ} (c : Fin (m + 1) → ℕ)
    (D : ∀ i : Fin (m + 1), Matrix (Fin (c i)) (Fin (c i)) K)
    (hm : m % 2 = 1) (hD : ∀ i, (D i).det ≠ 0)
    (hs : ∀ i : Fin (m + 1), (D (Fin.rev i)).det ^ 2 = (D i).det ^ 2) :
    (complexDet D) ^ 4 = 1 := by
  have e : (complexDet D) ^ 2 = ∏ i : Fin (m + 1), ((D i).det ^ 2) ^ ((-1 : ℤ) ^ (i : ℕ)) := by
    unfold complexDet
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have : (complexDet D ^ 2) ^ 2 = 1 := by
    apply x196a_sq
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hD i)))
    · rw [e]; exact x196a_inv c D hm (fun i => (D i).det ^ 2) hs
  rw [← this, ← pow_mul]

theorem OMA.solution : type_of% @OMA.S_mo_173009.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ m c
    refine ⟨?_, ?_, ?_⟩
    · unfold complexDet; simp
    · intro A B; unfold complexDet
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Matrix.det_mul, mul_zpow]
    · intro D; unfold complexDet; simp [Matrix.det_transpose]
  · intro K _ m r c D M
    exact ⟨x196a_part2a c D M, x196a_part2b c D M⟩
  · intro K _ m r c D M₀ h
    exact x196a_part3 c D M₀ h
  · refine ⟨x196a_sign_law, x196a_euler, ?_, ?_⟩
    · intro K _ m c D hm hD hs; exact x196a_part4c c D hm hD hs
    · intro K _ m c D hm hD hs; exact x196a_part4d c D hm hD hs
