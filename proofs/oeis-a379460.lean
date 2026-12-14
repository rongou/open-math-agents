import OMAStatements.S_oeis_a379460
open PowerSeries

namespace OMA.P_oeis_a379460

open OMA.S_oeis_a379460

private abbrev PS := PowerSeries ℚ

private lemma isUnit_one_sub_X : IsUnit ((1 : PS) - X) := by
  rw [isUnit_iff_constantCoeff]
  simp

private lemma isUnit_one_add_X : IsUnit ((1 : PS) + X) := by
  rw [isUnit_iff_constantCoeff]
  simp

private noncomputable def uSub : PSˣ := isUnit_one_sub_X.unit
private noncomputable def uAdd : PSˣ := isUnit_one_add_X.unit

private noncomputable def invSub : PS := ↑(uSub⁻¹)
private noncomputable def invAdd : PS := ↑(uAdd⁻¹)

private lemma mul_invSub : (1 - X) * invSub = 1 := by
  have hv : (uSub : PS) = 1 - X := isUnit_one_sub_X.unit_spec
  rw [← hv, invSub, Units.mul_inv]

private lemma mul_invAdd : (1 + X) * invAdd = 1 := by
  have hv : (uAdd : PS) = 1 + X := isUnit_one_add_X.unit_spec
  rw [← hv, invAdd, Units.mul_inv]

private lemma constantCoeff_invSub : constantCoeff invSub = 1 := by
  have h := congrArg constantCoeff mul_invSub
  simpa using h

private lemma constantCoeff_invAdd : constantCoeff invAdd = 1 := by
  have h := congrArg constantCoeff mul_invAdd
  simpa using h

-- Derivation D(p) = ((1 + X) / (1 - X)) * p'
private noncomputable def s : PS := (1 + X) * invSub

private noncomputable def D (p : PS) : PS := s * derivative ℚ p

private lemma D_zero : D 0 = 0 := by simp [D]
private lemma D_one : D 1 = 0 := by simp [D]
private lemma D_add (p q : PS) : D (p + q) = D p + D q := by
  unfold D; rw [map_add, mul_add]
private lemma D_sub (p q : PS) : D (p - q) = D p - D q := by
  unfold D; rw [map_sub, mul_sub]
private lemma D_C_mul (c : ℚ) (p : PS) : D (C c * p) = C c * D p := by
  unfold D
  rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul]
  ring
private lemma D_mul (p q : PS) : D (p * q) = D p * q + p * D q := by
  unfold D
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private lemma D_sum {ι : Type*} (t : Finset ι) (F : ι → PS) :
    D (∑ i ∈ t, F i) = ∑ i ∈ t, D (F i) := by
  unfold D
  rw [map_sum, Finset.mul_sum]

-- Iterated derivation D^[m]
private noncomputable def Dpow : ℕ → PS → PS
  | 0, p => p
  | m + 1, p => D (Dpow m p)

private lemma Dpow_zero (p : PS) : Dpow 0 p = p := rfl
private lemma Dpow_succ (m : ℕ) (p : PS) : Dpow (m + 1) p = D (Dpow m p) := rfl

private lemma Dpow_add (m : ℕ) (p q : PS) : Dpow m (p + q) = Dpow m p + Dpow m q := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Dpow_succ, ih, D_add]

private lemma Dpow_sub (m : ℕ) (p q : PS) : Dpow m (p - q) = Dpow m p - Dpow m q := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Dpow_succ, ih, D_sub]

private lemma Dpow_one_succ (m : ℕ) : Dpow (m + 1) 1 = 0 := by
  induction m with
  | zero => exact D_one
  | succ m ih => rw [Dpow_succ, ih, D_zero]

private lemma Dpow_leibniz (m : ℕ) (p q : PS) :
    Dpow m (p * q) = ∑ j ∈ Finset.range (m + 1),
      C ((m.choose j : ℕ) : ℚ) * Dpow j p * Dpow (m - j) q := by
  induction m with
  | zero => simp [Dpow]
  | succ m ih =>
    rw [Dpow_succ, ih, D_sum]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        D (C ((m.choose j : ℕ) : ℚ) * Dpow j p * Dpow (m - j) q) =
          C ((m.choose j : ℕ) : ℚ) * Dpow (j + 1) p * Dpow (m - j) q +
          C ((m.choose j : ℕ) : ℚ) * Dpow j p * Dpow (m + 1 - j) q := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc, D_C_mul, D_mul]
      have hsub : m - j + 1 = m + 1 - j := by omega
      rw [← Dpow_succ, ← Dpow_succ, hsub]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.range (m + 1),
        C ((m.choose j : ℕ) : ℚ) * Dpow (j + 1) p * Dpow (m - j) q) =
        ∑ j ∈ Finset.range (m + 2),
          (if j = 0 then 0
           else C ((m.choose (j - 1) : ℕ) : ℚ) * Dpow j p * Dpow (m + 1 - j) q) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have h2 : (∑ j ∈ Finset.range (m + 1),
        C ((m.choose j : ℕ) : ℚ) * Dpow j p * Dpow (m + 1 - j) q) =
        ∑ j ∈ Finset.range (m + 2),
          (if j = m + 1 then 0
           else C ((m.choose j : ℕ) : ℚ) * Dpow j p * Dpow (m + 1 - j) q) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≠ m + 1 := by have := Finset.mem_range.mp hj; omega
      rw [if_neg hjm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases j with _ | j
    · simp
    · by_cases hjm : j = m
      · subst hjm
        simp
      · have hne : j + 1 ≠ m + 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hne]
        rw [Nat.choose_succ_succ]
        push_cast
        rw [map_add]
        ring

-- Sequence g_m = D^[m](X) and f_n = (1 + X)^(-1) * g_(n+1)
private noncomputable def g (m : ℕ) : PS := Dpow m X

private lemma g_zero : g 0 = X := rfl
private lemma g_succ (m : ℕ) : g (m + 1) = D (g m) := rfl
private lemma g_one : g 1 = s := by simp [g, Dpow, D]

private lemma Dpow_g (m k : ℕ) : Dpow m (g k) = g (k + m) := by
  induction m with
  | zero => simp [Dpow]
  | succ m ih => rw [Dpow_succ, ih, ← g_succ, Nat.add_assoc]

private lemma one_sub_g0_mul_g1 : (1 - g 0) * g 1 = 1 + g 0 := by
  rw [g_zero, g_one, s]
  calc (1 - X) * ((1 + X) * invSub)
      = (1 + X) * ((1 - X) * invSub) := by ring
    _ = 1 + X := by rw [mul_invSub, mul_one]

private lemma constantCoeff_g (m : ℕ) :
    constantCoeff (g m) = (a m : ℚ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [g_zero, a]
    | 1 =>
      rw [g_one, s, map_mul, constantCoeff_invSub]
      simp [a]
    | n + 2 =>
      have hrel := congrArg (Dpow (n + 1)) one_sub_g0_mul_g1
      rw [Dpow_leibniz, Dpow_add, Dpow_one_succ, zero_add, Dpow_g, zero_add] at hrel
      rw [Finset.sum_range_succ'] at hrel
      have hcc := congrArg constantCoeff hrel
      simp only [map_add, map_sum, map_mul, constantCoeff_C, Dpow_zero,
        Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Dpow_g] at hcc
      have h0 : constantCoeff (1 - g 0) = 1 := by simp [g_zero]
      rw [h0, one_mul] at hcc
      have hterms : ∀ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : ℚ) *
            constantCoeff (Dpow (k + 1) (1 - g 0)) *
            constantCoeff (g (1 + (n + 1 - (k + 1)))) =
          -(((n + 1).choose (k + 1) : ℚ) * (a (k + 1) : ℚ) * (a (n + 1 - k) : ℚ)) := by
        intro k hk
        have hkn : k < n + 1 := Finset.mem_range.mp hk
        rw [Dpow_sub, Dpow_one_succ, zero_sub, Dpow_g, zero_add, map_neg]
        have hidx : 1 + (n + 1 - (k + 1)) = n + 1 - k := by omega
        rw [hidx, ih (k + 1) (by omega), ih (n + 1 - k) (by omega)]
        ring
      rw [Finset.sum_congr rfl hterms, Finset.sum_neg_distrib] at hcc
      rw [ih (n + 1) (by omega)] at hcc
      have hfin : (∑ k : Fin (n + 1),
          ((n + 1).choose (k.val + 1) : ℚ) * (a (k.val + 1) : ℚ) * (a (n + 1 - k.val) : ℚ)) =
          ∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose (k + 1) : ℚ) * (a (k + 1) : ℚ) * (a (n + 1 - k) : ℚ) :=
        Fin.sum_univ_eq_sum_range (fun k =>
          ((n + 1).choose (k + 1) : ℚ) * (a (k + 1) : ℚ) * (a (n + 1 - k) : ℚ)) (n + 1)
      have ha : (a (n + 2) : ℚ) = (a (n + 1) : ℚ) +
          ∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose (k + 1) : ℚ) * (a (k + 1) : ℚ) * (a (n + 1 - k) : ℚ) := by
        rw [← hfin]
        simp only [a]
        push_cast
        rfl
      have h12 : 1 + (n + 1) = n + 2 := by omega
      rw [h12] at hcc
      linarith

-- Row generating functions f_n = (1 + X)^(-1) * g_(n+1)
private noncomputable def f (n : ℕ) : PS := invAdd * g (n + 1)

private lemma one_sub_X_mul_f0 : (1 - X) * f 0 = 1 := by
  rw [f, g_one, s]
  calc (1 - X) * (invAdd * ((1 + X) * invSub))
      = ((1 + X) * invAdd) * ((1 - X) * invSub) := by ring
    _ = 1 := by rw [mul_invAdd, mul_invSub, one_mul]

private lemma one_sub_X_mul_f_succ (n : ℕ) :
    (1 - X) * f (n + 1) = derivative ℚ ((1 + X) * f n) := by
  have h1 : (1 + X) * f n = g (n + 1) := by
    rw [f, ← mul_assoc, mul_invAdd, one_mul]
  rw [h1, f, g_succ, D, s]
  calc (1 - X) * (invAdd * ((1 + X) * invSub * derivative ℚ (g (n + 1))))
      = ((1 + X) * invAdd) * ((1 - X) * invSub) *
          derivative ℚ (g (n + 1)) := by ring
    _ = derivative ℚ (g (n + 1)) := by rw [mul_invAdd, mul_invSub, one_mul, one_mul]

private lemma coeff_zero_X_mul (p : PS) : coeff 0 (X * p) = 0 := by
  simp [coeff_zero_eq_constantCoeff]

private lemma coeff_f (n k : ℕ) : coeff k (f n) = (A379460 n k : ℚ) := by
  induction n generalizing k with
  | zero =>
    induction k with
    | zero =>
      have h := congrArg (coeff 0) one_sub_X_mul_f0
      rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_one] at h
      simpa [A379460] using h
    | succ k ih =>
      have h := congrArg (coeff (k + 1)) one_sub_X_mul_f0
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_one] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      simp only [A379460, Nat.cast_one] at ih ⊢
      linarith
  | succ n ihn =>
    induction k with
    | zero =>
      have h := congrArg (coeff 0) (one_sub_X_mul_f_succ n)
      rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_derivative,
        add_mul, one_mul, map_add, coeff_succ_X_mul] at h
      rw [ihn 1, ihn 0] at h
      simp only [A379460]
      push_cast at h ⊢
      linarith
    | succ k ihk =>
      have h := congrArg (coeff (k + 1)) (one_sub_X_mul_f_succ n)
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_derivative,
        add_mul, one_mul, map_add, coeff_succ_X_mul] at h
      rw [ihk, ihn (k + 2), ihn (k + 1)] at h
      simp only [A379460]
      push_cast at h ⊢
      linarith

lemma main_proof : ∀ n : ℕ, A379460 n 0 = a (n + 1) := by
  intro n
  have hq : (A379460 n 0 : ℚ) = (a (n + 1) : ℚ) := by
    rw [← coeff_f n 0, coeff_zero_eq_constantCoeff, f, map_mul,
      constantCoeff_invAdd, one_mul, constantCoeff_g]
  exact_mod_cast hq

end OMA.P_oeis_a379460

theorem OMA.solution : type_of% @OMA.S_oeis_a379460.main :=
  OMA.P_oeis_a379460.main_proof
