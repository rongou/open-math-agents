import OMAReductions.R_oeis_a181199_R1
import Mathlib


open Polynomial

namespace OMA181199

/-! ### Part A: 1D formal polynomial calculus on Q[X] -/

noncomputable def pint0 (p : ℚ[X]) : ℚ[X] :=
  p.sum fun k c => C (c / ((k : ℚ) + 1)) * X ^ (k + 1)

noncomputable def pint1 (p : ℚ[X]) : ℚ[X] :=
  C ((pint0 p).eval 1) - pint0 p

noncomputable def pint01 (p : ℚ[X]) : ℚ :=
  (pint0 p).eval 1

noncomputable def prefl (p : ℚ[X]) : ℚ[X] :=
  p.comp (1 - X)

lemma pint0_zero : pint0 0 = 0 := by
  simp [pint0]

lemma pint0_add (p q : ℚ[X]) : pint0 (p + q) = pint0 p + pint0 q := by
  unfold pint0
  rw [Polynomial.sum_add_index]
  · intro k; simp
  · intro k a b; simp [add_div, map_add, add_mul]

lemma pint0_sub (p q : ℚ[X]) : pint0 (p - q) = pint0 p - pint0 q := by
  have h := pint0_add (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma pint0_neg (p : ℚ[X]) : pint0 (-p) = -pint0 p := by
  have h := pint0_add p (-p)
  rw [add_neg_cancel, pint0_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma pint0_C_mul (c : ℚ) (p : ℚ[X]) : pint0 (C c * p) = C c * pint0 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, pint0_add, hp, hq, pint0_add, mul_add]
  | monomial n a =>
    unfold pint0
    rw [C_mul_monomial]
    by_cases hca : c * a = 0
    · rw [hca, map_zero, Polynomial.sum_zero_index]
      by_cases ha : a = 0
      · simp [ha]
      · have hc : c = 0 := (mul_eq_zero.mp hca).resolve_right ha
        simp [hc]
    · have ha : a ≠ 0 := right_ne_zero_of_mul hca
      rw [Polynomial.sum_monomial_index _ _ (by simp),
          Polynomial.sum_monomial_index _ _ (by simp)]
      simp only [mul_div_assoc, map_mul, mul_assoc]

lemma pint0_smul (c : ℚ) (p : ℚ[X]) : pint0 (c • p) = c • pint0 p := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, pint0_C_mul]

lemma pint0_monomial (n : ℕ) (a : ℚ) :
    pint0 (monomial n a) = C (a / ((n : ℚ) + 1)) * X ^ (n + 1) := by
  unfold pint0
  rw [Polynomial.sum_monomial_index]
  simp

lemma pint0_eval_zero (p : ℚ[X]) : (pint0 p).eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [pint0_add, eval_add, hp, hq, add_zero]
  | monomial n a => rw [pint0_monomial]; simp

lemma derivative_pint0 (p : ℚ[X]) : (pint0 p).derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [pint0_add, derivative_add, hp, hq]
  | monomial n a =>
    rw [pint0_monomial, derivative_C_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, ← map_mul]
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hmul : a / ((n : ℚ) + 1) * ((n + 1 : ℕ) : ℚ) = a := by
      push_cast; field_simp
    rw [hmul, C_mul_X_pow_eq_monomial]

lemma eq_of_derivative_eq_of_eval_eq (p q : ℚ[X]) (x : ℚ)
    (hd : p.derivative = q.derivative) (he : p.eval x = q.eval x) : p = q := by
  have hd0 : (p - q).derivative = 0 := by rw [derivative_sub, hd, sub_self]
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd0)
  have he0 : (p - q).eval x = 0 := by rw [eval_sub, he, sub_self]
  rw [hconst, eval_C] at he0
  rw [he0, map_zero] at hconst
  exact sub_eq_zero.mp hconst

lemma pint0_derivative (p : ℚ[X]) : pint0 p.derivative = p - C (p.eval 0) := by
  apply eq_of_derivative_eq_of_eval_eq _ _ 0
  · rw [derivative_pint0, derivative_sub, derivative_C, sub_zero]
  · rw [pint0_eval_zero, eval_sub, eval_C, sub_self]

lemma pint1_zero : pint1 0 = 0 := by
  simp [pint1, pint0_zero]

lemma pint1_add (p q : ℚ[X]) : pint1 (p + q) = pint1 p + pint1 q := by
  simp only [pint1, pint0_add, eval_add, map_add]; ring

lemma pint1_sub (p q : ℚ[X]) : pint1 (p - q) = pint1 p - pint1 q := by
  simp only [pint1, pint0_sub, eval_sub, map_sub]; ring

lemma pint1_C_mul (c : ℚ) (p : ℚ[X]) : pint1 (C c * p) = C c * pint1 p := by
  simp only [pint1, pint0_C_mul, eval_mul, eval_C, map_mul]; ring

lemma pint1_smul (c : ℚ) (p : ℚ[X]) : pint1 (c • p) = c • pint1 p := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, pint1_C_mul]

lemma pint1_eval_one (p : ℚ[X]) : (pint1 p).eval 1 = 0 := by
  simp [pint1]

lemma pint1_eval_zero (p : ℚ[X]) : (pint1 p).eval 0 = pint01 p := by
  simp [pint1, pint01, pint0_eval_zero]

lemma derivative_pint1 (p : ℚ[X]) : (pint1 p).derivative = -p := by
  rw [pint1, derivative_sub, derivative_C, zero_sub, derivative_pint0]

lemma pint01_add (p q : ℚ[X]) : pint01 (p + q) = pint01 p + pint01 q := by
  simp [pint01, pint0_add]

lemma pint01_sub (p q : ℚ[X]) : pint01 (p - q) = pint01 p - pint01 q := by
  simp [pint01, pint0_sub]

lemma pint01_neg (p : ℚ[X]) : pint01 (-p) = -pint01 p := by
  simp [pint01, pint0_neg]

lemma pint01_C_mul (c : ℚ) (p : ℚ[X]) : pint01 (C c * p) = c * pint01 p := by
  simp [pint01, pint0_C_mul]

lemma pint01_smul (c : ℚ) (p : ℚ[X]) : pint01 (c • p) = c * pint01 p := by
  simp [pint01, pint0_smul]

lemma pint01_derivative (p : ℚ[X]) : pint01 p.derivative = p.eval 1 - p.eval 0 := by
  simp [pint01, pint0_derivative]

lemma pint01_ibp (p q : ℚ[X]) :
    pint01 (p.derivative * q) + pint01 (p * q.derivative) =
      p.eval 1 * q.eval 1 - p.eval 0 * q.eval 0 := by
  rw [← pint01_add, ← derivative_mul, pint01_derivative, eval_mul, eval_mul]

lemma pint01_pint0_mul (p q : ℚ[X]) : pint01 (pint0 p * q) = pint01 (p * pint1 q) := by
  have h := pint01_ibp (pint0 p) (pint1 q)
  rw [derivative_pint0, derivative_pint1, pint0_eval_zero, pint1_eval_one] at h
  simp only [mul_zero, zero_mul, sub_self, mul_neg, pint01_neg] at h
  linarith

lemma prefl_eval (p : ℚ[X]) (x : ℚ) : (prefl p).eval x = p.eval (1 - x) := by
  simp [prefl, eval_comp]

lemma prefl_prefl (p : ℚ[X]) : prefl (prefl p) = p := by
  simp [prefl, Polynomial.comp_assoc]

lemma prefl_mul (p q : ℚ[X]) : prefl (p * q) = prefl p * prefl q := by
  simp [prefl]

lemma derivative_prefl (p : ℚ[X]) : (prefl p).derivative = -prefl p.derivative := by
  rw [prefl, Polynomial.derivative_comp, derivative_sub, derivative_one, derivative_X]
  simp [prefl]

lemma prefl_pint0 (p : ℚ[X]) : prefl (pint0 p) = pint1 (prefl p) := by
  apply eq_of_derivative_eq_of_eval_eq _ _ 1
  · rw [derivative_prefl, derivative_pint0, derivative_pint1]
  · rw [prefl_eval, sub_self, pint0_eval_zero, pint1_eval_one]

lemma prefl_pint1 (p : ℚ[X]) : prefl (pint1 p) = pint0 (prefl p) := by
  have h := congrArg prefl (prefl_pint0 (prefl p))
  simpa only [prefl_prefl] using h.symm

lemma pint01_prefl (p : ℚ[X]) : pint01 (prefl p) = pint01 p := by
  have h := congrArg (fun q => q.eval 0) (prefl_pint0 p)
  rw [prefl_eval, sub_zero, pint1_eval_zero] at h
  exact h.symm

/-! ### Iterated kernel operators Km, KmT and base monomials -/

noncomputable def Km : ℕ → ℚ[X] → ℚ[X]
  | 0, p => pint0 p
  | m + 1, p => pint0 (Km m p)

noncomputable def KmT : ℕ → ℚ[X] → ℚ[X]
  | 0, p => pint1 p
  | m + 1, p => pint1 (KmT m p)

noncomputable def mono0 (m : ℕ) : ℚ[X] := C (1 / (m.factorial : ℚ)) * X ^ m
noncomputable def mono1 (m : ℕ) : ℚ[X] := C (1 / (m.factorial : ℚ)) * (1 - X) ^ m

lemma Km_zero (p : ℚ[X]) : Km 0 p = pint0 p := rfl
lemma Km_succ (m : ℕ) (p : ℚ[X]) : Km (m + 1) p = pint0 (Km m p) := rfl
lemma Km_succ_in (m : ℕ) (p : ℚ[X]) : Km (m + 1) p = Km m (pint0 p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Km_succ, ih, ← Km_succ]

lemma KmT_zero (p : ℚ[X]) : KmT 0 p = pint1 p := rfl
lemma KmT_succ (m : ℕ) (p : ℚ[X]) : KmT (m + 1) p = pint1 (KmT m p) := rfl
lemma KmT_succ_in (m : ℕ) (p : ℚ[X]) : KmT (m + 1) p = KmT m (pint1 p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [KmT_succ, ih, ← KmT_succ]

lemma Km_add (m : ℕ) (p q : ℚ[X]) : Km m (p + q) = Km m p + Km m q := by
  induction m with
  | zero => exact pint0_add p q
  | succ m ih => rw [Km_succ, ih, pint0_add, ← Km_succ, ← Km_succ]

lemma Km_sub (m : ℕ) (p q : ℚ[X]) : Km m (p - q) = Km m p - Km m q := by
  induction m with
  | zero => exact pint0_sub p q
  | succ m ih => rw [Km_succ, ih, pint0_sub, ← Km_succ, ← Km_succ]

lemma Km_smul (m : ℕ) (c : ℚ) (p : ℚ[X]) : Km m (c • p) = c • Km m p := by
  induction m with
  | zero => exact pint0_smul c p
  | succ m ih => rw [Km_succ, ih, pint0_smul, ← Km_succ]

lemma KmT_add (m : ℕ) (p q : ℚ[X]) : KmT m (p + q) = KmT m p + KmT m q := by
  induction m with
  | zero => exact pint1_add p q
  | succ m ih => rw [KmT_succ, ih, pint1_add, ← KmT_succ, ← KmT_succ]

lemma KmT_sub (m : ℕ) (p q : ℚ[X]) : KmT m (p - q) = KmT m p - KmT m q := by
  induction m with
  | zero => exact pint1_sub p q
  | succ m ih => rw [KmT_succ, ih, pint1_sub, ← KmT_succ, ← KmT_succ]

lemma KmT_smul (m : ℕ) (c : ℚ) (p : ℚ[X]) : KmT m (c • p) = c • KmT m p := by
  induction m with
  | zero => exact pint1_smul c p
  | succ m ih => rw [KmT_succ, ih, pint1_smul, ← KmT_succ]

lemma Km_eval_zero (m : ℕ) (p : ℚ[X]) : (Km m p).eval 0 = 0 := by
  cases m with
  | zero => exact pint0_eval_zero p
  | succ m => rw [Km_succ]; exact pint0_eval_zero _

lemma KmT_eval_one (m : ℕ) (p : ℚ[X]) : (KmT m p).eval 1 = 0 := by
  cases m with
  | zero => exact pint1_eval_one p
  | succ m => rw [KmT_succ]; exact pint1_eval_one _

lemma derivative_Km_succ (m : ℕ) (p : ℚ[X]) : (Km (m + 1) p).derivative = Km m p := by
  rw [Km_succ, derivative_pint0]

lemma derivative_KmT_succ (m : ℕ) (p : ℚ[X]) : (KmT (m + 1) p).derivative = -KmT m p := by
  rw [KmT_succ, derivative_pint1]

lemma prefl_Km (m : ℕ) (p : ℚ[X]) : prefl (Km m p) = KmT m (prefl p) := by
  induction m with
  | zero => exact prefl_pint0 p
  | succ m ih => rw [Km_succ, prefl_pint0, ih, ← KmT_succ]

lemma prefl_KmT (m : ℕ) (p : ℚ[X]) : prefl (KmT m p) = Km m (prefl p) := by
  induction m with
  | zero => exact prefl_pint1 p
  | succ m ih => rw [KmT_succ, prefl_pint1, ih, ← Km_succ]

lemma prefl_mono0 (m : ℕ) : prefl (mono0 m) = mono1 m := by
  simp [prefl, mono0, mono1]

lemma prefl_mono1 (m : ℕ) : prefl (mono1 m) = mono0 m := by
  have h := congrArg prefl (prefl_mono0 m)
  simpa only [prefl_prefl] using h.symm

lemma pint01_Km_mul (m : ℕ) (p q : ℚ[X]) : pint01 (Km m p * q) = pint01 (p * KmT m q) := by
  induction m generalizing p q with
  | zero => exact pint01_pint0_mul p q
  | succ m ih => rw [Km_succ, pint01_pint0_mul, ih, ← KmT_succ_in]

lemma pint0_mono0 (m : ℕ) : pint0 (mono0 m) = mono0 (m + 1) := by
  rw [mono0, C_mul_X_pow_eq_monomial, pint0_monomial, mono0]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma pint1_mono1 (m : ℕ) : pint1 (mono1 m) = mono1 (m + 1) := by
  have h := congrArg prefl (pint0_mono0 m)
  rw [prefl_pint0, prefl_mono0, prefl_mono0] at h
  exact h

lemma Km_one (m : ℕ) : Km m 1 = mono0 (m + 1) := by
  induction m with
  | zero =>
    have h := pint0_mono0 0
    simpa [Km_zero, mono0] using h
  | succ m ih =>
    rw [Km_succ, ih, pint0_mono0]

lemma KmT_one (m : ℕ) : KmT m 1 = mono1 (m + 1) := by
  induction m with
  | zero =>
    have h := pint1_mono1 0
    simpa [KmT_zero, mono1] using h
  | succ m ih =>
    rw [KmT_succ, ih, pint1_mono1]

lemma derivative_mono0_succ (m : ℕ) : (mono0 (m + 1)).derivative = mono0 m := by
  rw [← pint0_mono0, derivative_pint0]

lemma derivative_mono1_succ (m : ℕ) : (mono1 (m + 1)).derivative = -mono1 m := by
  rw [← pint1_mono1, derivative_pint1]

lemma mono0_eval_zero_succ (m : ℕ) : (mono0 (m + 1)).eval 0 = 0 := by
  simp [mono0]

lemma mono0_eval_one (m : ℕ) : (mono0 m).eval 1 = 1 / (m.factorial : ℚ) := by
  simp [mono0]

lemma mono1_eval_one_succ (m : ℕ) : (mono1 (m + 1)).eval 1 = 0 := by
  simp [mono1]

lemma mono1_eval_zero (m : ℕ) : (mono1 m).eval 0 = 1 / (m.factorial : ℚ) := by
  simp [mono1]

lemma Km_eval_one (m : ℕ) (p : ℚ[X]) : (Km m p).eval 1 = pint01 (p * mono1 m) := by
  cases m with
  | zero => simp [Km_zero, pint01, mono1]
  | succ m =>
    rw [Km_succ]
    change pint01 (Km m p) = _
    rw [← mul_one (Km m p), pint01_Km_mul, KmT_one]

lemma KmT_eval_zero (m : ℕ) (p : ℚ[X]) : (KmT m p).eval 0 = pint01 (p * mono0 m) := by
  have h := Km_eval_one m (prefl p)
  rw [← prefl_KmT, prefl_eval, sub_self, ← pint01_prefl, prefl_mul, prefl_prefl, prefl_mono1] at h
  exact h

/-! ### Commutator of X with Km and KmT (Euler scaling engine) -/

lemma X_mul_pint0 (p : ℚ[X]) : X * pint0 p - pint0 (X * p) = pint0 (pint0 p) := by
  apply eq_of_derivative_eq_of_eval_eq _ _ 0
  · rw [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_pint0,
        derivative_pint0, derivative_pint0]
    ring
  · simp [pint0_eval_zero]

lemma X_mul_Km (m : ℕ) (p : ℚ[X]) :
    X * Km m p - Km m (X * p) = ((m : ℚ) + 1) • Km (m + 1) p := by
  induction m with
  | zero =>
    simpa [Km_zero, Km_succ] using X_mul_pint0 p
  | succ m ih =>
    apply eq_of_derivative_eq_of_eval_eq _ _ 0
    · rw [derivative_sub, derivative_mul, derivative_X, one_mul,
          derivative_Km_succ, derivative_Km_succ, derivative_smul, derivative_Km_succ]
      have h : Km (m + 1) p + (X * Km m p - Km m (X * p)) =
          Km (m + 1) p + ((m : ℚ) + 1) • Km (m + 1) p := by rw [ih]
      calc Km (m + 1) p + X * Km m p - Km m (X * p)
          = Km (m + 1) p + (X * Km m p - Km m (X * p)) := by ring
        _ = (1 : ℚ) • Km (m + 1) p + ((m : ℚ) + 1) • Km (m + 1) p := by rw [one_smul, ih]
        _ = (((m + 1 : ℕ) : ℚ) + 1) • Km (m + 1) p := by
            rw [← add_smul]; congr 1; push_cast; ring
    · simp [Km_eval_zero]

lemma prefl_sub (p q : ℚ[X]) : prefl (p - q) = prefl p - prefl q := by
  simp [prefl]

lemma prefl_smul (c : ℚ) (p : ℚ[X]) : prefl (c • p) = c • prefl p := by
  simp [prefl]

lemma KmT_X_mul (m : ℕ) (p : ℚ[X]) :
    KmT m (X * p) - X * KmT m p = ((m : ℚ) + 1) • KmT (m + 1) p := by
  have h := congrArg prefl (X_mul_Km m (prefl p))
  rw [prefl_sub, prefl_mul, prefl_Km, prefl_prefl, prefl_Km, prefl_mul, prefl_prefl,
      prefl_smul, prefl_Km, prefl_prefl] at h
  have hX : prefl X = 1 - X := by simp [prefl]
  have hsub : (1 - X) * p = p - X * p := by ring
  rw [hX, hsub, KmT_sub] at h
  have hlhs : (1 - X) * KmT m p - (KmT m p - KmT m (X * p)) = KmT m (X * p) - X * KmT m p := by
    ring
  rw [hlhs] at h
  exact h

lemma X_mul_mono1 (a : ℕ) : X * mono1 a = mono1 a - ((a : ℚ) + 1) • mono1 (a + 1) := by
  rw [mono1, mono1, Polynomial.smul_eq_C_mul]
  have hne : ((a.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hfac : ((a + 1).factorial : ℚ) = ((a : ℚ) + 1) * (a.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, pow_succ]
  have h1 : C ((a : ℚ) + 1) * (C (1 / (((a : ℚ) + 1) * (a.factorial : ℚ))) * ((1 - X) ^ a * (1 - X))) =
      C (1 / (a.factorial : ℚ)) * ((1 - X) ^ a * (1 - X)) := by
    rw [← mul_assoc, ← map_mul]
    congr 2
    have hpos : ((a : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  rw [h1]
  ring

/-! ### Anchored alternating path integrals J1..J5 -/

noncomputable def J1 (a : ℕ) : ℚ := 1 / (a.factorial : ℚ)
noncomputable def J2 (a b : ℕ) : ℚ := (Km b (mono1 a)).eval 1
noncomputable def J3 (a b c : ℕ) : ℚ := (KmT c (Km b (mono1 a))).eval 0
noncomputable def J4 (a b c d : ℕ) : ℚ := (Km d (KmT c (Km b (mono1 a)))).eval 1
noncomputable def J5 (a b c d e : ℕ) : ℚ := (KmT e (Km d (KmT c (Km b (mono1 a))))).eval 0

lemma J2_eq_formula (a b : ℕ) :
    J2 a b = 1 / ((a.factorial : ℚ) * (b.factorial : ℚ) * ((a : ℚ) + (b : ℚ) + 1)) := by
  rw [J2, Km_eval_one, ← pint01_prefl, prefl_mul, prefl_mono1, prefl_mono1, mono0, mono0]
  have hmul : (C (1 / (a.factorial : ℚ)) * X ^ a) * (C (1 / (b.factorial : ℚ)) * X ^ b) =
      monomial (a + b) (1 / ((a.factorial : ℚ) * (b.factorial : ℚ))) := by
    rw [← C_mul_X_pow_eq_monomial, pow_add]
    have hc : C (1 / (a.factorial : ℚ)) * C (1 / (b.factorial : ℚ)) =
        C (1 / ((a.factorial : ℚ) * (b.factorial : ℚ))) := by
      rw [← map_mul]; congr 1; ring
    calc C (1 / (a.factorial : ℚ)) * X ^ a * (C (1 / (b.factorial : ℚ)) * X ^ b)
        = (C (1 / (a.factorial : ℚ)) * C (1 / (b.factorial : ℚ))) * (X ^ a * X ^ b) := by ring
      _ = C (1 / ((a.factorial : ℚ) * (b.factorial : ℚ))) * (X ^ a * X ^ b) := by rw [hc]
  rw [hmul, pint01, pint0_monomial]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  push_cast
  have h1 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have h2 : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have h3 : ((a : ℚ) + (b : ℚ) + 1) ≠ 0 := by positivity
  field_simp

lemma J2_symm (a b : ℕ) : J2 a b = J2 b a := by
  rw [J2_eq_formula, J2_eq_formula]; ring

lemma KmT_mono0_eval_zero (b c : ℕ) : (KmT b (mono0 c)).eval 0 = J2 b c := by
  have h := congrArg (fun p => p.eval 0) (prefl_Km b (mono1 c))
  rw [prefl_eval, sub_zero, prefl_mono1] at h
  rw [← h, J2_symm]
  rfl

lemma KmT_Km_mono1_eval_zero (a b c : ℕ) : (KmT c (Km b (mono1 a))).eval 0 = J3 a b c := rfl

lemma J3_symm (a b c : ℕ) : J3 a b c = J3 c b a := by
  rw [J3, KmT_eval_zero, pint01_Km_mul, ← pint01_prefl, prefl_mul, prefl_mono1, prefl_KmT,
      prefl_mono0, mul_comm, ← KmT_eval_zero, J3]

lemma Km_KmT_mono0_eval_one (a b c : ℕ) : (Km a (KmT b (mono0 c))).eval 1 = J3 a b c := by
  have h := congrArg (fun p => p.eval 0) (prefl_Km a (KmT b (mono0 c)))
  rw [prefl_eval, sub_zero, prefl_KmT, prefl_mono0] at h
  rw [h]
  exact J3_symm c b a

lemma pint01_KmT_mul (m : ℕ) (p q : ℚ[X]) : pint01 (KmT m p * q) = pint01 (p * Km m q) := by
  rw [mul_comm, ← pint01_Km_mul, mul_comm]

lemma J4_symm (a b c d : ℕ) : J4 a b c d = J4 d c b a := by
  rw [J4, Km_eval_one, pint01_KmT_mul, pint01_Km_mul, mul_comm, ← Km_eval_one, J4]

lemma J5_symm (a b c d e : ℕ) : J5 a b c d e = J5 e d c b a := by
  rw [J5, KmT_eval_zero, pint01_Km_mul, pint01_KmT_mul, pint01_Km_mul,
      ← pint01_prefl, prefl_mul, prefl_mono1, prefl_KmT, prefl_Km, prefl_KmT, prefl_mono0,
      mul_comm, ← KmT_eval_zero, J5]

/-! ### IBP identities for J3, J4, J5 -/

lemma J3_ibp0 (a b c : ℕ) : J3 (a + 1) b c + J3 a (b + 1) c = J1 (a + 1) * J2 (b + 1) c := by
  have h := pint01_ibp (mono1 (a + 1)) (KmT (b + 1) (mono0 c))
  rw [derivative_mono1_succ, derivative_KmT_succ, mono1_eval_one_succ, KmT_eval_one,
      mono1_eval_zero, KmT_mono0_eval_zero] at h
  simp only [neg_mul, mul_neg, pint01_neg, mul_zero, zero_sub] at h
  have h1 : pint01 (mono1 a * KmT (b + 1) (mono0 c)) = J3 a (b + 1) c := by
    rw [← pint01_Km_mul, ← KmT_eval_zero, J3]
  have h2 : pint01 (mono1 (a + 1) * KmT b (mono0 c)) = J3 (a + 1) b c := by
    rw [← pint01_Km_mul, ← KmT_eval_zero, J3]
  rw [h1, h2] at h
  unfold J1
  linarith

lemma J3_ibp1 (a b c : ℕ) : J3 a (b + 1) c + J3 a b (c + 1) = J2 a (b + 1) * J1 (c + 1) := by
  have h := J3_ibp0 c b a
  rw [J3_symm (c + 1) b a, J3_symm c (b + 1) a, J2_symm (b + 1) a, mul_comm] at h
  linarith

lemma J4_ibp0 (a b c d : ℕ) :
    J4 (a + 1) b c d + J4 a (b + 1) c d = J1 (a + 1) * J3 (b + 1) c d := by
  have h := pint01_ibp (mono1 (a + 1)) (KmT (b + 1) (Km c (mono1 d)))
  rw [derivative_mono1_succ, derivative_KmT_succ, mono1_eval_one_succ, KmT_eval_one,
      mono1_eval_zero] at h
  simp only [neg_mul, mul_neg, pint01_neg, mul_zero, zero_sub] at h
  have h0 : (KmT (b + 1) (Km c (mono1 d))).eval 0 = J3 (b + 1) c d := by
    rw [KmT_Km_mono1_eval_zero, J3_symm]
  have h1 : pint01 (mono1 a * KmT (b + 1) (Km c (mono1 d))) = J4 a (b + 1) c d := by
    rw [← pint01_Km_mul, ← pint01_KmT_mul, ← Km_eval_one, J4]
  have h2 : pint01 (mono1 (a + 1) * KmT b (Km c (mono1 d))) = J4 (a + 1) b c d := by
    rw [← pint01_Km_mul, ← pint01_KmT_mul, ← Km_eval_one, J4]
  rw [h0, h1, h2] at h
  unfold J1
  linarith

lemma J4_ibp1 (a b c d : ℕ) :
    J4 a (b + 1) c d + J4 a b (c + 1) d = J2 a (b + 1) * J2 (c + 1) d := by
  have h := pint01_ibp (Km (b + 1) (mono1 a)) (Km (c + 1) (mono1 d))
  rw [derivative_Km_succ, derivative_Km_succ, Km_eval_zero, Km_eval_zero] at h
  simp only [mul_zero, sub_zero] at h
  have h1 : pint01 (Km b (mono1 a) * Km (c + 1) (mono1 d)) = J4 a b (c + 1) d := by
    rw [← pint01_KmT_mul, ← Km_eval_one, J4]
  have h2 : pint01 (Km (b + 1) (mono1 a) * Km c (mono1 d)) = J4 a (b + 1) c d := by
    rw [← pint01_KmT_mul, ← Km_eval_one, J4]
  rw [h1, h2] at h
  have e1 : (Km (b + 1) (mono1 a)).eval 1 = J2 a (b + 1) := rfl
  have e2 : (Km (c + 1) (mono1 d)).eval 1 = J2 (c + 1) d := by rw [← J2, J2_symm]
  rw [e1, e2] at h
  linarith

lemma J4_ibp2 (a b c d : ℕ) :
    J4 a b (c + 1) d + J4 a b c (d + 1) = J3 a b (c + 1) * J1 (d + 1) := by
  have h := J4_ibp0 d c b a
  rw [J4_symm (d + 1) c b a, J4_symm d (c + 1) b a, J3_symm (c + 1) b a, mul_comm] at h
  linarith

lemma J5_ibp0 (a b c d e : ℕ) :
    J5 (a + 1) b c d e + J5 a (b + 1) c d e = J1 (a + 1) * J4 (b + 1) c d e := by
  have h := pint01_ibp (mono1 (a + 1)) (KmT (b + 1) (Km c (KmT d (mono0 e))))
  rw [derivative_mono1_succ, derivative_KmT_succ, mono1_eval_one_succ, KmT_eval_one,
      mono1_eval_zero] at h
  simp only [neg_mul, mul_neg, pint01_neg, mul_zero, zero_sub] at h
  have h0 : (KmT (b + 1) (Km c (KmT d (mono0 e)))).eval 0 = J4 (b + 1) c d e := by
    have hr := congrArg (fun p => p.eval 0) (prefl_Km (b + 1) (KmT c (Km d (mono1 e))))
    rw [prefl_eval, sub_zero, prefl_KmT, prefl_Km, prefl_mono1] at hr
    rw [← hr, ← J4, J4_symm]
  have h1 : pint01 (mono1 a * KmT (b + 1) (Km c (KmT d (mono0 e)))) = J5 a (b + 1) c d e := by
    rw [← pint01_Km_mul, ← pint01_KmT_mul, ← pint01_Km_mul, ← KmT_eval_zero, J5]
  have h2 : pint01 (mono1 (a + 1) * KmT b (Km c (KmT d (mono0 e)))) = J5 (a + 1) b c d e := by
    rw [← pint01_Km_mul, ← pint01_KmT_mul, ← pint01_Km_mul, ← KmT_eval_zero, J5]
  rw [h0, h1, h2] at h
  unfold J1
  linarith

lemma J5_ibp1 (a b c d e : ℕ) :
    J5 a (b + 1) c d e + J5 a b (c + 1) d e = J2 a (b + 1) * J3 (c + 1) d e := by
  have h := pint01_ibp (Km (b + 1) (mono1 a)) (Km (c + 1) (KmT d (mono0 e)))
  rw [derivative_Km_succ, derivative_Km_succ, Km_eval_zero, Km_eval_zero] at h
  simp only [mul_zero, sub_zero] at h
  have h1 : pint01 (Km b (mono1 a) * Km (c + 1) (KmT d (mono0 e))) = J5 a b (c + 1) d e := by
    rw [← pint01_KmT_mul, ← pint01_Km_mul, ← KmT_eval_zero, J5]
  have h2 : pint01 (Km (b + 1) (mono1 a) * Km c (KmT d (mono0 e))) = J5 a (b + 1) c d e := by
    rw [← pint01_KmT_mul, ← pint01_Km_mul, ← KmT_eval_zero, J5]
  rw [h1, h2, Km_KmT_mono0_eval_one] at h
  have e1 : (Km (b + 1) (mono1 a)).eval 1 = J2 a (b + 1) := rfl
  rw [e1] at h
  linarith

lemma J5_ibp2 (a b c d e : ℕ) :
    J5 a b (c + 1) d e + J5 a b c (d + 1) e = J3 a b (c + 1) * J2 (d + 1) e := by
  have h := J5_ibp1 e d c b a
  rw [J5_symm e (d + 1) c b a, J5_symm e d (c + 1) b a, J2_symm e (d + 1),
      J3_symm (c + 1) b a, mul_comm] at h
  linarith

lemma J5_ibp3 (a b c d e : ℕ) :
    J5 a b c (d + 1) e + J5 a b c d (e + 1) = J4 a b c (d + 1) * J1 (e + 1) := by
  have h := J5_ibp0 e d c b a
  rw [J5_symm (e + 1) d c b a, J5_symm e (d + 1) c b a, J4_symm (d + 1) c b a, mul_comm] at h
  linarith

/-! ### Euler identities for J3, J4, J5 -/

lemma Km_X_mul_eq (m : ℕ) (p : ℚ[X]) :
    Km m (X * p) = X * Km m p - ((m : ℚ) + 1) • Km (m + 1) p := by
  have h := X_mul_Km m p
  exact eq_sub_of_add_eq (by rw [← h]; ring)

lemma KmT_X_mul_eq (m : ℕ) (p : ℚ[X]) :
    KmT m (X * p) = X * KmT m p + ((m : ℚ) + 1) • KmT (m + 1) p := by
  have h := KmT_X_mul m p
  rw [add_comm]
  exact eq_add_of_sub_eq h

lemma J3_euler (a b c : ℕ) :
    ((a : ℚ) + 1) * J3 (a + 1) b c - ((b : ℚ) + 1) * J3 a (b + 1) c +
      ((c : ℚ) + 1) * J3 a b (c + 1) = J3 a b c := by
  have h1 : Km b (X * mono1 a) = Km b (mono1 a) - ((a : ℚ) + 1) • Km b (mono1 (a + 1)) := by
    rw [X_mul_mono1, Km_sub, Km_smul]
  rw [Km_X_mul_eq] at h1
  have h2 := congrArg (KmT c) h1
  rw [KmT_sub, KmT_smul, KmT_X_mul_eq, KmT_sub, KmT_smul] at h2
  have h3 := congrArg (fun p => p.eval 0) h2
  simp only [eval_sub, eval_add, eval_mul, eval_X, zero_mul, zero_add, eval_smul, smul_eq_mul] at h3
  unfold J3
  linarith

lemma J4_euler (a b c d : ℕ) :
    ((a : ℚ) + 1) * J4 (a + 1) b c d - ((b : ℚ) + 1) * J4 a (b + 1) c d +
      ((c : ℚ) + 1) * J4 a b (c + 1) d - ((d : ℚ) + 1) * J4 a b c (d + 1) = 0 := by
  have h1 : Km b (X * mono1 a) = Km b (mono1 a) - ((a : ℚ) + 1) • Km b (mono1 (a + 1)) := by
    rw [X_mul_mono1, Km_sub, Km_smul]
  rw [Km_X_mul_eq] at h1
  have h2 := congrArg (KmT c) h1
  rw [KmT_sub, KmT_smul, KmT_X_mul_eq, KmT_sub, KmT_smul] at h2
  have h3 := congrArg (Km d) h2
  rw [Km_sub, Km_add, Km_smul, Km_smul, Km_X_mul_eq, Km_sub, Km_smul] at h3
  have h4 := congrArg (fun p => p.eval 1) h3
  simp only [eval_sub, eval_add, eval_mul, eval_X, one_mul, eval_smul, smul_eq_mul] at h4
  unfold J4
  linarith

lemma J5_euler (a b c d e : ℕ) :
    ((a : ℚ) + 1) * J5 (a + 1) b c d e - ((b : ℚ) + 1) * J5 a (b + 1) c d e +
      ((c : ℚ) + 1) * J5 a b (c + 1) d e - ((d : ℚ) + 1) * J5 a b c (d + 1) e +
      ((e : ℚ) + 1) * J5 a b c d (e + 1) = J5 a b c d e := by
  have h1 : Km b (X * mono1 a) = Km b (mono1 a) - ((a : ℚ) + 1) • Km b (mono1 (a + 1)) := by
    rw [X_mul_mono1, Km_sub, Km_smul]
  rw [Km_X_mul_eq] at h1
  have h2 := congrArg (KmT c) h1
  rw [KmT_sub, KmT_smul, KmT_X_mul_eq, KmT_sub, KmT_smul] at h2
  have h3 := congrArg (Km d) h2
  rw [Km_sub, Km_add, Km_smul, Km_smul, Km_X_mul_eq, Km_sub, Km_smul] at h3
  have h4 := congrArg (KmT e) h3
  rw [KmT_sub, KmT_add, KmT_sub, KmT_smul, KmT_smul, KmT_smul, KmT_X_mul_eq,
      KmT_sub, KmT_smul] at h4
  have h5 := congrArg (fun p => p.eval 0) h4
  simp only [eval_sub, eval_add, eval_mul, eval_X, zero_mul, zero_add, eval_smul, smul_eq_mul] at h5
  unfold J5
  linarith

/-! ### Part C: Normalized U-functions and algebraic proofs of H1, H2, Koutschan -/

noncomputable def U1 (m a : ℕ) : ℚ := ((m + 2).factorial : ℚ) * J1 (m + a)
noncomputable def U2 (m a b : ℕ) : ℚ := ((m + 2).factorial : ℚ) ^ 2 * J2 (m + a) (m + b)
noncomputable def U3 (m a b c : ℕ) : ℚ := ((m + 2).factorial : ℚ) ^ 3 * J3 (m + a) (m + b) (m + c)
noncomputable def U4 (m a b c d : ℕ) : ℚ := ((m + 2).factorial : ℚ) ^ 4 * J4 (m + a) (m + b) (m + c) (m + d)
noncomputable def U5 (m a b c d e : ℕ) : ℚ := ((m + 2).factorial : ℚ) ^ 5 * J5 (m + a) (m + b) (m + c) (m + d) (m + e)

lemma U1_0 (m : ℕ) : U1 m 0 = ((m : ℚ) + 2) * ((m : ℚ) + 1) := by
  unfold U1 J1
  have h : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [Nat.add_zero]; rw [h]; field_simp

lemma U1_1 (m : ℕ) : U1 m 1 = (m : ℚ) + 2 := by
  unfold U1 J1
  have h : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h]; field_simp

lemma U1_2 (m : ℕ) : U1 m 2 = 1 := by
  unfold U1 J1
  have hne : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

lemma U1_3 (m : ℕ) : U1 m 3 = 1 / ((m : ℚ) + 3) := by
  unfold U1 J1
  have h : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m + 2).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : ((m : ℚ) + 3) ≠ 0 := by positivity
  rw [h]; field_simp

lemma U1_4 (m : ℕ) : U1 m 4 = 1 / (((m : ℚ) + 3) * ((m : ℚ) + 4)) := by
  unfold U1 J1
  have h : ((m + 4).factorial : ℚ) = ((m : ℚ) + 4) * (((m : ℚ) + 3) * ((m + 2).factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hne : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  have hp4 : ((m : ℚ) + 4) ≠ 0 := by positivity
  rw [h]; field_simp

lemma U2_eq (m a b : ℕ) :
    U2 m a b = U1 m a * U1 m b / (2 * (m : ℚ) + (a : ℚ) + (b : ℚ) + 1) := by
  unfold U2 U1 J1
  rw [J2_eq_formula]
  push_cast
  have h1 : ((m + a).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((m + b).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (2 * (m : ℚ) + (a : ℚ) + (b : ℚ) + 1) ≠ 0 := by positivity
  have h4 : (((m : ℚ) + (a : ℚ)) + ((m : ℚ) + (b : ℚ)) + 1) = 2 * (m : ℚ) + (a : ℚ) + (b : ℚ) + 1 := by ring
  rw [h4]; field_simp

lemma U3_symm (m a b c : ℕ) : U3 m a b c = U3 m c b a := by
  unfold U3; rw [J3_symm]

lemma U4_symm (m a b c d : ℕ) : U4 m a b c d = U4 m d c b a := by
  unfold U4; rw [J4_symm]

lemma U5_symm (m a b c d e : ℕ) : U5 m a b c d e = U5 m e d c b a := by
  unfold U5; rw [J5_symm]

lemma U3_ibp0 (m a b c : ℕ) : U3 m (a + 1) b c + U3 m a (b + 1) c = U1 m (a + 1) * U2 m (b + 1) c := by
  unfold U3 U2 U1
  have h := J3_ibp0 (m + a) (m + b) (m + c)
  have h1 : ((m + 2).factorial : ℚ) ^ 3 * (J3 (m + a + 1) (m + b) (m + c) + J3 (m + a) (m + b + 1) (m + c)) =
      ((m + 2).factorial : ℚ) ^ 3 * (J1 (m + a + 1) * J2 (m + b + 1) (m + c)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢
  linarith

lemma U3_ibp1 (m a b c : ℕ) : U3 m a (b + 1) c + U3 m a b (c + 1) = U2 m a (b + 1) * U1 m (c + 1) := by
  unfold U3 U2 U1
  have h := J3_ibp1 (m + a) (m + b) (m + c)
  have h1 : ((m + 2).factorial : ℚ) ^ 3 * (J3 (m + a) (m + b + 1) (m + c) + J3 (m + a) (m + b) (m + c + 1)) =
      ((m + 2).factorial : ℚ) ^ 3 * (J2 (m + a) (m + b + 1) * J1 (m + c + 1)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢
  linarith

lemma U3_euler (m a b c : ℕ) :
    ((m : ℚ) + a + 1) * U3 m (a + 1) b c - ((m : ℚ) + b + 1) * U3 m a (b + 1) c +
      ((m : ℚ) + c + 1) * U3 m a b (c + 1) = U3 m a b c := by
  unfold U3
  have h := J3_euler (m + a) (m + b) (m + c)
  have h1 : ((m + 2).factorial : ℚ) ^ 3 * ((((m + a : ℕ) : ℚ) + 1) * J3 (m + a + 1) (m + b) (m + c) -
      (((m + b : ℕ) : ℚ) + 1) * J3 (m + a) (m + b + 1) (m + c) +
      (((m + c : ℕ) : ℚ) + 1) * J3 (m + a) (m + b) (m + c + 1)) =
      ((m + 2).factorial : ℚ) ^ 3 * J3 (m + a) (m + b) (m + c) := by rw [h]
  push_cast at h1
  simp only [Nat.add_assoc] at h1 ⊢
  linarith

lemma U4_ibp0 (m a b c d : ℕ) : U4 m (a + 1) b c d + U4 m a (b + 1) c d = U1 m (a + 1) * U3 m (b + 1) c d := by
  unfold U4 U3 U1
  have h := J4_ibp0 (m + a) (m + b) (m + c) (m + d)
  have h1 : ((m + 2).factorial : ℚ) ^ 4 * (J4 (m + a + 1) (m + b) (m + c) (m + d) + J4 (m + a) (m + b + 1) (m + c) (m + d)) =
      ((m + 2).factorial : ℚ) ^ 4 * (J1 (m + a + 1) * J3 (m + b + 1) (m + c) (m + d)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U4_ibp1 (m a b c d : ℕ) : U4 m a (b + 1) c d + U4 m a b (c + 1) d = U2 m a (b + 1) * U2 m (c + 1) d := by
  unfold U4 U2
  have h := J4_ibp1 (m + a) (m + b) (m + c) (m + d)
  have h1 : ((m + 2).factorial : ℚ) ^ 4 * (J4 (m + a) (m + b + 1) (m + c) (m + d) + J4 (m + a) (m + b) (m + c + 1) (m + d)) =
      ((m + 2).factorial : ℚ) ^ 4 * (J2 (m + a) (m + b + 1) * J2 (m + c + 1) (m + d)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U4_ibp2 (m a b c d : ℕ) : U4 m a b (c + 1) d + U4 m a b c (d + 1) = U3 m a b (c + 1) * U1 m (d + 1) := by
  unfold U4 U3 U1
  have h := J4_ibp2 (m + a) (m + b) (m + c) (m + d)
  have h1 : ((m + 2).factorial : ℚ) ^ 4 * (J4 (m + a) (m + b) (m + c + 1) (m + d) + J4 (m + a) (m + b) (m + c) (m + d + 1)) =
      ((m + 2).factorial : ℚ) ^ 4 * (J3 (m + a) (m + b) (m + c + 1) * J1 (m + d + 1)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U4_euler (m a b c d : ℕ) :
    ((m : ℚ) + a + 1) * U4 m (a + 1) b c d - ((m : ℚ) + b + 1) * U4 m a (b + 1) c d +
      ((m : ℚ) + c + 1) * U4 m a b (c + 1) d - ((m : ℚ) + d + 1) * U4 m a b c (d + 1) = 0 := by
  unfold U4
  have h := J4_euler (m + a) (m + b) (m + c) (m + d)
  have h1 : ((m + 2).factorial : ℚ) ^ 4 * ((((m + a : ℕ) : ℚ) + 1) * J4 (m + a + 1) (m + b) (m + c) (m + d) -
      (((m + b : ℕ) : ℚ) + 1) * J4 (m + a) (m + b + 1) (m + c) (m + d) +
      (((m + c : ℕ) : ℚ) + 1) * J4 (m + a) (m + b) (m + c + 1) (m + d) -
      (((m + d : ℕ) : ℚ) + 1) * J4 (m + a) (m + b) (m + c) (m + d + 1)) = 0 := by rw [h, mul_zero]
  push_cast at h1; simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U5_ibp0 (m a b c d e : ℕ) :
    U5 m (a + 1) b c d e + U5 m a (b + 1) c d e = U1 m (a + 1) * U4 m (b + 1) c d e := by
  unfold U5 U4 U1
  have h := J5_ibp0 (m + a) (m + b) (m + c) (m + d) (m + e)
  have h1 : ((m + 2).factorial : ℚ) ^ 5 * (J5 (m + a + 1) (m + b) (m + c) (m + d) (m + e) +
      J5 (m + a) (m + b + 1) (m + c) (m + d) (m + e)) =
      ((m + 2).factorial : ℚ) ^ 5 * (J1 (m + a + 1) * J4 (m + b + 1) (m + c) (m + d) (m + e)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U5_ibp1 (m a b c d e : ℕ) :
    U5 m a (b + 1) c d e + U5 m a b (c + 1) d e = U2 m a (b + 1) * U3 m (c + 1) d e := by
  unfold U5 U3 U2
  have h := J5_ibp1 (m + a) (m + b) (m + c) (m + d) (m + e)
  have h1 : ((m + 2).factorial : ℚ) ^ 5 * (J5 (m + a) (m + b + 1) (m + c) (m + d) (m + e) +
      J5 (m + a) (m + b) (m + c + 1) (m + d) (m + e)) =
      ((m + 2).factorial : ℚ) ^ 5 * (J2 (m + a) (m + b + 1) * J3 (m + c + 1) (m + d) (m + e)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U5_ibp2 (m a b c d e : ℕ) :
    U5 m a b (c + 1) d e + U5 m a b c (d + 1) e = U3 m a b (c + 1) * U2 m (d + 1) e := by
  unfold U5 U3 U2
  have h := J5_ibp2 (m + a) (m + b) (m + c) (m + d) (m + e)
  have h1 : ((m + 2).factorial : ℚ) ^ 5 * (J5 (m + a) (m + b) (m + c + 1) (m + d) (m + e) +
      J5 (m + a) (m + b) (m + c) (m + d + 1) (m + e)) =
      ((m + 2).factorial : ℚ) ^ 5 * (J3 (m + a) (m + b) (m + c + 1) * J2 (m + d + 1) (m + e)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U5_ibp3 (m a b c d e : ℕ) :
    U5 m a b c (d + 1) e + U5 m a b c d (e + 1) = U4 m a b c (d + 1) * U1 m (e + 1) := by
  unfold U5 U4 U1
  have h := J5_ibp3 (m + a) (m + b) (m + c) (m + d) (m + e)
  have h1 : ((m + 2).factorial : ℚ) ^ 5 * (J5 (m + a) (m + b) (m + c) (m + d + 1) (m + e) +
      J5 (m + a) (m + b) (m + c) (m + d) (m + e + 1)) =
      ((m + 2).factorial : ℚ) ^ 5 * (J4 (m + a) (m + b) (m + c) (m + d + 1) * J1 (m + e + 1)) := by rw [h]
  simp only [Nat.add_assoc] at h1 ⊢; linarith

lemma U5_euler (m a b c d e : ℕ) :
    ((m : ℚ) + a + 1) * U5 m (a + 1) b c d e - ((m : ℚ) + b + 1) * U5 m a (b + 1) c d e +
      ((m : ℚ) + c + 1) * U5 m a b (c + 1) d e - ((m : ℚ) + d + 1) * U5 m a b c (d + 1) e +
      ((m : ℚ) + e + 1) * U5 m a b c d (e + 1) = U5 m a b c d e := by
  unfold U5
  have h := J5_euler (m + a) (m + b) (m + c) (m + d) (m + e)
  have h1 : ((m + 2).factorial : ℚ) ^ 5 * ((((m + a : ℕ) : ℚ) + 1) * J5 (m + a + 1) (m + b) (m + c) (m + d) (m + e) -
      (((m + b : ℕ) : ℚ) + 1) * J5 (m + a) (m + b + 1) (m + c) (m + d) (m + e) +
      (((m + c : ℕ) : ℚ) + 1) * J5 (m + a) (m + b) (m + c + 1) (m + d) (m + e) -
      (((m + d : ℕ) : ℚ) + 1) * J5 (m + a) (m + b) (m + c) (m + d + 1) (m + e) +
      (((m + e : ℕ) : ℚ) + 1) * J5 (m + a) (m + b) (m + c) (m + d) (m + e + 1)) =
      ((m + 2).factorial : ℚ) ^ 5 * J5 (m + a) (m + b) (m + c) (m + d) (m + e) := by rw [h]
  push_cast at h1; simp only [Nat.add_assoc] at h1 ⊢; linarith


lemma elim3_0 {c0 c1 c2 x0 x1 x2 re r0 r1 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 = re) (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) :
    (c0 + c1 + c2) * x0 = re + (c1 + c2) * r0 - c2 * r1 := by
  linear_combination he + (c1 + c2) * h0 - c2 * h1

lemma elim3_1 {c0 c1 c2 x0 x1 x2 re r0 r1 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 = re) (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) :
    (c0 + c1 + c2) * x1 = -re + c0 * r0 + c2 * r1 := by
  linear_combination -he + c0 * h0 + c2 * h1

lemma elim3_2 {c0 c1 c2 x0 x1 x2 re r0 r1 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 = re) (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) :
    (c0 + c1 + c2) * x2 = re - c0 * r0 + (c0 + c1) * r1 := by
  linear_combination he - c0 * h0 + (c0 + c1) * h1

lemma elim3_back0 {c0 c1 c2 x0 x1 x2 re r0 r1 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 = re) (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) :
    re = (c0 + c1 + c2) * x0 - (c1 + c2) * r0 + c2 * r1 := by
  linear_combination -he - (c1 + c2) * h0 + c2 * h1

lemma elim4_0 {c0 c1 c2 c3 x0 x1 x2 x3 r0 r1 r2 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 = 0)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) :
    (c0 + c1 + c2 + c3) * x0 = (c1 + c2 + c3) * r0 - (c2 + c3) * r1 + c3 * r2 := by
  linear_combination he + (c1 + c2 + c3) * h0 - (c2 + c3) * h1 + c3 * h2

lemma elim4_1 {c0 c1 c2 c3 x0 x1 x2 x3 r0 r1 r2 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 = 0)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) :
    (c0 + c1 + c2 + c3) * x1 = c0 * r0 + (c2 + c3) * r1 - c3 * r2 := by
  linear_combination -he + c0 * h0 + (c2 + c3) * h1 - c3 * h2

lemma elim4_2 {c0 c1 c2 c3 x0 x1 x2 x3 r0 r1 r2 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 = 0)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) :
    (c0 + c1 + c2 + c3) * x2 = -c0 * r0 + (c0 + c1) * r1 + c3 * r2 := by
  linear_combination he - c0 * h0 + (c0 + c1) * h1 + c3 * h2

lemma elim4_3 {c0 c1 c2 c3 x0 x1 x2 x3 r0 r1 r2 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 = 0)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) :
    (c0 + c1 + c2 + c3) * x3 = c0 * r0 - (c0 + c1) * r1 + (c0 + c1 + c2) * r2 := by
  linear_combination -he + c0 * h0 - (c0 + c1) * h1 + (c0 + c1 + c2) * h2

lemma elim5_0 {c0 c1 c2 c3 c4 x0 x1 x2 x3 x4 re r0 r1 r2 r3 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 + c4 * x4 = re)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) (h3 : x3 + x4 = r3) :
    (c0 + c1 + c2 + c3 + c4) * x0 =
      re + (c1 + c2 + c3 + c4) * r0 - (c2 + c3 + c4) * r1 + (c3 + c4) * r2 - c4 * r3 := by
  linear_combination he + (c1 + c2 + c3 + c4) * h0 - (c2 + c3 + c4) * h1 + (c3 + c4) * h2 - c4 * h3

lemma elim5_1 {c0 c1 c2 c3 c4 x0 x1 x2 x3 x4 re r0 r1 r2 r3 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 + c4 * x4 = re)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) (h3 : x3 + x4 = r3) :
    (c0 + c1 + c2 + c3 + c4) * x1 =
      -re + c0 * r0 + (c2 + c3 + c4) * r1 - (c3 + c4) * r2 + c4 * r3 := by
  linear_combination -he + c0 * h0 + (c2 + c3 + c4) * h1 - (c3 + c4) * h2 + c4 * h3

lemma elim5_2 {c0 c1 c2 c3 c4 x0 x1 x2 x3 x4 re r0 r1 r2 r3 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 + c4 * x4 = re)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) (h3 : x3 + x4 = r3) :
    (c0 + c1 + c2 + c3 + c4) * x2 =
      re - c0 * r0 + (c0 + c1) * r1 + (c3 + c4) * r2 - c4 * r3 := by
  linear_combination he - c0 * h0 + (c0 + c1) * h1 + (c3 + c4) * h2 - c4 * h3

lemma elim5_3 {c0 c1 c2 c3 c4 x0 x1 x2 x3 x4 re r0 r1 r2 r3 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 + c4 * x4 = re)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) (h3 : x3 + x4 = r3) :
    (c0 + c1 + c2 + c3 + c4) * x3 =
      -re + c0 * r0 - (c0 + c1) * r1 + (c0 + c1 + c2) * r2 + c4 * r3 := by
  linear_combination -he + c0 * h0 - (c0 + c1) * h1 + (c0 + c1 + c2) * h2 + c4 * h3

lemma elim5_4 {c0 c1 c2 c3 c4 x0 x1 x2 x3 x4 re r0 r1 r2 r3 : ℚ}
    (he : c0 * x0 - c1 * x1 + c2 * x2 - c3 * x3 + c4 * x4 = re)
    (h0 : x0 + x1 = r0) (h1 : x1 + x2 = r1) (h2 : x2 + x3 = r2) (h3 : x3 + x4 = r3) :
    (c0 + c1 + c2 + c3 + c4) * x4 =
      re - c0 * r0 + (c0 + c1) * r1 - (c0 + c1 + c2) * r2 + (c0 + c1 + c2 + c3) * r3 := by
  linear_combination he - c0 * h0 + (c0 + c1) * h1 - (c0 + c1 + c2) * h2 + (c0 + c1 + c2 + c3) * h3

lemma eval_U3_2_0_3 (m : ℕ) : U3 m 2 0 3 = (((m : ℚ) + 1)/(2*((m : ℚ) + 3)*(3*(m : ℚ) + 7))) + (1/(3*(m : ℚ) + 7)) * U3 m 2 0 2 := by
  have h := elim3_2 (U3_euler m 2 0 2) (U3_ibp0 m 2 0 2) (U3_ibp1 m 2 0 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_2_1_3 (m : ℕ) : U3 m 2 1 3 = ((5*(m : ℚ)^2 + 24*(m : ℚ) + 29)/(((m : ℚ) + 3)*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) + (-1/((3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 2 0 3) (U3_ibp0 m 2 0 3) (U3_ibp1 m 2 0 3)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, U1_4, eval_U3_2_0_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_3_1_3 (m : ℕ) : U3 m 3 1 3 = ((14*(m : ℚ)^3 + 102*(m : ℚ)^2 + 247*(m : ℚ) + 199)/(3*((m : ℚ) + 3)^3*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) + (-1/(3*((m : ℚ) + 3)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) * U3 m 2 0 2 := by
  have h := elim3_0 (U3_euler m 2 1 3) (U3_ibp0 m 2 1 3) (U3_ibp1 m 2 1 3)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U3_2_1_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_1_0_2 (m : ℕ) : U3 m 1 0 2 = (-((m : ℚ) + 1)*((m : ℚ) + 2)/(2*(m : ℚ) + 3)) + (3*((m : ℚ) + 2)) * U3 m 2 0 2 := by
  have h := elim3_back0 (U3_euler m 1 0 2) (U3_ibp0 m 1 0 2) (U3_ibp1 m 1 0 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3] at h
  rw [h]; field_simp; ring

lemma eval_U3_1_0_1 (m : ℕ) : U3 m 1 0 1 = (-((m : ℚ) + 1)*((m : ℚ) + 2)*(4*(m : ℚ) + 7)/(2*(m : ℚ) + 3)) + (3*((m : ℚ) + 2)*(3*(m : ℚ) + 5)) * U3 m 2 0 2 := by
  have h := elim3_back0 (U3_euler m 1 0 1) (U3_ibp0 m 1 0 1) (U3_ibp1 m 1 0 1)
  norm_num only at h
  have hsym_3_2_0_1 : U3 m 2 0 1 = U3 m 1 0 2 := U3_symm m 2 0 1
  simp only [U2_eq, U1_1, U1_2, hsym_3_2_0_1, eval_U3_1_0_2 m] at h
  rw [h]; field_simp; ring

lemma eval_U3_1_1_1 (m : ℕ) : U3 m 1 1 1 = ((m : ℚ) + 2) + (-3*((m : ℚ) + 2)) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 1 0 1) (U3_ibp0 m 1 0 1) (U3_ibp1 m 1 0 1)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, eval_U3_1_0_1 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 1 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_1_2_1 (m : ℕ) : U3 m 1 2 1 = (1) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 1 1 1) (U3_ibp0 m 1 1 1) (U3_ibp1 m 1 1 1)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, eval_U3_1_1_1 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_2_1_2 (m : ℕ) : U3 m 2 1 2 = (1/(3*(m : ℚ) + 7)) + (-1/(3*(m : ℚ) + 7)) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 2 0 2) (U3_ibp0 m 2 0 2) (U3_ibp1 m 2 0 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_2_2_2 (m : ℕ) : U3 m 2 2 2 = ((4*(m : ℚ) + 9)/((2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) + (1/((3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 2 1 2) (U3_ibp0 m 2 1 2) (U3_ibp1 m 2 1 2)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, eval_U3_2_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_2_3_2 (m : ℕ) : U3 m 2 3 2 = ((14*(m : ℚ)^3 + 102*(m : ℚ)^2 + 247*(m : ℚ) + 199)/(3*((m : ℚ) + 3)^3*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) + (-1/(3*((m : ℚ) + 3)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 2 2 2) (U3_ibp0 m 2 2 2) (U3_ibp1 m 2 2 2)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, eval_U3_2_2_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_1_2_0_2 (m : ℕ) : U4 m 1 2 0 2 = (-1/8) + (1) * U3 m 2 0 2 := by
  have h := elim4_1 (U4_euler m 1 1 0 2) (U4_ibp0 m 1 1 0 2) (U4_ibp1 m 1 1 0 2) (U4_ibp2 m 1 1 0 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, eval_U3_1_1_1 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_1_1_2 (m : ℕ) : U3 m 1 1 2 = (1/2) + (-1) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 1 0 2) (U3_ibp0 m 1 0 2) (U3_ibp1 m 1 0 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, eval_U3_1_0_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_0_1_2 (m : ℕ) : U4 m 2 0 1 2 = (1/8) := by
  have h := elim4_0 (U4_euler m 1 0 1 2) (U4_ibp0 m 1 0 1 2) (U4_ibp1 m 1 0 1 2) (U4_ibp2 m 1 0 1 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, eval_U3_1_1_2 m, eval_U3_1_0_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_1_1_2_1 (m : ℕ) : U4 m 1 1 2 1 = (1/8) := by
  have h := elim4_2 (U4_euler m 1 1 1 1) (U4_ibp0 m 1 1 1 1) (U4_ibp1 m 1 1 1 1) (U4_ibp2 m 1 1 1 1)
  norm_num only at h
  have hsym_3_2_1_1 : U3 m 2 1 1 = U3 m 1 1 2 := U3_symm m 2 1 1
  simp only [U2_eq, U1_1, U1_2, hsym_3_2_1_1, eval_U3_1_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_1_0_1_2 (m : ℕ) : U4 m 1 0 1 2 = (-((m : ℚ) + 2)*(4*(m : ℚ)^2 + 9*(m : ℚ) + 4)/(2*(2*(m : ℚ) + 3)*(4*(m : ℚ) + 7))) + (3*((m : ℚ) + 2)*(2*(m : ℚ) + 3)/(4*(m : ℚ) + 7)) * U3 m 2 0 2 := by
  have h := elim4_3 (U4_euler m 1 0 1 1) (U4_ibp0 m 1 0 1 1) (U4_ibp1 m 1 0 1 1) (U4_ibp2 m 1 0 1 1)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, eval_U3_1_1_1 m, eval_U3_1_0_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_0_0_2 (m : ℕ) : U3 m 0 0 2 = (-((m : ℚ) + 2)*(8*(m : ℚ)^2 + 23*(m : ℚ) + 16)/(2*(2*(m : ℚ) + 3))) + (3*((m : ℚ) + 2)*(3*(m : ℚ) + 5)) * U3 m 2 0 2 := by
  have h := elim3_back0 (U3_euler m 0 0 2) (U3_ibp0 m 0 0 2) (U3_ibp1 m 0 0 2)
  norm_num only at h
  simp only [U2_eq, U1_0, U1_1, U1_2, U1_3, eval_U3_1_0_2 m] at h
  rw [h]; field_simp; ring

lemma eval_U3_0_1_2 (m : ℕ) : U3 m 0 1 2 = (((m : ℚ) + 2)*(4*(m : ℚ) + 5)/(2*(2*(m : ℚ) + 3))) + (-3*((m : ℚ) + 2)) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 0 0 2) (U3_ibp0 m 0 0 2) (U3_ibp1 m 0 0 2)
  norm_num only at h
  simp only [U2_eq, U1_0, U1_1, U1_2, U1_3, eval_U3_0_0_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 0 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_0_1_2_1 (m : ℕ) : U4 m 0 1 2 1 = (((m : ℚ) + 2)^2*(4*(m : ℚ) + 5)/(2*(2*(m : ℚ) + 3)*(4*(m : ℚ) + 7))) + (-((m : ℚ) + 2)*(2*(m : ℚ) + 5)/(4*(m : ℚ) + 7)) * U3 m 2 0 2 := by
  have h := elim4_2 (U4_euler m 0 1 1 1) (U4_ibp0 m 0 1 1 1) (U4_ibp1 m 0 1 1 1) (U4_ibp2 m 0 1 1 1)
  norm_num only at h
  have hsym_3_2_1_1 : U3 m 2 1 1 = U3 m 1 1 2 := U3_symm m 2 1 1
  simp only [U2_eq, U1_0, U1_1, U1_2, hsym_3_2_1_1, eval_U3_1_1_2 m, eval_U3_0_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 0 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_3_1_3 (m : ℕ) : U4 m 2 3 1 3 = ((58*(m : ℚ)^3 + 411*(m : ℚ)^2 + 965*(m : ℚ) + 752)/(24*((m : ℚ) + 3)^4*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) + (-1/(3*((m : ℚ) + 3)^2*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) * U3 m 2 0 2 := by
  have h := elim4_1 (U4_euler m 2 2 1 3) (U4_ibp0 m 2 2 1 3) (U4_ibp1 m 2 2 1 3) (U4_ibp2 m 2 2 1 3)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U3_3_1_3 m, eval_U3_2_2_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_2_2_3 (m : ℕ) : U3 m 2 2 3 = ((26*(m : ℚ)^3 + 201*(m : ℚ)^2 + 517*(m : ℚ) + 442)/(6*((m : ℚ) + 3)^3*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) + (1/(3*((m : ℚ) + 3)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 2 1 3) (U3_ibp0 m 2 1 3) (U3_ibp1 m 2 1 3)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U3_2_1_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_3_1_2_3 (m : ℕ) : U4 m 3 1 2 3 = (1/(8*((m : ℚ) + 3)^4)) := by
  have h := elim4_0 (U4_euler m 2 1 2 3) (U4_ibp0 m 2 1 2 3) (U4_ibp1 m 2 1 2 3) (U4_ibp2 m 2 1 2 3)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U3_2_2_3 m, eval_U3_2_1_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_2_3_2 (m : ℕ) : U4 m 2 2 3 2 = (1/(8*((m : ℚ) + 3)^4)) := by
  have h := elim4_2 (U4_euler m 2 2 2 2) (U4_ibp0 m 2 2 2 2) (U4_ibp1 m 2 2 2 2) (U4_ibp2 m 2 2 2 2)
  norm_num only at h
  have hsym_3_3_2_2 : U3 m 3 2 2 = U3 m 2 2 3 := U3_symm m 3 2 2
  simp only [U2_eq, U1_2, U1_3, hsym_3_3_2_2, eval_U3_2_2_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_1_2_3 (m : ℕ) : U4 m 2 1 2 3 = ((20*(m : ℚ)^3 + 155*(m : ℚ)^2 + 401*(m : ℚ) + 346)/(2*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 11))) + (-(2*(m : ℚ) + 5)/(((m : ℚ) + 3)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 11))) * U3 m 2 0 2 := by
  have h := elim4_3 (U4_euler m 2 1 2 2) (U4_ibp0 m 2 1 2 2) (U4_ibp1 m 2 1 2 2) (U4_ibp2 m 2 1 2 2)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, eval_U3_2_2_2 m, eval_U3_2_1_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_1_0_3 (m : ℕ) : U3 m 1 0 3 = (-((m : ℚ) + 1)/(2*((m : ℚ) + 3)*(2*(m : ℚ) + 3))) + (1) * U3 m 2 0 2 := by
  have h := elim3_2 (U3_euler m 1 0 2) (U3_ibp0 m 1 0 2) (U3_ibp1 m 1 0 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, eval_U3_1_0_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_1_1_3 (m : ℕ) : U3 m 1 1 3 = ((4*(m : ℚ)^2 + 19*(m : ℚ) + 23)/(2*((m : ℚ) + 3)*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7))) + (-1/(3*(m : ℚ) + 7)) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 1 0 3) (U3_ibp0 m 1 0 3) (U3_ibp1 m 1 0 3)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, U1_4, eval_U3_1_0_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_1_2_3 (m : ℕ) : U3 m 1 2 3 = (((m : ℚ) + 2)*(8*(m : ℚ)^2 + 41*(m : ℚ) + 53)/(2*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) + (1/((3*(m : ℚ) + 7)*(3*(m : ℚ) + 8))) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 1 1 3) (U3_ibp0 m 1 1 3) (U3_ibp1 m 1 1 3)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, U1_4, eval_U3_1_1_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_1_2_3_2 (m : ℕ) : U4 m 1 2 3 2 = (((m : ℚ) + 2)*(52*(m : ℚ)^3 + 399*(m : ℚ)^2 + 1022*(m : ℚ) + 875)/(6*((m : ℚ) + 3)^3*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 11))) + ((2*(m : ℚ) + 7)/(3*((m : ℚ) + 3)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 11))) * U3 m 2 0 2 := by
  have h := elim4_2 (U4_euler m 1 2 2 2) (U4_ibp0 m 1 2 2 2) (U4_ibp1 m 1 2 2 2) (U4_ibp2 m 1 2 2 2)
  norm_num only at h
  have hsym_3_3_2_2 : U3 m 3 2 2 = U3 m 2 2 3 := U3_symm m 3 2 2
  simp only [U2_eq, U1_1, U1_2, U1_3, hsym_3_3_2_2, eval_U3_2_2_3 m, eval_U3_1_2_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_2_1_3 (m : ℕ) : U4 m 2 2 1 3 = ((4*(m : ℚ) + 9)/(((m : ℚ) + 3)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 11))) + ((2*(m : ℚ) + 5)/(((m : ℚ) + 3)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 11))) * U3 m 2 0 2 := by
  have h := elim4_3 (U4_euler m 2 2 1 2) (U4_ibp0 m 2 2 1 2) (U4_ibp1 m 2 2 1 2) (U4_ibp2 m 2 2 1 2)
  norm_num only at h
  have hsym_3_3_1_2 : U3 m 3 1 2 = U3 m 2 1 3 := U3_symm m 3 1 2
  simp only [U2_eq, U1_2, U1_3, hsym_3_3_1_2, eval_U3_2_1_3 m, eval_U3_2_2_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_1_1_3 (m : ℕ) : U4 m 2 1 1 3 = ((5*(m : ℚ)^2 + 24*(m : ℚ) + 29)/(2*((m : ℚ) + 3)*(2*(m : ℚ) + 5)^2*(3*(m : ℚ) + 7))) + (-1/(((m : ℚ) + 3)*(3*(m : ℚ) + 7))) * U3 m 2 0 2 := by
  have h := elim4_3 (U4_euler m 2 1 1 2) (U4_ibp0 m 2 1 1 2) (U4_ibp1 m 2 1 1 2) (U4_ibp2 m 2 1 1 2)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, eval_U3_2_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U3_1_2_2 (m : ℕ) : U3 m 1 2 2 = (((m : ℚ) + 2)/((2*(m : ℚ) + 5)*(3*(m : ℚ) + 7))) + (1/(3*(m : ℚ) + 7)) * U3 m 2 0 2 := by
  have h := elim3_1 (U3_euler m 1 1 2) (U3_ibp0 m 1 1 2) (U3_ibp1 m 1 1 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, eval_U3_1_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_0_2_3 (m : ℕ) : U4 m 2 0 2 3 = ((2*(m : ℚ)^3 + 10*(m : ℚ)^2 + 13*(m : ℚ) + 1)/(4*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)^2*(3*(m : ℚ) + 7))) + (1/(((m : ℚ) + 3)*(3*(m : ℚ) + 7))) * U3 m 2 0 2 := by
  have h := elim4_3 (U4_euler m 2 0 2 2) (U4_ibp0 m 2 0 2 2) (U4_ibp1 m 2 0 2 2) (U4_ibp2 m 2 0 2 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, eval_U3_1_2_2 m, eval_U3_2_0_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_1_0_3 (m : ℕ) : U4 m 2 1 0 3 = ((2*(m : ℚ) + 3)/(2*((m : ℚ) + 3)*(4*(m : ℚ) + 9))) + (-(2*(m : ℚ) + 3)/(((m : ℚ) + 3)*(4*(m : ℚ) + 9))) * U3 m 2 0 2 := by
  have h := elim4_3 (U4_euler m 2 1 0 2) (U4_ibp0 m 2 1 0 2) (U4_ibp1 m 2 1 0 2) (U4_ibp2 m 2 1 0 2)
  norm_num only at h
  have hsym_3_2_1_1 : U3 m 2 1 1 = U3 m 1 1 2 := U3_symm m 2 1 1
  simp only [U2_eq, U1_1, U1_2, U1_3, hsym_3_2_1_1, eval_U3_1_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U4_2_0_1_3 (m : ℕ) : U4 m 2 0 1 3 = (1/(2*(2*(m : ℚ) + 5)*(4*(m : ℚ) + 9))) + ((2*(m : ℚ) + 3)/(((m : ℚ) + 3)*(4*(m : ℚ) + 9))) * U3 m 2 0 2 := by
  have h := elim4_3 (U4_euler m 2 0 1 2) (U4_ibp0 m 2 0 1 2) (U4_ibp1 m 2 0 1 2) (U4_ibp2 m 2 0 1 2)
  norm_num only at h
  simp only [U2_eq, U1_1, U1_2, U1_3, eval_U3_1_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U5_2_1_0_1_3 (m : ℕ) : U5 m 2 1 0 1 3 = ((2*(m : ℚ)^2 + 9*(m : ℚ) + 13)/(8*((m : ℚ) + 3)*(2*(m : ℚ) + 5)*(5*(m : ℚ) + 11))) + (((m : ℚ) + 1)/((2*(m : ℚ) + 5)*(5*(m : ℚ) + 11))) * U3 m 2 0 2 + (1/(5*(m : ℚ) + 11)) * U5 m 2 1 0 1 2 := by
  have h := elim5_4 (U5_euler m 2 1 0 1 2) (U5_ibp0 m 2 1 0 1 2) (U5_ibp1 m 2 1 0 1 2) (U5_ibp2 m 2 1 0 1 2) (U5_ibp3 m 2 1 0 1 2)
  norm_num only at h
  have hsym_3_2_1_1 : U3 m 2 1 1 = U3 m 1 1 2 := U3_symm m 2 1 1
  have hsym_4_2_1_0_2 : U4 m 2 1 0 2 = U4 m 2 0 1 2 := U4_symm m 2 1 0 2
  simp only [U2_eq, U1_2, U1_3, eval_U4_2_0_1_2 m, eval_U3_1_1_2 m, hsym_3_2_1_1, hsym_4_2_1_0_2] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U5_2_1_0_2_3 (m : ℕ) : U5 m 2 1 0 2 3 = ((248*(m : ℚ)^5 + 2732*(m : ℚ)^4 + 12008*(m : ℚ)^3 + 26309*(m : ℚ)^2 + 28716*(m : ℚ) + 12483)/(4*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(4*(m : ℚ) + 9)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12))) + (-(184*(m : ℚ)^5 + 1920*(m : ℚ)^4 + 7909*(m : ℚ)^3 + 16016*(m : ℚ)^2 + 15855*(m : ℚ) + 6084)/(2*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(4*(m : ℚ) + 9)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12))) * U3 m 2 0 2 + (-1/((5*(m : ℚ) + 11)*(5*(m : ℚ) + 12))) * U5 m 2 1 0 1 2 := by
  have h := elim5_3 (U5_euler m 2 1 0 1 3) (U5_ibp0 m 2 1 0 1 3) (U5_ibp1 m 2 1 0 1 3) (U5_ibp2 m 2 1 0 1 3) (U5_ibp3 m 2 1 0 1 3)
  norm_num only at h
  have hsym_3_2_1_1 : U3 m 2 1 1 = U3 m 1 1 2 := U3_symm m 2 1 1
  have hsym_4_2_1_0_2 : U4 m 2 1 0 2 = U4 m 2 0 1 2 := U4_symm m 2 1 0 2
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U5_2_1_0_1_3 m, eval_U4_2_0_1_3 m, eval_U3_1_1_3 m, hsym_3_2_1_1, eval_U3_1_1_2 m, hsym_4_2_1_0_2, eval_U4_2_0_1_2 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U5_2_1_1_2_3 (m : ℕ) : U5 m 2 1 1 2 3 = ((7688*(m : ℚ)^7 + 131450*(m : ℚ)^6 + 963056*(m : ℚ)^5 + 3918955*(m : ℚ)^4 + 9565811*(m : ℚ)^3 + 14005179*(m : ℚ)^2 + 11387565*(m : ℚ) + 3966696)/(4*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)^2*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 9)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13))) + (-(3152*(m : ℚ)^6 + 46292*(m : ℚ)^5 + 283075*(m : ℚ)^4 + 922518*(m : ℚ)^3 + 1689821*(m : ℚ)^2 + 1649550*(m : ℚ) + 670392)/(2*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 9)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13))) * U3 m 2 0 2 + (-1/((5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13))) * U5 m 2 1 0 1 2 := by
  have h := elim5_2 (U5_euler m 2 1 0 2 3) (U5_ibp0 m 2 1 0 2 3) (U5_ibp1 m 2 1 0 2 3) (U5_ibp2 m 2 1 0 2 3) (U5_ibp3 m 2 1 0 2 3)
  norm_num only at h
  have hsym_3_2_1_1 : U3 m 2 1 1 = U3 m 1 1 2 := U3_symm m 2 1 1
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U5_2_1_0_2_3 m, eval_U4_2_0_2_3 m, eval_U3_1_2_3 m, hsym_3_2_1_1, eval_U3_1_1_2 m, eval_U4_2_1_0_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 0 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U5_2_2_1_2_3 (m : ℕ) : U5 m 2 2 1 2 3 = ((77248*(m : ℚ)^8 + 1523232*(m : ℚ)^7 + 13131196*(m : ℚ)^6 + 64635228*(m : ℚ)^5 + 198684239*(m : ℚ)^4 + 390545667*(m : ℚ)^3 + 479380853*(m : ℚ)^2 + 335937945*(m : ℚ) + 102899016)/(4*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)^2*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 9)*(4*(m : ℚ) + 11)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13)*(5*(m : ℚ) + 14))) + ((12608*(m : ℚ)^7 + 222840*(m : ℚ)^6 + 1686862*(m : ℚ)^5 + 7088867*(m : ℚ)^4 + 17859816*(m : ℚ)^3 + 26974261*(m : ℚ)^2 + 22612146*(m : ℚ) + 8115624)/(2*((m : ℚ) + 3)^2*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 9)*(4*(m : ℚ) + 11)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13)*(5*(m : ℚ) + 14))) * U3 m 2 0 2 + (1/((5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13)*(5*(m : ℚ) + 14))) * U5 m 2 1 0 1 2 := by
  have h := elim5_1 (U5_euler m 2 1 1 2 3) (U5_ibp0 m 2 1 1 2 3) (U5_ibp1 m 2 1 1 2 3) (U5_ibp2 m 2 1 1 2 3) (U5_ibp3 m 2 1 1 2 3)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U5_2_1_1_2_3 m, eval_U4_2_1_2_3 m, eval_U3_2_2_3 m, eval_U3_2_1_2 m, eval_U4_2_1_1_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma eval_U5_3_2_1_2_3 (m : ℕ) : U5 m 3 2 1 2 3 = ((437248*(m : ℚ)^10 + 11026720*(m : ℚ)^9 + 125067320*(m : ℚ)^8 + 840149992*(m : ℚ)^7 + 3701612320*(m : ℚ)^6 + 11176668174*(m : ℚ)^5 + 23421115101*(m : ℚ)^4 + 33633672853*(m : ℚ)^3 + 31676022131*(m : ℚ)^2 + 17666701365*(m : ℚ) + 4430952504)/(20*((m : ℚ) + 3)^5*(2*(m : ℚ) + 5)^2*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 9)*(4*(m : ℚ) + 11)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13)*(5*(m : ℚ) + 14))) + (2*(3152*(m : ℚ)^5 + 38048*(m : ℚ)^4 + 183497*(m : ℚ)^3 + 441959*(m : ℚ)^2 + 531602*(m : ℚ) + 255464)/(5*((m : ℚ) + 3)*(2*(m : ℚ) + 5)*(3*(m : ℚ) + 7)*(3*(m : ℚ) + 8)*(4*(m : ℚ) + 9)*(4*(m : ℚ) + 11)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13)*(5*(m : ℚ) + 14))) * U3 m 2 0 2 + (1/(5*((m : ℚ) + 3)*(5*(m : ℚ) + 11)*(5*(m : ℚ) + 12)*(5*(m : ℚ) + 13)*(5*(m : ℚ) + 14))) * U5 m 2 1 0 1 2 := by
  have h := elim5_0 (U5_euler m 2 2 1 2 3) (U5_ibp0 m 2 2 1 2 3) (U5_ibp1 m 2 2 1 2 3) (U5_ibp2 m 2 2 1 2 3) (U5_ibp3 m 2 2 1 2 3)
  norm_num only at h
  simp only [U2_eq, U1_2, U1_3, U1_4, eval_U5_2_2_1_2_3 m, eval_U4_3_1_2_3 m, eval_U3_2_2_3 m, eval_U3_2_2_2 m, eval_U4_2_2_1_3 m] at h
  apply eq_of_sub_eq_zero
  apply mul_left_cancel₀ (by positivity : (((m : ℚ) + 2 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 1 + 1) + ((m : ℚ) + 2 + 1) + ((m : ℚ) + 3 + 1)) ≠ 0)
  rw [mul_zero, mul_sub, h]; field_simp; ring

lemma H1_from_U (m : ℕ) (a3_n a3_n1 : ℚ)
    (ha3_n : a3_n = (1 / (2 * (2 * (m : ℚ) + 3)) - 1) + 4 * U3 m 2 0 2)
    (ha3_n1 : a3_n1 = (1 / (2 * (2 * (m : ℚ) + 5)) - 1) / ((m : ℚ) + 3) ^ 3 + 4 * U3 m 3 1 3) :
    let n : ℚ := (m : ℚ) + 2
    6 * (n + 1) ^ 3 * (2 * n - 1) * (2 * n + 1) * (3 * n + 1) * (3 * n + 2) * a3_n1 +
      2 * (n + 1) ^ 2 * (2 * n - 1) * (2 * n + 1) * a3_n - (7 * n + 1) = 0 := by
  intro n
  dsimp only [n]
  rw [ha3_n, ha3_n1, eval_U3_3_1_3 m]
  field_simp
  ring

lemma H2_from_U (m : ℕ) (a3_n a5_n a5_n1 : ℚ)
    (ha3_n : a3_n = (1 / (2 * (2 * (m : ℚ) + 3)) - 1) + 4 * U3 m 2 0 2)
    (ha5_n : a5_n =
      (1 / 8 : ℚ) * (-1 / (2 * (m : ℚ) + 3)) ^ 2
      - (1 / 2 : ℚ) * (-1 / (2 * (m : ℚ) + 3)) * (-1 + 4 * U3 m 2 0 2)
      - (1 / 4 : ℚ) * (-2 * (2 * U3 m 2 0 2 - (1 / 2 : ℚ))
          - 4 * (U3 m 1 2 1 - 2 * U4 m 1 2 0 2)
          - 8 * U4 m 1 2 1 1
          + (4 / ((m : ℚ) + 2)) * (U4 m 2 1 0 1 + U4 m 1 2 1 0))
      + (4 * U3 m 2 0 2 - 16 * U4 m 2 0 1 2 + 16 * U5 m 2 1 0 1 2))
    (ha5_n1 : a5_n1 =
      (1 / 8 : ℚ) * (-(1 / ((m : ℚ) + 3)) ^ 2 / (2 * (m : ℚ) + 5)) ^ 2 * (1 / ((m : ℚ) + 3))
      - (1 / 2 : ℚ) * (-(1 / ((m : ℚ) + 3)) ^ 2 / (2 * (m : ℚ) + 5)) * (-(1 / ((m : ℚ) + 3)) ^ 3 + 4 * U3 m 3 1 3)
      - (1 / 4 : ℚ) * (1 / ((m : ℚ) + 3)) *
          (-2 * (2 * (1 / ((m : ℚ) + 3)) * U3 m 3 1 3 - (1 / 2 : ℚ) * (1 / ((m : ℚ) + 3)) ^ 4)
            - 4 * ((1 / ((m : ℚ) + 3)) * U3 m 2 3 2 - 2 * U4 m 2 3 1 3)
            - 8 * U4 m 2 3 2 2
            + (4 / ((m : ℚ) + 3)) * (U4 m 3 2 1 2 + U4 m 2 3 2 1))
      + (4 * (1 / ((m : ℚ) + 3)) ^ 2 * U3 m 3 1 3 - 16 * (1 / ((m : ℚ) + 3)) * U4 m 3 1 2 3 + 16 * U5 m 3 2 1 2 3)) :
    let n : ℚ := (m : ℚ) + 2
    let da : ℚ := 5 * (n + 1) * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) * a5_n1 - a5_n
    (24 * (n + 1) ^ 4 * (2 * n - 1) ^ 2 * (2 * n + 1) ^ 2 * (3 * n + 1) * (3 * n + 2) *
      (4 * n - 1) * (4 * n + 1) * (4 * n + 3)) * da
    - (12608 * n ^ 9 + 55376 * n ^ 8 + 107088 * n ^ 7 + 131892 * n ^ 6 + 126792 * n ^ 5 +
        58923 * n ^ 4 + 463 * n ^ 3 - 7385 * n ^ 2 - 1791 * n - 126)
    - (-4 * (n + 1) ^ 2 * (2 * n - 1) * (2 * n + 1) *
        (25216 * n ^ 8 + 9888 * n ^ 7 - 14496 * n ^ 6 + 11208 * n ^ 5 + 23832 * n ^ 4 +
          7383 * n ^ 3 - 1522 * n ^ 2 - 939 * n - 90)) * a3_n = 0 := by
  intro n da
  dsimp only [da, n]
  have hs1 : U4 m 1 2 1 1 = U4 m 1 1 2 1 := U4_symm m 1 2 1 1
  have hs2 : U4 m 2 1 0 1 = U4 m 1 0 1 2 := U4_symm m 2 1 0 1
  have hs3 : U4 m 1 2 1 0 = U4 m 0 1 2 1 := U4_symm m 1 2 1 0
  have hs4 : U4 m 2 3 2 2 = U4 m 2 2 3 2 := U4_symm m 2 3 2 2
  have hs5 : U4 m 3 2 1 2 = U4 m 2 1 2 3 := U4_symm m 3 2 1 2
  have hs6 : U4 m 2 3 2 1 = U4 m 1 2 3 2 := U4_symm m 2 3 2 1
  rw [ha3_n, ha5_n, ha5_n1, hs1, hs2, hs3, hs4, hs5, hs6,
      eval_U4_1_2_0_2 m, eval_U3_1_2_1 m, eval_U4_2_0_1_2 m,
      eval_U4_1_1_2_1 m, eval_U4_1_0_1_2 m, eval_U4_0_1_2_1 m,
      eval_U3_3_1_3 m, eval_U4_2_3_1_3 m, eval_U3_2_3_2 m,
      eval_U4_3_1_2_3 m, eval_U4_2_2_3_2 m, eval_U4_2_1_2_3 m, eval_U4_1_2_3_2 m,
      eval_U5_3_2_1_2_3 m]
  field_simp
  ring


def kQ (x : ℚ) : ℚ := 24*(x+1)^4*(x+2)^2*(2*x+1)*(2*x+3)*(3*x+1)*(3*x+2)*(3*x+4)*(3*x+5)*(4*x+3)*(4*x+7)
def kD (k : ℚ) : ℚ := 24*(k+1)^4*(2*k-1)^2*(2*k+1)^2*(3*k+1)*(3*k+2)*(4*k-1)*(4*k+1)*(4*k+3)
def kA (k : ℚ) : ℚ := 12608*k^9 + 55376*k^8 + 107088*k^7 + 131892*k^6 + 126792*k^5 + 58923*k^4 + 463*k^3 - 7385*k^2 - 1791*k - 126
def kB (k : ℚ) : ℚ := -4*(k+1)^2*(2*k-1)*(2*k+1)*(25216*k^8 + 9888*k^7 - 14496*k^6 + 11208*k^5 + 23832*k^4 + 7383*k^3 - 1522*k^2 - 939*k - 90)
def kE (k : ℚ) : ℚ := 6*(k+1)^4*(2*k-1)*(2*k+1)*(3*k+1)*(3*k+2)
def kF (k : ℚ) : ℚ := 5*(5*k+1)*(5*k+2)*(5*k+3)*(5*k+4)*(7*k+1)
def kG (k : ℚ) : ℚ := 10*(k+1)^2*(2*k-1)*(2*k+1)*(5*k+1)*(5*k+2)*(5*k+3)*(5*k+4)
def kP (k : ℚ) : ℚ := 5*(5*k+1)*(5*k+2)*(5*k+3)*(5*k+4)
def kc3 (x : ℚ) : ℚ := 3*(x + 2)^2*(2*x + 3)*(2*x + 5)^2*(3*x + 7)*(3*x + 8)*(4*x + 9)*(4*x + 11)*(137855872*x^11 + 860969696*x^10 + 2047036856*x^9 + 2032587274*x^8 - 24192441*x^7 - 1894061166*x^6 - 1671661480*x^5 - 524330624*x^4 + 36004789*x^3 + 62751860*x^2 + 13865604*x + 927360)*(x + 3)^4
def kc2 (x : ℚ) : ℚ := (x + 2)^2*(2*x + 3)*(717088749346816*x^21 + 14962008250398720*x^20 + 139665528127686656*x^19 + 760770273998231808*x^18 + 2616700630350746208*x^17 + 5556799141672247640*x^16 + 5462710847171622988*x^15 - 6080171043591548610*x^14 - 31771892184486994333*x^13 - 54791308745183340309*x^12 - 46634308960957698567*x^11 - 1215620047630796049*x^10 + 48833460779191449763*x^9 + 65692918122110754573*x^8 + 47097079083848116511*x^7 + 19628106098287909191*x^6 + 3499276436019940446*x^5 - 850259283025327524*x^4 - 685802053101717288*x^3 - 180089041888657440*x^2 - 22603977271411200*x - 1104708217536000)
def kc1 (x : ℚ) : ℚ := 15*(2*x + 1)*(5*x + 6)*(5*x + 7)*(5*x + 8)*(5*x + 9)*(9113927409664*x^19 + 166164038596608*x^18 + 1357324488921088*x^17 + 6541981632511232*x^16 + 20586994844739808*x^15 + 44061606220301336*x^14 + 64302800289940820*x^13 + 61042725728660150*x^12 + 30740208891967721*x^11 - 3351043407516635*x^10 - 17410620603191989*x^9 - 12634296322883951*x^8 - 4487751704725767*x^7 - 793918042456325*x^6 - 54713722756179*x^5 + 42448206362469*x^4 + 50327965592874*x^3 + 21777752002716*x^2 + 4014999151560*x + 257403484800)
def kc0 (x : ℚ) : ℚ := 25*(2*x - 1)^2*(2*x + 1)*(4*x - 1)*(4*x + 1)*(5*x + 1)*(5*x + 2)*(5*x + 3)*(5*x + 4)*(5*x + 6)*(5*x + 7)*(5*x + 8)*(5*x + 9)*(137855872*x^11 + 2377384288*x^10 + 18238806776*x^9 + 81945774178*x^8 + 238738633847*x^7 + 471293180347*x^6 + 638861237719*x^5 + 588363536007*x^4 + 354332674386*x^3 + 128320688700*x^2 + 23068181160*x + 1077753600)
def kpH2_2 (x : ℚ) : ℚ := 3*(x + 1)^4*(x + 2)^4*(2*x + 1)*(3*x + 1)*(3*x + 2)*(3*x + 4)*(3*x + 5)*(4*x + 3)*(137855872*x^11 + 860969696*x^10 + 2047036856*x^9 + 2032587274*x^8 - 24192441*x^7 - 1894061166*x^6 - 1671661480*x^5 - 524330624*x^4 + 36004789*x^3 + 62751860*x^2 + 13865604*x + 927360)
def kpH2_1 (x : ℚ) : ℚ := -5*(x + 1)^4*(3*x + 1)*(3*x + 2)*(5*x + 6)*(5*x + 7)*(5*x + 8)*(5*x + 9)*(28674021376*x^15 + 375939881984*x^14 + 1964986260480*x^13 + 4777925826112*x^12 + 2922798698312*x^11 - 12453490192272*x^10 - 32195281159906*x^9 - 26324146027664*x^8 + 9481612113453*x^7 + 35319791386607*x^6 + 27397379244922*x^5 + 8003939289642*x^4 - 714097691091*x^3 - 1018989945369*x^2 - 223654143546*x - 15025681440)
def kpH2_0 (x : ℚ) : ℚ := -25*(x + 2)^2*(2*x + 3)*(3*x + 4)*(3*x + 5)*(4*x + 7)*(5*x + 1)*(5*x + 2)*(5*x + 3)*(5*x + 4)*(5*x + 6)*(5*x + 7)*(5*x + 8)*(5*x + 9)*(137855872*x^11 + 2377384288*x^10 + 18238806776*x^9 + 81945774178*x^8 + 238738633847*x^7 + 471293180347*x^6 + 638861237719*x^5 + 588363536007*x^4 + 354332674386*x^3 + 128320688700*x^2 + 23068181160*x + 1077753600)
def kpH1_1 (x : ℚ) : ℚ := -2*(x + 1)^4*(x + 3)^2*(2*x + 5)*(3*x + 1)*(3*x + 2)*(4*x + 3)*(25216*x^8 + 413344*x^7 + 2948128*x^6 + 11964616*x^5 + 30276712*x^4 + 49051351*x^3 + 49864152*x^2 + 29208609*x + 7584192)*(137855872*x^11 + 860969696*x^10 + 2047036856*x^9 + 2032587274*x^8 - 24192441*x^7 - 1894061166*x^6 - 1671661480*x^5 - 524330624*x^4 + 36004789*x^3 + 62751860*x^2 + 13865604*x + 927360)
def kpH1_0 (x : ℚ) : ℚ := 10*(x + 2)^2*(2*x + 3)*(3*x + 4)*(3*x + 5)*(4*x + 7)*(5*x + 6)*(5*x + 7)*(5*x + 8)*(5*x + 9)*(25216*x^8 + 9888*x^7 - 14496*x^6 + 11208*x^5 + 23832*x^4 + 7383*x^3 - 1522*x^2 - 939*x - 90)*(137855872*x^11 + 2377384288*x^10 + 18238806776*x^9 + 81945774178*x^8 + 238738633847*x^7 + 471293180347*x^6 + 638861237719*x^5 + 588363536007*x^4 + 354332674386*x^3 + 128320688700*x^2 + 23068181160*x + 1077753600)
def kpX2 (x : ℚ) : ℚ := 3*(x + 1)^4*(2*x + 1)*(3*x + 1)*(3*x + 2)*(3*x + 4)*(3*x + 5)*(4*x + 3)*(12608*x^9 + 282320*x^8 + 2808656*x^7 + 16305812*x^6 + 60931064*x^5 + 152081579*x^4 + 253629927*x^3 + 272501577*x^2 + 171055665*x + 47750472)*(137855872*x^11 + 860969696*x^10 + 2047036856*x^9 + 2032587274*x^8 - 24192441*x^7 - 1894061166*x^6 - 1671661480*x^5 - 524330624*x^4 + 36004789*x^3 + 62751860*x^2 + 13865604*x + 927360)
def kpX1 (x : ℚ) : ℚ := -15*(x + 2)^2*(2*x + 3)*(3*x + 1)*(3*x + 2)*(3*x + 4)*(3*x + 5)*(4*x + 7)*(5*x + 6)*(5*x + 7)*(5*x + 8)*(5*x + 9)*(12608*x^7 - 7664*x^6 - 5888*x^5 + 7444*x^4 + 2356*x^3 - 599*x^2 - 184*x - 9)*(137855872*x^11 + 2377384288*x^10 + 18238806776*x^9 + 81945774178*x^8 + 238738633847*x^7 + 471293180347*x^6 + 638861237719*x^5 + 588363536007*x^4 + 354332674386*x^3 + 128320688700*x^2 + 23068181160*x + 1077753600)

lemma kout_ha3 (x : ℚ) : kQ x * kc3 x = kpH2_2 x * kD (x + 2) := by unfold kQ kc3 kpH2_2 kD; ring
lemma kout_ha2 (x : ℚ) : -kQ x * kc2 x = kpH2_1 x * kD (x + 1) - kpH2_2 x * kD (x + 2) := by unfold kQ kc2 kpH2_1 kpH2_2 kD; ring
lemma kout_ha1 (x : ℚ) : -kQ x * kc1 x = kpH2_0 x * kD x - kpH2_1 x * kD (x + 1) := by unfold kQ kc1 kpH2_0 kpH2_1 kD; ring
lemma kout_ha0 (x : ℚ) : kQ x * kc0 x = -kpH2_0 x * kD x := by unfold kQ kc0 kpH2_0 kD; ring
lemma kout_hT2 (x : ℚ) : kpH1_1 x * kE (x + 1) - kpH2_2 x * kB (x + 2) = 0 := by unfold kpH1_1 kE kpH2_2 kB; ring
lemma kout_hT1 (x : ℚ) : kpH1_0 x * kE x + kpH1_1 x * kG (x + 1) - kpH2_1 x * kB (x + 1) = 0 := by unfold kpH1_0 kE kpH1_1 kG kpH2_1 kB; ring
lemma kout_hT0 (x : ℚ) : kpH1_0 x * kG x - kpH2_0 x * kB x = 0 := by unfold kpH1_0 kG kpH2_0 kB; ring
lemma kout_hX2 (x : ℚ) : kpX2 x * (x + 2) ^ 4 - kpH2_2 x * kA (x + 2) = 0 := by unfold kpX2 kpH2_2 kA; ring
lemma kout_hX1 (x : ℚ) : kpX1 x * (x + 1) ^ 4 - kpX2 x * kP (x + 1) - kpH1_1 x * kF (x + 1) - kpH2_1 x * kA (x + 1) = 0 := by unfold kpX1 kpX2 kP kpH1_1 kF kpH2_1 kA; ring
lemma kout_hX0 (x : ℚ) : -kpX1 x * kP x - kpH1_0 x * kF x - kpH2_0 x * kA x = 0 := by unfold kpX1 kP kpH1_0 kF kpH2_0 kA; ring

lemma Koutschan_elim_abstract
    (Q pH2_2 pH2_1 pH2_0 pH1_1 pH1_0 pX2 pX1 : ℚ)
    {D0 D1 D2 A0 A1 A2 B0 B1 B2 E0 E1 F0 F1 G0 G1 P0 P1 c3 c2 c1 c0 x1 x2
      a0 a1 a2 a3 t0 t1 t2 u0 u1 u2 : ℚ}
    (hQ : Q ≠ 0)
    (hX1 : x1 * u1 - P0 * u0 = 0)
    (hX2 : x2 * u2 - P1 * u1 = 0)
    (hH1_0 : E0 * t1 - F0 * u0 + G0 * t0 = 0)
    (hH1_1 : E1 * t2 - F1 * u1 + G1 * t1 = 0)
    (hH2_0 : D0 * (a1 - a0) - A0 * u0 - B0 * t0 = 0)
    (hH2_1 : D1 * (a2 - a1) - A1 * u1 - B1 * t1 = 0)
    (hH2_2 : D2 * (a3 - a2) - A2 * u2 - B2 * t2 = 0)
    (ha3 : Q * c3 = pH2_2 * D2)
    (ha2 : -Q * c2 = pH2_1 * D1 - pH2_2 * D2)
    (ha1 : -Q * c1 = pH2_0 * D0 - pH2_1 * D1)
    (ha0 : Q * c0 = -pH2_0 * D0)
    (hT2 : pH1_1 * E1 - pH2_2 * B2 = 0)
    (hT1 : pH1_0 * E0 + pH1_1 * G1 - pH2_1 * B1 = 0)
    (hT0 : pH1_0 * G0 - pH2_0 * B0 = 0)
    (hX2c : pX2 * x2 - pH2_2 * A2 = 0)
    (hX1c : pX1 * x1 - pX2 * P1 - pH1_1 * F1 - pH2_1 * A1 = 0)
    (hX0c : -pX1 * P0 - pH1_0 * F0 - pH2_0 * A0 = 0) :
    c3 * a3 - c2 * a2 - c1 * a1 + c0 * a0 = 0 := by
  apply mul_left_cancel₀ hQ
  rw [mul_zero]
  linear_combination
    pH2_2 * hH2_2 + pH2_1 * hH2_1 + pH2_0 * hH2_0 + pH1_1 * hH1_1 + pH1_0 * hH1_0 +
    pX2 * hX2 + pX1 * hX1 +
    a3 * ha3 + a2 * ha2 + a1 * ha1 + a0 * ha0 -
    t2 * hT2 - t1 * hT1 - t0 * hT0 -
    u2 * hX2c - u1 * hX1c - u0 * hX0c

lemma Koutschan_of_H1_H2 (n : ℕ) (X T a : ℕ → ℚ)
    (hX1 : ((n : ℚ) + 1) ^ 4 * X (n + 1) - kP (n : ℚ) * X n = 0)
    (hX2 : ((n : ℚ) + 2) ^ 4 * X (n + 2) - kP ((n : ℚ) + 1) * X (n + 1) = 0)
    (hH1_0 : kE (n : ℚ) * T (n + 1) - kF (n : ℚ) * X n + kG (n : ℚ) * T n = 0)
    (hH1_1 : kE ((n : ℚ) + 1) * T (n + 2) - kF ((n : ℚ) + 1) * X (n + 1) + kG ((n : ℚ) + 1) * T (n + 1) = 0)
    (hH2_0 : kD (n : ℚ) * (a (n + 1) - a n) - kA (n : ℚ) * X n - kB (n : ℚ) * T n = 0)
    (hH2_1 : kD ((n : ℚ) + 1) * (a (n + 2) - a (n + 1)) - kA ((n : ℚ) + 1) * X (n + 1) - kB ((n : ℚ) + 1) * T (n + 1) = 0)
    (hH2_2 : kD ((n : ℚ) + 2) * (a (n + 3) - a (n + 2)) - kA ((n : ℚ) + 2) * X (n + 2) - kB ((n : ℚ) + 2) * T (n + 2) = 0) :
    kc3 (n : ℚ) * a (n + 3) - kc2 (n : ℚ) * a (n + 2) - kc1 (n : ℚ) * a (n + 1) + kc0 (n : ℚ) * a n = 0 := by
  exact Koutschan_elim_abstract (kQ (n : ℚ)) (kpH2_2 (n : ℚ)) (kpH2_1 (n : ℚ)) (kpH2_0 (n : ℚ))
    (kpH1_1 (n : ℚ)) (kpH1_0 (n : ℚ)) (kpX2 (n : ℚ)) (kpX1 (n : ℚ))
    (by unfold kQ; positivity) hX1 hX2 hH1_0 hH1_1 hH2_0 hH2_1 hH2_2
    (kout_ha3 (n : ℚ)) (kout_ha2 (n : ℚ)) (kout_ha1 (n : ℚ)) (kout_ha0 (n : ℚ))
    (kout_hT2 (n : ℚ)) (kout_hT1 (n : ℚ)) (kout_hT0 (n : ℚ))
    (kout_hX2 (n : ℚ)) (kout_hX1 (n : ℚ)) (kout_hX0 (n : ℚ))

/-! ### Part B1: Q[X] psgn identities and discrete asymptotic engine -/

noncomputable def psgn (p : ℚ[X]) : ℚ[X] := pint0 p - pint1 p

lemma psgn_add (p q : ℚ[X]) : psgn (p + q) = psgn p + psgn q := by
  simp only [psgn, pint0_add, pint1_add]; ring

lemma psgn_sub (p q : ℚ[X]) : psgn (p - q) = psgn p - psgn q := by
  simp only [psgn, pint0_sub, pint1_sub]; ring

lemma psgn_neg (p : ℚ[X]) : psgn (-p) = -psgn p := by
  have h := psgn_add p (-p)
  rw [add_neg_cancel] at h
  have h0 : psgn 0 = 0 := by simp [psgn, pint0_zero, pint1_zero]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma psgn_C_mul (c : ℚ) (p : ℚ[X]) : psgn (C c * p) = C c * psgn p := by
  simp only [psgn, pint0_C_mul, pint1_C_mul]; ring

lemma psgn_smul (c : ℚ) (p : ℚ[X]) : psgn (c • p) = c • psgn p := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, psgn_C_mul]

lemma psgn_eq_two_pint0_sub (p : ℚ[X]) : psgn p = (2 : ℚ) • pint0 p - C (pint01 p) := by
  rw [psgn, pint1, pint01, Polynomial.smul_eq_C_mul]
  have h2 : (C (2 : ℚ)) = (2 : ℚ[X]) := map_ofNat C 2
  rw [h2]; ring

lemma psgn_eq_sub_two_pint1 (p : ℚ[X]) : psgn p = C (pint01 p) - (2 : ℚ) • pint1 p := by
  rw [psgn, pint1, pint01, Polynomial.smul_eq_C_mul]
  have h2 : (C (2 : ℚ)) = (2 : ℚ[X]) := map_ofNat C 2
  rw [h2]; ring

lemma pint01_mul_psgn (p q : ℚ[X]) : pint01 (p * psgn q) = -pint01 (psgn p * q) := by
  rw [psgn, psgn, mul_sub, sub_mul, pint01_sub, pint01_sub]
  have h1 : pint01 (p * pint0 q) = pint01 (pint1 p * q) := by
    rw [mul_comm, pint01_pint0_mul, mul_comm]
  have h2 : pint01 (p * pint1 q) = pint01 (pint0 p * q) := (pint01_pint0_mul p q).symm
  rw [h1, h2]; ring

lemma pint01_self_mul_psgn (p : ℚ[X]) : pint01 (p * psgn p) = 0 := by
  have h := pint01_mul_psgn p p
  rw [mul_comm (psgn p) p] at h
  linarith

lemma pint01_mono0 (m : ℕ) : pint01 (mono0 m) = J1 (m + 1) := by
  rw [pint01, pint0_mono0, mono0_eval_one, J1]

lemma pint01_mono1 (m : ℕ) : pint01 (mono1 m) = J1 (m + 1) := by
  rw [← pint01_prefl, prefl_mono1, pint01_mono0]

lemma pint01_mono0_succ_mul (m : ℕ) :
    pint01 (mono0 (m + 1) * mono0 m) = (1 / 2 : ℚ) * (J1 (m + 1)) ^ 2 := by
  have h := pint01_ibp (mono0 (m + 1)) (mono0 (m + 1))
  rw [derivative_mono0_succ, mono0_eval_one, mono0_eval_zero_succ] at h
  rw [mul_comm (mono0 m) (mono0 (m + 1))] at h
  rw [J1]; linarith

lemma pint01_mono1_succ_mul (m : ℕ) :
    pint01 (mono1 (m + 1) * mono1 m) = (1 / 2 : ℚ) * (J1 (m + 1)) ^ 2 := by
  rw [← pint01_prefl, prefl_mul, prefl_mono1, prefl_mono1, pint01_mono0_succ_mul]

lemma pint01_Km_mono1_eq (m : ℕ) :
    pint01 (Km m (mono1 (m + 2))) = (1 / 2 : ℚ) * (J1 (m + 2)) ^ 2 := by
  rw [← mul_one (Km m (mono1 (m + 2))), pint01_Km_mul, KmT_one, pint01_mono1_succ_mul]

lemma pint01_KmT_mono0_eq (m : ℕ) :
    pint01 (KmT m (mono0 (m + 2))) = (1 / 2 : ℚ) * (J1 (m + 2)) ^ 2 := by
  rw [← pint01_prefl, prefl_KmT, prefl_mono0, pint01_Km_mono1_eq]

lemma pint01_Km_mono1_mono0 (a b c : ℕ) :
    pint01 (Km b (mono1 a) * mono0 c) = J3 a b c := by
  rw [← KmT_eval_zero, J3]

lemma pint01_mono1_KmT_mono0 (a b c : ℕ) :
    pint01 (mono1 a * KmT b (mono0 c)) = J3 a b c := by
  rw [← pint01_Km_mul, pint01_Km_mono1_mono0]

lemma pint01_KmT_mono0_KmT_mono0 (a b c d : ℕ) :
    pint01 (KmT a (mono0 b) * KmT c (mono0 d)) = J4 d c a b := by
  rw [← pint01_prefl, prefl_mul, prefl_KmT, prefl_KmT, prefl_mono0, prefl_mono0]
  rw [pint01_Km_mul, mul_comm, ← Km_eval_one, J4]

lemma pint01_mono1_KmT_Km_mono1 (a b c d : ℕ) :
    pint01 (mono1 d * KmT c (Km b (mono1 a))) = J4 a b c d := by
  rw [mul_comm, ← Km_eval_one, J4]

lemma pint01_KmT_mono0_KmT_Km_mono1 (a b c d e : ℕ) :
    pint01 (KmT d (mono0 e) * KmT c (Km b (mono1 a))) = J5 a b c d e := by
  rw [mul_comm, ← pint01_Km_mul, ← KmT_eval_zero, J5]

lemma Km_C_mul (m : ℕ) (c : ℚ) (p : ℚ[X]) : Km m (C c * p) = C c * Km m p := by
  rw [← Polynomial.smul_eq_C_mul, Km_smul, Polynomial.smul_eq_C_mul]

lemma KmT_C_mul (m : ℕ) (c : ℚ) (p : ℚ[X]) : KmT m (C c * p) = C c * KmT m p := by
  rw [← Polynomial.smul_eq_C_mul, KmT_smul, Polynomial.smul_eq_C_mul]

lemma Km_neg (m : ℕ) (p : ℚ[X]) : Km m (-p) = -Km m p := by
  have h := Km_smul m (-1 : ℚ) p
  simpa using h

lemma KmT_neg (m : ℕ) (p : ℚ[X]) : KmT m (-p) = -KmT m p := by
  have h := KmT_smul m (-1 : ℚ) p
  simpa using h

lemma P3_poly_eq (m : ℕ) :
    pint01 (Km m 1 * (-psgn (Km m (-psgn (KmT m 1))))) =
      -(J1 (m + 2)) ^ 3 + 4 * J3 (m + 2) m (m + 2) := by
  rw [Km_one, KmT_one, psgn_eq_sub_two_pint1 (mono1 (m + 1)), pint01_mono1, pint1_mono1]
  have hneg : -(C (J1 (m + 2)) - (2 : ℚ) • mono1 (m + 2)) =
      (2 : ℚ) • mono1 (m + 2) - C (J1 (m + 2)) * 1 := by ring
  rw [hneg, Km_sub, Km_smul, Km_C_mul, Km_one]
  rw [mul_neg, pint01_neg, pint01_mul_psgn, neg_neg]
  rw [psgn_eq_two_pint0_sub, pint01_mono0, pint0_mono0]
  rw [sub_mul, mul_sub, mul_sub, pint01_sub, pint01_sub, pint01_sub]
  simp only [Polynomial.smul_eq_C_mul]
  have h2 : (C (2 : ℚ)) * mono0 (m + 2) * (C (2 : ℚ) * Km m (mono1 (m + 2))) =
      C (4 : ℚ) * (Km m (mono1 (m + 2)) * mono0 (m + 2)) := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, map_mul]; ring
  have h3 : (C (2 : ℚ)) * mono0 (m + 2) * (C (J1 (m + 2)) * mono0 (m + 1)) =
      C (2 * J1 (m + 2)) * (mono0 (m + 2) * mono0 (m + 1)) := by rw [map_mul]; ring
  have h4 : C (J1 (m + 2)) * (C (2 : ℚ) * Km m (mono1 (m + 2))) =
      C (2 * J1 (m + 2)) * Km m (mono1 (m + 2)) := by rw [map_mul]; ring
  have h5 : C (J1 (m + 2)) * (C (J1 (m + 2)) * mono0 (m + 1)) =
      C ((J1 (m + 2)) ^ 2) * mono0 (m + 1) := by rw [sq, map_mul]; ring
  rw [h2, h3, h4, h5]
  simp only [pint01_C_mul, pint01_Km_mono1_mono0, pint01_mono0_succ_mul,
    pint01_Km_mono1_eq, pint01_mono0]
  ring

lemma P5_poly_eq (m : ℕ) :
    pint01 (Km m 1 * (-psgn (Km m (-psgn (KmT m (-psgn (Km m (-psgn (KmT m 1))))))))) =
      4 * (J1 (m + 2)) ^ 2 * J3 (m + 2) m (m + 2)
      - 16 * J1 (m + 2) * J4 (m + 2) m (m + 1) (m + 2)
      + 16 * J5 (m + 2) (m + 1) m (m + 1) (m + 2) := by
  set v : ℚ := J1 (m + 2)
  have hg3 : Km m (-psgn (KmT m 1)) = (2 : ℚ) • Km m (mono1 (m + 2)) - C v * mono0 (m + 1) := by
    rw [KmT_one, psgn_eq_sub_two_pint1, pint01_mono1, pint1_mono1]
    have h1 : -(C v - (2 : ℚ) • mono1 (m + 2)) = (2 : ℚ) • mono1 (m + 2) - C v * 1 := by ring
    rw [h1, Km_sub, Km_smul, Km_C_mul, Km_one]
  have hg3_int : pint01 (Km m (-psgn (KmT m 1))) = 0 := by
    rw [hg3, pint01_sub, pint01_smul, pint01_C_mul, pint01_Km_mono1_eq, pint01_mono0]
    ring
  have hg4 : -psgn (Km m (-psgn (KmT m 1))) =
      C (2 * v) * mono0 (m + 2) - (4 : ℚ) • Km (m + 1) (mono1 (m + 2)) := by
    rw [psgn_eq_two_pint0_sub, hg3_int, map_zero, sub_zero, hg3, pint0_sub, pint0_smul,
        pint0_C_mul, pint0_mono0, ← Km_succ]
    simp only [Polynomial.smul_eq_C_mul]
    rw [show C (2 * v) = C (2 : ℚ) * C v by rw [map_mul],
        show C (4 : ℚ) = C (2 : ℚ) * C (2 : ℚ) by rw [← map_mul]; norm_num]
    ring
  have hh3 : KmT m (psgn (Km m 1)) = (2 : ℚ) • KmT m (mono0 (m + 2)) - C v * mono1 (m + 1) := by
    rw [Km_one, psgn_eq_two_pint0_sub, pint01_mono0, pint0_mono0]
    have h1 : (2 : ℚ) • mono0 (m + 2) - C v = (2 : ℚ) • mono0 (m + 2) - C v * 1 := by ring
    rw [h1, KmT_sub, KmT_smul, KmT_C_mul, KmT_one]
  have hh3_int : pint01 (KmT m (psgn (Km m 1))) = 0 := by
    rw [hh3, pint01_sub, pint01_smul, pint01_C_mul, pint01_KmT_mono0_eq, pint01_mono1]
    ring
  have hh4 : psgn (KmT m (psgn (Km m 1))) =
      C (2 * v) * mono1 (m + 2) - (4 : ℚ) • KmT (m + 1) (mono0 (m + 2)) := by
    rw [psgn_eq_sub_two_pint1, hh3_int, map_zero, zero_sub, hh3, pint1_sub, pint1_smul,
        pint1_C_mul, pint1_mono1, ← KmT_succ]
    simp only [Polynomial.smul_eq_C_mul]
    rw [show C (2 * v) = C (2 : ℚ) * C v by rw [map_mul],
        show C (4 : ℚ) = C (2 : ℚ) * C (2 : ℚ) by rw [← map_mul]; norm_num]
    ring
  rw [mul_neg, pint01_neg, pint01_mul_psgn, neg_neg]
  rw [mul_comm (psgn (Km m 1)), pint01_Km_mul, mul_comm]
  rw [mul_neg, pint01_neg, pint01_mul_psgn, neg_neg]
  rw [hh4, hg4, KmT_sub, KmT_C_mul, KmT_smul]
  rw [sub_mul, mul_sub, mul_sub, pint01_sub, pint01_sub, pint01_sub]
  simp only [Polynomial.smul_eq_C_mul]
  have e1 : C (2 * v) * mono1 (m + 2) * (C (2 * v) * KmT m (mono0 (m + 2))) =
      C (4 * v ^ 2) * (mono1 (m + 2) * KmT m (mono0 (m + 2))) := by
    have hc : C (2 * v) * C (2 * v) = C (4 * v ^ 2) := by rw [← map_mul]; congr 1; ring
    calc C (2 * v) * mono1 (m + 2) * (C (2 * v) * KmT m (mono0 (m + 2)))
        = (C (2 * v) * C (2 * v)) * (mono1 (m + 2) * KmT m (mono0 (m + 2))) := by ring
      _ = C (4 * v ^ 2) * (mono1 (m + 2) * KmT m (mono0 (m + 2))) := by rw [hc]
  have e2 : C (2 * v) * mono1 (m + 2) * (C (4 : ℚ) * KmT m (Km (m + 1) (mono1 (m + 2)))) =
      C (8 * v) * (mono1 (m + 2) * KmT m (Km (m + 1) (mono1 (m + 2)))) := by
    have hc : C (2 * v) * C (4 : ℚ) = C (8 * v) := by rw [← map_mul]; congr 1; ring
    calc C (2 * v) * mono1 (m + 2) * (C (4 : ℚ) * KmT m (Km (m + 1) (mono1 (m + 2))))
        = (C (2 * v) * C (4 : ℚ)) * (mono1 (m + 2) * KmT m (Km (m + 1) (mono1 (m + 2)))) := by ring
      _ = C (8 * v) * (mono1 (m + 2) * KmT m (Km (m + 1) (mono1 (m + 2)))) := by rw [hc]
  have e3 : C (4 : ℚ) * KmT (m + 1) (mono0 (m + 2)) * (C (2 * v) * KmT m (mono0 (m + 2))) =
      C (8 * v) * (KmT (m + 1) (mono0 (m + 2)) * KmT m (mono0 (m + 2))) := by
    have hc : C (4 : ℚ) * C (2 * v) = C (8 * v) := by rw [← map_mul]; congr 1; ring
    calc C (4 : ℚ) * KmT (m + 1) (mono0 (m + 2)) * (C (2 * v) * KmT m (mono0 (m + 2)))
        = (C (4 : ℚ) * C (2 * v)) * (KmT (m + 1) (mono0 (m + 2)) * KmT m (mono0 (m + 2))) := by ring
      _ = C (8 * v) * (KmT (m + 1) (mono0 (m + 2)) * KmT m (mono0 (m + 2))) := by rw [hc]
  have e4 : C (4 : ℚ) * KmT (m + 1) (mono0 (m + 2)) * (C (4 : ℚ) * KmT m (Km (m + 1) (mono1 (m + 2)))) =
      C (16 : ℚ) * (KmT (m + 1) (mono0 (m + 2)) * KmT m (Km (m + 1) (mono1 (m + 2)))) := by
    rw [show (16 : ℚ) = 4 * 4 by norm_num, map_mul]; ring
  rw [e1, e2, e3, e4]
  simp only [pint01_C_mul, pint01_mono1_KmT_mono0, pint01_mono1_KmT_Km_mono1,
    pint01_KmT_mono0_KmT_mono0, pint01_KmT_mono0_KmT_Km_mono1]
  rw [J4_symm (m + 2) (m + 1) m (m + 2)]
  ring

lemma T1_poly_eq (m : ℕ) :
    pint01 (mono1 (m + 2) * KmT m (-psgn (Km m (-psgn (KmT m 1))))) =
      2 * J1 (m + 2) * J3 (m + 2) m (m + 2) - (1 / 2 : ℚ) * (J1 (m + 2)) ^ 4 := by
  set v : ℚ := J1 (m + 2)
  rw [← pint01_Km_mul, KmT_one, psgn_eq_sub_two_pint1 (mono1 (m + 1)), pint01_mono1, pint1_mono1]
  have h1 : -(C v - (2 : ℚ) • mono1 (m + 2)) = (2 : ℚ) • mono1 (m + 2) - C v * 1 := by ring
  rw [h1, Km_sub, Km_smul, Km_C_mul, Km_one, psgn_sub, psgn_smul, psgn_C_mul]
  have h2 : Km m (mono1 (m + 2)) * -((2 : ℚ) • psgn (Km m (mono1 (m + 2))) - C v * psgn (mono0 (m + 1))) =
      C v * (Km m (mono1 (m + 2)) * psgn (mono0 (m + 1))) -
      C (2 : ℚ) * (Km m (mono1 (m + 2)) * psgn (Km m (mono1 (m + 2)))) := by
    simp only [Polynomial.smul_eq_C_mul]; ring
  rw [h2, pint01_sub, pint01_C_mul, pint01_C_mul, pint01_self_mul_psgn, mul_zero, sub_zero]
  rw [psgn_eq_two_pint0_sub, pint01_mono0, pint0_mono0]
  have h3 : Km m (mono1 (m + 2)) * ((2 : ℚ) • mono0 (m + 2) - C v) =
      C (2 : ℚ) * (Km m (mono1 (m + 2)) * mono0 (m + 2)) - C v * Km m (mono1 (m + 2)) := by
    simp only [Polynomial.smul_eq_C_mul]; ring
  rw [h3, pint01_sub, pint01_C_mul, pint01_C_mul, pint01_Km_mono1_mono0, pint01_Km_mono1_eq]
  ring

lemma T2_poly_eq (m : ℕ) :
    pint01 (mono1 (m + 1) * KmT (m + 2) (Km m (psgn (mono1 (m + 1))))) =
      J1 (m + 2) * J3 (m + 1) (m + 2) (m + 1) - 2 * J4 (m + 1) (m + 2) m (m + 2) := by
  set v : ℚ := J1 (m + 2)
  rw [psgn_eq_sub_two_pint1, pint01_mono1, pint1_mono1]
  have h1 : C v - (2 : ℚ) • mono1 (m + 2) = C v * 1 - (2 : ℚ) • mono1 (m + 2) := by ring
  rw [h1, Km_sub, Km_C_mul, Km_one, Km_smul, KmT_sub, KmT_C_mul, KmT_smul,
      mul_sub, pint01_sub]
  have e1 : mono1 (m + 1) * (C v * KmT (m + 2) (mono0 (m + 1))) =
      C v * (mono1 (m + 1) * KmT (m + 2) (mono0 (m + 1))) := by ring
  have e2 : mono1 (m + 1) * ((2 : ℚ) • KmT (m + 2) (Km m (mono1 (m + 2)))) =
      C (2 : ℚ) * (mono1 (m + 1) * KmT (m + 2) (Km m (mono1 (m + 2)))) := by
    simp only [Polynomial.smul_eq_C_mul]; ring
  rw [e1, e2, pint01_C_mul, pint01_C_mul, pint01_mono1_KmT_mono0, pint01_mono1_KmT_Km_mono1,
      J4_symm (m + 2) m (m + 2) (m + 1)]

/-! ### Discrete asymptotic engine (HasLead, HasPolyLead, Kstep) -/

def HasLead (d : ℕ) (f : ℕ → ℚ) (L : ℚ) : Prop :=
  ∃ C : ℚ, ∀ M : ℕ, 1 ≤ M → |f M - L * (M : ℚ) ^ d| * (M : ℚ) ≤ C * (M : ℚ) ^ d

def HasPolyLead (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) : Prop :=
  ∃ C : ℚ, ∀ M t : ℕ, 1 ≤ M → t < M →
    |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ) ≤ C * (M : ℚ) ^ d

def sgnQ (a b : ℕ) : ℚ :=
  if a < b then 1 else if b < a then -1 else 0

def eqQ (a b : ℕ) : ℚ := if a = b then 1 else 0

lemma sgnQ_antisymm (a b : ℕ) : sgnQ a b = -sgnQ b a := by
  unfold sgnQ
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h]; ring
  · simp
  · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h]

lemma sgnQ_self (a : ℕ) : sgnQ a a = 0 := by simp [sgnQ]

lemma sgnQ_abs_le (a b : ℕ) : |sgnQ a b| ≤ 1 := by
  unfold sgnQ; split_ifs <;> norm_num

def Kstep : ℕ → ℕ → ℕ → ℚ
  | 0, a, b => if a < b then 1 else 0
  | m + 1, a, b => ∑ t ∈ Finset.range b, Kstep m a t

lemma Kstep_zero_eq (a b : ℕ) : Kstep 0 a b = if a < b then 1 else 0 := rfl
lemma Kstep_succ_eq (m a b : ℕ) : Kstep (m + 1) a b = ∑ t ∈ Finset.range b, Kstep m a t := rfl

lemma sgnQ_eq_sub_two_gt (a b : ℕ) : sgnQ a b = 1 - 2 * Kstep 0 b a - eqQ a b := by
  unfold sgnQ Kstep eqQ
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_pos h, if_neg (not_lt_of_gt h), if_neg (ne_of_lt h)]; ring
  · simp
  · rw [if_neg (not_lt_of_gt h), if_pos h, if_pos h, if_neg (ne_of_gt h)]; ring

lemma sgnQ_eq_two_lt_sub (a b : ℕ) : sgnQ a b = 2 * Kstep 0 a b - 1 + eqQ a b := by
  unfold sgnQ Kstep eqQ
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_pos h, if_pos h, if_neg (ne_of_lt h)]; ring
  · simp
  · rw [if_neg (not_lt_of_gt h), if_pos h, if_neg (not_lt_of_gt h), if_neg (ne_of_gt h)]; ring

lemma Kstep_nonneg (m a b : ℕ) : 0 ≤ Kstep m a b := by
  induction m generalizing a b with
  | zero => unfold Kstep; split_ifs <;> norm_num
  | succ m ih => unfold Kstep; exact Finset.sum_nonneg fun t _ => ih a t

lemma Kstep_zero_of_le (m a b : ℕ) (h : b ≤ a) : Kstep m a b = 0 := by
  induction m generalizing a b with
  | zero => unfold Kstep; rw [if_neg (not_lt_of_ge h)]
  | succ m ih =>
    unfold Kstep
    apply Finset.sum_eq_zero
    intro t ht
    exact ih a t (by have := Finset.mem_range.mp ht; omega)

lemma Kstep_le_pow (m a b : ℕ) : Kstep m a b ≤ (b : ℚ) ^ m := by
  induction m generalizing a b with
  | zero => unfold Kstep; split_ifs <;> norm_num
  | succ m ih =>
    unfold Kstep
    calc ∑ t ∈ Finset.range b, Kstep m a t
        ≤ ∑ _t ∈ Finset.range b, (b : ℚ) ^ m := by
          apply Finset.sum_le_sum
          intro t ht
          exact le_trans (ih a t)
            (pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp ht))) m)
      _ = (b : ℚ) ^ (m + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']

lemma Kstep_le_M_pow (m a b M : ℕ) (hb : b ≤ M) : Kstep m a b ≤ (M : ℚ) ^ m :=
  le_trans (Kstep_le_pow m a b) (pow_le_pow_left₀ (Nat.cast_nonneg b) (Nat.cast_le.mpr hb) m)

lemma Kstep_shift (m s a b : ℕ) : Kstep m (a + s) (b + s) = Kstep m a b := by
  induction m generalizing a b with
  | zero =>
    unfold Kstep
    by_cases h : a < b
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  | succ m ih =>
    unfold Kstep
    have hsplit : Finset.range (b + s) = Finset.range s ∪ Finset.Ico s (b + s) := by
      ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega)]
    have hz : ∑ t ∈ Finset.range s, Kstep m (a + s) t = 0 := by
      apply Finset.sum_eq_zero; intro t ht
      exact Kstep_zero_of_le m (a + s) t (by have := Finset.mem_range.mp ht; omega)
    rw [hz, zero_add]
    refine Finset.sum_bij (fun t _ => t - s) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Ico] at ht1 ht2; omega
    · intro u hu; refine ⟨u + s, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hu ⊢; omega
    · intro t ht
      have hts : s ≤ t := (Finset.mem_Ico.mp ht).1
      have heq : t = (t - s) + s := by omega
      conv_lhs => rw [heq]
      exact ih a (t - s)

lemma Kstep_conv_right (m M a b : ℕ) (hb : b ≤ M) :
    ∑ t ∈ Finset.range M, Kstep m a t * Kstep 0 t b = Kstep (m + 1) a b := by
  rw [Kstep_succ_eq]
  have h1 : ∀ t ∈ Finset.range M,
      Kstep m a t * Kstep 0 t b = if t < b then Kstep m a t else 0 := by
    intro t _; rw [Kstep_zero_eq]; split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma Kstep_eq_sum_Ico (m a b : ℕ) :
    Kstep (m + 1) a b = ∑ t ∈ Finset.Ico (a + 1) b, Kstep m t b := by
  induction m generalizing a b with
  | zero =>
    rw [Kstep_succ_eq]
    have h1 : ∀ t ∈ Finset.range b,
        Kstep 0 a t = if t ∈ Finset.Ico (a + 1) b then (1 : ℚ) else 0 := by
      intro t ht
      rw [Kstep_zero_eq]
      have htb : t < b := Finset.mem_range.mp ht
      simp only [Finset.mem_Ico]
      by_cases h : a < t <;> simp [h, show a + 1 ≤ t ↔ a < t by omega, htb]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hf : (Finset.range b).filter (fun t => t ∈ Finset.Ico (a + 1) b) = Finset.Ico (a + 1) b := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf]
    apply Finset.sum_congr rfl; intro t ht
    rw [Kstep_zero_eq, if_pos (Finset.mem_Ico.mp ht).2]
  | succ m ih =>
    change ∑ u ∈ Finset.range b, Kstep (m + 1) a u =
      ∑ t ∈ Finset.Ico (a + 1) b, ∑ u ∈ Finset.range b, Kstep m t u
    have h1 : ∀ u ∈ Finset.range b, Kstep (m + 1) a u = ∑ t ∈ Finset.Ico (a + 1) b, Kstep m t u := by
      intro u hu
      rw [ih a u]
      apply Finset.sum_subset (Finset.Ico_subset_Ico_right (le_of_lt (Finset.mem_range.mp hu)))
      intro t ht htn; simp only [Finset.mem_Ico] at ht htn
      exact Kstep_zero_of_le m t u (by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]

lemma Kstep_conv_left (m M a b : ℕ) (hb : b ≤ M) :
    ∑ t ∈ Finset.range M, Kstep 0 a t * Kstep m t b = Kstep (m + 1) a b := by
  rw [Kstep_eq_sum_Ico]
  have h1 : ∀ t ∈ Finset.range M,
      Kstep 0 a t * Kstep m t b = if t ∈ Finset.Ico (a + 1) b then Kstep m t b else 0 := by
    intro t _; rw [Kstep_zero_eq]; simp only [Finset.mem_Ico]
    by_cases h1 : a < t
    · by_cases h2 : t < b
      · rw [if_pos h1, one_mul, if_pos ⟨by omega, h2⟩]
      · rw [if_pos h1, one_mul, if_neg (by omega), Kstep_zero_of_le m t b (by omega)]
    · rw [if_neg h1, zero_mul, if_neg (by omega)]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

lemma Kstep_conv (a b M x y : ℕ) (hy : y ≤ M) :
    ∑ t ∈ Finset.range M, Kstep a x t * Kstep b t y = Kstep (a + b + 1) x y := by
  induction b generalizing y with
  | zero => exact Kstep_conv_right a M x y hy
  | succ b ih =>
    have h1 : ∀ t ∈ Finset.range M, Kstep a x t * Kstep (b + 1) t y =
        ∑ u ∈ Finset.range y, Kstep a x t * Kstep b t u := by
      intro t _; change Kstep a x t * (∑ u ∈ Finset.range y, Kstep b t u) = _
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ u ∈ Finset.range y, ∑ t ∈ Finset.range M, Kstep a x t * Kstep b t u = Kstep (a + b + 1) x u := by
      intro u hu; exact ih u (by have := Finset.mem_range.mp hu; omega)
    rw [Finset.sum_congr rfl h2]
    have hidx : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    rw [hidx]; rfl

lemma sum_range_choose_eq (m N : ℕ) :
    ∑ d ∈ Finset.range N, (d.choose m : ℚ) = (N.choose (m + 1) : ℚ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

lemma Kstep_eq_choose (m a b : ℕ) :
    Kstep m a b = if a < b then ((b - 1 - a).choose m : ℚ) else 0 := by
  induction m generalizing a b with
  | zero => unfold Kstep; simp
  | succ m ih =>
    unfold Kstep
    by_cases hab : a < b
    · rw [if_pos hab]
      have h1 : ∀ t ∈ Finset.range b, Kstep m a t =
          if t ∈ Finset.Ico (a + 1) b then ((t - 1 - a).choose m : ℚ) else 0 := by
        intro t ht
        rw [ih a t]
        have htb : t < b := Finset.mem_range.mp ht
        simp only [Finset.mem_Ico]
        by_cases h : a < t
        · rw [if_pos h, if_pos ⟨by omega, htb⟩]
        · rw [if_neg h, if_neg (by omega)]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hf : (Finset.range b).filter (fun t => t ∈ Finset.Ico (a + 1) b) = Finset.Ico (a + 1) b := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hf]
      have hbij : ∑ t ∈ Finset.Ico (a + 1) b, ((t - 1 - a).choose m : ℚ) =
          ∑ d ∈ Finset.range (b - 1 - a), (d.choose m : ℚ) := by
        refine Finset.sum_bij (fun t _ => t - 1 - a) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
        · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Ico] at ht1 ht2; omega
        · intro d hd; refine ⟨d + a + 1, ?_, by omega⟩
          simp only [Finset.mem_range, Finset.mem_Ico] at hd ⊢; omega
        · intro _ _; rfl
      rw [hbij, sum_range_choose_eq]
    · rw [if_neg hab]
      apply Finset.sum_eq_zero; intro t ht
      rw [ih a t, if_neg (by have := Finset.mem_range.mp ht; omega)]

/-! ### HasLead combinators -/

lemma HasLead_unique (d : ℕ) (f : ℕ → ℚ) (L₁ L₂ : ℚ)
    (h1 : HasLead d f L₁) (h2 : HasLead d f L₂) : L₁ = L₂ := by
  rcases h1 with ⟨C₁, hC₁⟩; rcases h2 with ⟨C₂, hC₂⟩
  by_contra hne
  have hpos : 0 < |L₁ - L₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨M, hM⟩ := exists_nat_gt ((|C₁| + |C₂| + 1) / |L₁ - L₂|)
  set N := max M 1
  have hN1 : 1 ≤ N := le_max_right M 1
  have hN_gt : (|C₁| + |C₂| + 1) / |L₁ - L₂| < (N : ℚ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_left M 1))
  have hNd_pos : (0 : ℚ) < (N : ℚ) ^ d := by positivity
  have hb1 := hC₁ N hN1; have hb2 := hC₂ N hN1
  have htri : |L₁ - L₂| * (N : ℚ) ^ d * (N : ℚ) ≤ (C₁ + C₂) * (N : ℚ) ^ d := by
    have heq : (L₁ - L₂) * (N : ℚ) ^ d = (f N - L₂ * (N : ℚ) ^ d) - (f N - L₁ * (N : ℚ) ^ d) := by ring
    calc |L₁ - L₂| * (N : ℚ) ^ d * (N : ℚ)
        = |(L₁ - L₂) * (N : ℚ) ^ d| * (N : ℚ) := by rw [abs_mul, abs_of_pos hNd_pos]
      _ ≤ (|f N - L₂ * (N : ℚ) ^ d| + |f N - L₁ * (N : ℚ) ^ d|) * (N : ℚ) := by
          rw [heq]; gcongr; exact abs_sub _ _
      _ = |f N - L₂ * (N : ℚ) ^ d| * (N : ℚ) + |f N - L₁ * (N : ℚ) ^ d| * (N : ℚ) := by ring
      _ ≤ C₂ * (N : ℚ) ^ d + C₁ * (N : ℚ) ^ d := add_le_add hb2 hb1
      _ = (C₁ + C₂) * (N : ℚ) ^ d := by ring
  have hle : |L₁ - L₂| * (N : ℚ) ≤ C₁ + C₂ :=
    le_of_mul_le_mul_right (by linarith : |L₁ - L₂| * (N : ℚ) * (N : ℚ) ^ d ≤ (C₁ + C₂) * (N : ℚ) ^ d) hNd_pos
  have hgt : |C₁| + |C₂| + 1 < |L₁ - L₂| * (N : ℚ) := by
    have := (div_lt_iff₀ hpos).mp hN_gt; linarith
  have hc : C₁ + C₂ ≤ |C₁| + |C₂| := add_le_add (le_abs_self C₁) (le_abs_self C₂)
  linarith

lemma HasLead_congr (d : ℕ) (f g : ℕ → ℚ) (L : ℚ) (hfg : ∀ M, 1 ≤ M → f M = g M)
    (hf : HasLead d f L) : HasLead d g L := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C, fun M hM => by rw [← hfg M hM]; exact hC M hM⟩

lemma HasLead_zero_of_bound (d : ℕ) (f : ℕ → ℚ)
    (h : ∃ C : ℚ, ∀ M : ℕ, 1 ≤ M → |f M| * (M : ℚ) ≤ C * (M : ℚ) ^ d) : HasLead d f 0 := by
  rcases h with ⟨C, hC⟩
  exact ⟨C, fun M hM => by simpa using hC M hM⟩

lemma HasLead_zero_of_le_pow (d : ℕ) (f : ℕ → ℚ) (C : ℚ)
    (h : ∀ M : ℕ, 1 ≤ M → |f M| ≤ C * (M : ℚ) ^ d) : HasLead (d + 1) f 0 := by
  refine HasLead_zero_of_bound (d + 1) f ⟨C, fun M hM => ?_⟩
  calc |f M| * (M : ℚ) ≤ (C * (M : ℚ) ^ d) * (M : ℚ) := mul_le_mul_of_nonneg_right (h M hM) (by positivity)
    _ = C * (M : ℚ) ^ (d + 1) := by rw [pow_succ]; ring

lemma HasLead_bound (d : ℕ) (f : ℕ → ℚ) (L : ℚ) (hf : HasLead d f L) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ M : ℕ, 1 ≤ M → |f M| ≤ B * (M : ℚ) ^ d := by
  rcases hf with ⟨C, hC⟩
  refine ⟨|C| + |L|, add_nonneg (abs_nonneg C) (abs_nonneg L), fun M hM => ?_⟩
  have hMd : (0 : ℚ) ≤ (M : ℚ) ^ d := pow_nonneg (Nat.cast_nonneg M) d
  have hM1 : (1 : ℚ) ≤ (M : ℚ) := Nat.one_le_cast.mpr hM
  have h1 : |f M - L * (M : ℚ) ^ d| ≤ |C| * (M : ℚ) ^ d := by
    have ha : |f M - L * (M : ℚ) ^ d| ≤ |f M - L * (M : ℚ) ^ d| * (M : ℚ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hM1 (abs_nonneg (f M - L * (M : ℚ) ^ d))
    have hb : C * (M : ℚ) ^ d ≤ |C| * (M : ℚ) ^ d :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hMd
    exact le_trans (le_trans ha (hC M hM)) hb
  have h2 : |f M| ≤ |f M - L * (M : ℚ) ^ d| + |L * (M : ℚ) ^ d| := by
    have hadd : f M = (f M - L * (M : ℚ) ^ d) + L * (M : ℚ) ^ d := by ring
    conv_lhs => rw [hadd]
    exact abs_add_le _ _
  have h3 : |L * (M : ℚ) ^ d| = |L| * (M : ℚ) ^ d := by
    rw [abs_mul, abs_of_nonneg hMd]
  rw [h3] at h2
  have h4 : |f M - L * (M : ℚ) ^ d| + |L| * (M : ℚ) ^ d ≤ |C| * (M : ℚ) ^ d + |L| * (M : ℚ) ^ d :=
    add_le_add h1 (le_refl _)
  have h5 : |C| * (M : ℚ) ^ d + |L| * (M : ℚ) ^ d = (|C| + |L|) * (M : ℚ) ^ d := (add_mul _ _ _).symm
  exact h5 ▸ le_trans h2 h4

lemma HasLead_add (d : ℕ) (f g : ℕ → ℚ) (L₁ L₂ : ℚ)
    (hf : HasLead d f L₁) (hg : HasLead d g L₂) :
    HasLead d (fun M => f M + g M) (L₁ + L₂) := by
  rcases hf with ⟨C₁, hC₁⟩; rcases hg with ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂, fun M hM => ?_⟩
  have heq : f M + g M - (L₁ + L₂) * (M : ℚ) ^ d =
      (f M - L₁ * (M : ℚ) ^ d) + (g M - L₂ * (M : ℚ) ^ d) := by ring
  calc |f M + g M - (L₁ + L₂) * (M : ℚ) ^ d| * (M : ℚ)
      ≤ (|f M - L₁ * (M : ℚ) ^ d| + |g M - L₂ * (M : ℚ) ^ d|) * (M : ℚ) := by
        rw [heq]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ = |f M - L₁ * (M : ℚ) ^ d| * (M : ℚ) + |g M - L₂ * (M : ℚ) ^ d| * (M : ℚ) := by ring
    _ ≤ C₁ * (M : ℚ) ^ d + C₂ * (M : ℚ) ^ d := add_le_add (hC₁ M hM) (hC₂ M hM)
    _ = (C₁ + C₂) * (M : ℚ) ^ d := by ring

lemma HasLead_const_mul (d : ℕ) (c : ℚ) (f : ℕ → ℚ) (L : ℚ) (hf : HasLead d f L) :
    HasLead d (fun M => c * f M) (c * L) := by
  rcases hf with ⟨C, hC⟩
  refine ⟨|c| * max C 0, fun M hM => ?_⟩
  have heq : c * f M - c * L * (M : ℚ) ^ d = c * (f M - L * (M : ℚ) ^ d) := by ring
  rw [heq, abs_mul, mul_assoc]
  have h1 : |f M - L * (M : ℚ) ^ d| * (M : ℚ) ≤ max C 0 * (M : ℚ) ^ d :=
    le_trans (hC M hM) (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  calc |c| * (|f M - L * (M : ℚ) ^ d| * (M : ℚ))
      ≤ |c| * (max C 0 * (M : ℚ) ^ d) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = |c| * max C 0 * (M : ℚ) ^ d := by ring

lemma HasLead_sub (d : ℕ) (f g : ℕ → ℚ) (L₁ L₂ : ℚ)
    (hf : HasLead d f L₁) (hg : HasLead d g L₂) :
    HasLead d (fun M => f M - g M) (L₁ - L₂) := by
  have h := HasLead_add d f (fun M => (-1) * g M) L₁ ((-1) * L₂) hf (HasLead_const_mul d (-1) g L₂ hg)
  have h' : HasLead d (fun M => f M + (-1) * g M) (L₁ - L₂) := by simpa [sub_eq_add_neg] using h
  exact HasLead_congr d _ _ _ (fun M _ => by ring) h'

lemma HasLead_mul (d₁ d₂ : ℕ) (f g : ℕ → ℚ) (L₁ L₂ : ℚ)
    (hf : HasLead d₁ f L₁) (hg : HasLead d₂ g L₂) :
    HasLead (d₁ + d₂) (fun M => f M * g M) (L₁ * L₂) := by
  rcases hf with ⟨C₁, hC₁⟩; rcases hg with ⟨C₂, hC₂⟩
  rcases HasLead_bound d₂ g L₂ ⟨C₂, hC₂⟩ with ⟨B₂, _, hB₂⟩
  refine ⟨max C₁ 0 * B₂ + |L₁| * max C₂ 0, fun M hM => ?_⟩
  set mQ : ℚ := (M : ℚ)
  have hm0 : 0 ≤ mQ := Nat.cast_nonneg M
  have hMd1 : 0 ≤ mQ ^ d₁ := pow_nonneg hm0 d₁
  have hMd2 : 0 ≤ mQ ^ d₂ := pow_nonneg hm0 d₂
  have h1 : |f M - L₁ * mQ ^ d₁| * mQ ≤ max C₁ 0 * mQ ^ d₁ :=
    le_trans (hC₁ M hM) (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hMd1)
  have h2 : |g M - L₂ * mQ ^ d₂| * mQ ≤ max C₂ 0 * mQ ^ d₂ :=
    le_trans (hC₂ M hM) (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hMd2)
  have hpow : mQ ^ (d₁ + d₂) = mQ ^ d₁ * mQ ^ d₂ := pow_add mQ d₁ d₂
  have heq : f M * g M - L₁ * L₂ * mQ ^ (d₁ + d₂) =
      (f M - L₁ * mQ ^ d₁) * g M + L₁ * mQ ^ d₁ * (g M - L₂ * mQ ^ d₂) := by
    rw [hpow]; ring
  have htri : |f M * g M - L₁ * L₂ * mQ ^ (d₁ + d₂)| ≤
      |(f M - L₁ * mQ ^ d₁) * g M| + |L₁ * mQ ^ d₁ * (g M - L₂ * mQ ^ d₂)| := by
    rw [heq]; exact abs_add_le _ _
  have hstep1 : |f M * g M - L₁ * L₂ * mQ ^ (d₁ + d₂)| * mQ ≤
      (|f M - L₁ * mQ ^ d₁| * mQ) * |g M| +
      (|L₁| * mQ ^ d₁) * (|g M - L₂ * mQ ^ d₂| * mQ) := by
    have hmul := mul_le_mul_of_nonneg_right htri hm0
    have ha1 : |(f M - L₁ * mQ ^ d₁) * g M| = |f M - L₁ * mQ ^ d₁| * |g M| := abs_mul _ _
    have ha2 : |L₁ * mQ ^ d₁ * (g M - L₂ * mQ ^ d₂)| = |L₁| * mQ ^ d₁ * |g M - L₂ * mQ ^ d₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hMd1]
    rw [ha1, ha2] at hmul
    have hr : (|f M - L₁ * mQ ^ d₁| * |g M| + |L₁| * mQ ^ d₁ * |g M - L₂ * mQ ^ d₂|) * mQ =
        (|f M - L₁ * mQ ^ d₁| * mQ) * |g M| +
        (|L₁| * mQ ^ d₁) * (|g M - L₂ * mQ ^ d₂| * mQ) := by ring
    exact hr ▸ hmul
  have ht1 : (|f M - L₁ * mQ ^ d₁| * mQ) * |g M| ≤ (max C₁ 0 * mQ ^ d₁) * (B₂ * mQ ^ d₂) :=
    mul_le_mul h1 (hB₂ M hM) (abs_nonneg (g M)) (mul_nonneg (le_max_right C₁ 0) hMd1)
  have ht2 : (|L₁| * mQ ^ d₁) * (|g M - L₂ * mQ ^ d₂| * mQ) ≤
      (|L₁| * mQ ^ d₁) * (max C₂ 0 * mQ ^ d₂) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg L₁) hMd1)
  have hstep2 := le_trans hstep1 (add_le_add ht1 ht2)
  have hfinal : (max C₁ 0 * mQ ^ d₁) * (B₂ * mQ ^ d₂) +
      (|L₁| * mQ ^ d₁) * (max C₂ 0 * mQ ^ d₂) =
      (max C₁ 0 * B₂ + |L₁| * max C₂ 0) * mQ ^ (d₁ + d₂) := by
    rw [hpow]; ring
  exact hfinal ▸ hstep2

lemma HasLead_descFactorial (N : ℕ) : HasLead N (fun M => (M.descFactorial N : ℚ)) 1 := by
  induction N with
  | zero =>
    refine ⟨0, fun M _ => ?_⟩; simp
  | succ N ih =>
    have hsub : HasLead 1 (fun M => ((M - N : ℕ) : ℚ)) 1 := by
      refine ⟨(N : ℚ), fun M _ => ?_⟩
      rw [one_mul, pow_one]
      have hdiff : |((M - N : ℕ) : ℚ) - (M : ℚ)| ≤ (N : ℚ) := by
        by_cases h : N ≤ M
        · rw [Nat.cast_sub h]; have : (M : ℚ) - (N : ℚ) - (M : ℚ) = -(N : ℚ) := by ring
          rw [this, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
        · have h0 : M - N = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
          rw [h0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
          exact Nat.cast_le.mpr (le_of_not_ge h)
      exact mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg M)
    have hmul := HasLead_mul 1 N _ _ 1 1 hsub ih
    rw [one_mul, Nat.add_comm 1 N] at hmul
    refine HasLead_congr (N + 1) _ _ 1 (fun M _ => ?_) hmul
    rw [Nat.descFactorial_succ, Nat.cast_mul]

lemma HasLead_choose (N : ℕ) :
    HasLead N (fun M => (M.choose N : ℚ)) (1 / (N.factorial : ℚ)) := by
  have h := HasLead_const_mul N (1 / (N.factorial : ℚ)) _ 1 (HasLead_descFactorial N)
  rw [mul_one] at h
  refine HasLead_congr N _ _ _ (fun M _ => ?_) h
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have heq : (M.descFactorial N : ℚ) = (N.factorial : ℚ) * (M.choose N : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M N
  rw [heq]; field_simp

/-! ### Elementary Faulhaber power sum estimate & HasLead_sum_range -/

lemma sum_range_pow_bound (k : ℕ) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ M t : ℕ, 1 ≤ M → t ≤ M →
      |(∑ u ∈ Finset.range t, (u : ℚ) ^ k) - (t : ℚ) ^ (k + 1) / ((k : ℚ) + 1)| ≤ C * (M : ℚ) ^ k := by
  refine ⟨(2 : ℚ) ^ (k + 1), by positivity, fun M t hM ht => ?_⟩
  have htel : (t : ℚ) ^ (k + 1) = ∑ u ∈ Finset.range t, (((u : ℚ) + 1) ^ (k + 1) - (u : ℚ) ^ (k + 1)) := by
    have h := Finset.sum_range_sub (fun u : ℕ => (u : ℚ) ^ (k + 1)) t
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  have hbin : ∀ u : ℕ, ((u : ℚ) + 1) ^ (k + 1) - (u : ℚ) ^ (k + 1) =
      ((k : ℚ) + 1) * (u : ℚ) ^ k + ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (u : ℚ) ^ j := by
    intro u
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [one_pow, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right,
      Nat.cast_add, mul_one]
    ring
  have hsum : (t : ℚ) ^ (k + 1) - ((k : ℚ) + 1) * (∑ u ∈ Finset.range t, (u : ℚ) ^ k) =
      ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j) := by
    rw [htel]
    have h1 : ∑ u ∈ Finset.range t, (((u : ℚ) + 1) ^ (k + 1) - (u : ℚ) ^ (k + 1)) =
        ((k : ℚ) + 1) * (∑ u ∈ Finset.range t, (u : ℚ) ^ k) +
        ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j) := by
      simp_rw [hbin, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1
      apply Finset.sum_congr rfl; intro j _; rw [← Finset.mul_sum]
    linarith
  have hpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have h1le : (1 : ℚ) ≤ (k : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) k]
  have hrem_nonneg : 0 ≤ ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j) := by
    apply Finset.sum_nonneg; intro j _; apply mul_nonneg (Nat.cast_nonneg _)
    apply Finset.sum_nonneg; intro u _; positivity
  have hrem_le : ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j) ≤
      (2 : ℚ) ^ (k + 1) * (M : ℚ) ^ k := by
    have hM1 : (1 : ℚ) ≤ (M : ℚ) := Nat.one_le_cast.mpr hM
    have hterm : ∀ j ∈ Finset.range k,
        ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j) ≤
          ((k + 1).choose j : ℚ) * (M : ℚ) ^ k := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc ∑ u ∈ Finset.range t, (u : ℚ) ^ j
          ≤ ∑ _u ∈ Finset.range t, (M : ℚ) ^ j := by
            apply Finset.sum_le_sum; intro u hu
            exact pow_le_pow_left₀ (Nat.cast_nonneg u)
              (Nat.cast_le.mpr (le_trans (le_of_lt (Finset.mem_range.mp hu)) ht)) j
        _ = (t : ℚ) * (M : ℚ) ^ j := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (M : ℚ) * (M : ℚ) ^ j := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
        _ = (M : ℚ) ^ (j + 1) := by rw [pow_succ']
        _ ≤ (M : ℚ) ^ k := pow_le_pow_right₀ hM1 (by omega)
    calc ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j)
        ≤ ∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (M : ℚ) ^ k := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ)) * (M : ℚ) ^ k := by rw [Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℚ)) * (M : ℚ) ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
          · intro j _ _; exact Nat.cast_nonneg _
      _ = (2 : ℚ) ^ (k + 1) * (M : ℚ) ^ k := by
          have h2 : ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℚ) = (2 : ℚ) ^ (k + 1) := by
            exact_mod_cast Nat.sum_range_choose (k + 1)
          rw [h2]
  have hdiff : |(∑ u ∈ Finset.range t, (u : ℚ) ^ k) - (t : ℚ) ^ (k + 1) / ((k : ℚ) + 1)| =
      (∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j)) / ((k : ℚ) + 1) := by
    have heq : (∑ u ∈ Finset.range t, (u : ℚ) ^ k) - (t : ℚ) ^ (k + 1) / ((k : ℚ) + 1) =
        -((∑ j ∈ Finset.range k, ((k + 1).choose j : ℚ) * (∑ u ∈ Finset.range t, (u : ℚ) ^ j)) / ((k : ℚ) + 1)) := by
      have hne : ((k : ℚ) + 1) ≠ 0 := ne_of_gt hpos
      field_simp; linarith
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hrem_nonneg (le_of_lt hpos))]
  rw [hdiff]
  calc _ ≤ ((2 : ℚ) ^ (k + 1) * (M : ℚ) ^ k) / ((k : ℚ) + 1) :=
        div_le_div_of_nonneg_right hrem_le (le_of_lt hpos)
    _ ≤ ((2 : ℚ) ^ (k + 1) * (M : ℚ) ^ k) / 1 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1le
    _ = (2 : ℚ) ^ (k + 1) * (M : ℚ) ^ k := div_one _

lemma HasLead_sum_range (d : ℕ) (hd : 1 ≤ d) (f : ℕ → ℚ) (L : ℚ) (hf : HasLead d f L) :
    HasLead (d + 1) (fun M => ∑ t ∈ Finset.range M, f t) (L / ((d : ℚ) + 1)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rcases hf with ⟨C, hC⟩
  rcases sum_range_pow_bound (d' + 1) with ⟨Cp, hCp0, hCp⟩
  refine ⟨|f 0| + max C 0 + |L| * Cp, fun M hM => ?_⟩
  have hM0 : (0 : ℚ) ≤ (M : ℚ) := by positivity
  have hM1 : (1 : ℚ) ≤ (M : ℚ) := Nat.one_le_cast.mpr hM
  have hsplit : ∑ t ∈ Finset.range M, (f t - L * (t : ℚ) ^ (d' + 1)) =
      f 0 + ∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1)) := by
    have h0 : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d'), mul_zero, sub_zero]
    congr 1
    apply Finset.sum_congr
    · ext t; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    · intro _ _; rfl
  have herr_0 : |f 0| * (M : ℚ) ≤ |f 0| * (M : ℚ) ^ (d' + 2) := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc (M : ℚ) = (M : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (M : ℚ) ^ (d' + 2) := pow_le_pow_right₀ hM1 (by omega)
  have herr_Ico : |∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1))| * (M : ℚ) ≤
      max C 0 * (M : ℚ) ^ (d' + 2) := by
    have h1 : ∀ t ∈ Finset.Ico 1 M, |f t - L * (t : ℚ) ^ (d' + 1)| ≤ max C 0 * (M : ℚ) ^ d' := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
      have htM : t < M := (Finset.mem_Ico.mp ht).2
      have htpos : (0 : ℚ) < (t : ℚ) := by positivity
      have hmax : |f t - L * (t : ℚ) ^ (d' + 1)| * (t : ℚ) ≤ (max C 0 * (t : ℚ) ^ d') * (t : ℚ) :=
        calc |f t - L * (t : ℚ) ^ (d' + 1)| * (t : ℚ)
            ≤ C * (t : ℚ) ^ (d' + 1) := hC t ht1
          _ ≤ max C 0 * (t : ℚ) ^ (d' + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = (max C 0 * (t : ℚ) ^ d') * (t : ℚ) := by rw [pow_succ]; ring
      have hdiv : |f t - L * (t : ℚ) ^ (d' + 1)| ≤ max C 0 * (t : ℚ) ^ d' :=
        le_of_mul_le_mul_right hmax htpos
      exact le_trans hdiv (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.cast_le.mpr (le_of_lt htM)) d') (le_max_right _ _))
    calc |∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1))| * (M : ℚ)
        ≤ (∑ t ∈ Finset.Ico 1 M, |f t - L * (t : ℚ) ^ (d' + 1)|) * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hM0
      _ ≤ (∑ _t ∈ Finset.Ico 1 M, (max C 0 * (M : ℚ) ^ d')) * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum h1) hM0
      _ = ((M - 1 : ℕ) : ℚ) * (max C 0 * (M : ℚ) ^ d') * (M : ℚ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (M : ℚ) * (max C 0 * (M : ℚ) ^ d') * (M : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ hM0
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M 1)) (by positivity)
      _ = max C 0 * (M : ℚ) ^ (d' + 2) := by rw [pow_succ, pow_succ]; ring
  have herr_pow : |L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) -
      (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1))| * (M : ℚ) ≤ |L| * Cp * (M : ℚ) ^ (d' + 2) := by
    rw [abs_mul]
    have hb := hCp M M hM (le_refl M)
    calc |L| * |(∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1)| * (M : ℚ)
        ≤ |L| * (Cp * (M : ℚ) ^ (d' + 1)) * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg L)) hM0
      _ = |L| * Cp * (M : ℚ) ^ (d' + 2) := by rw [pow_succ]; ring
  have hdecomp : (∑ t ∈ Finset.range M, f t) - L / (((d' + 1 : ℕ) : ℚ) + 1) * (M : ℚ) ^ (d' + 2) =
      f 0 + (∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1))) +
      L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1)) := by
    rw [← hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hdecomp]
  have htri : |f 0 + ∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1)) +
          L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1))| ≤
      |f 0| + |∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1))| +
          |L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1))| := by
    have t1 := abs_add_le (f 0 + ∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1)))
        (L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1)))
    have t2 := abs_add_le (f 0) (∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1)))
    linarith
  calc |f 0 + ∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1)) +
          L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1))| * (M : ℚ)
      ≤ (|f 0| + |∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1))| +
          |L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1))|) * (M : ℚ) :=
        mul_le_mul_of_nonneg_right htri hM0
    _ = |f 0| * (M : ℚ) + |∑ t ∈ Finset.Ico 1 M, (f t - L * (t : ℚ) ^ (d' + 1))| * (M : ℚ) +
        |L * ((∑ t ∈ Finset.range M, (t : ℚ) ^ (d' + 1)) - (M : ℚ) ^ (d' + 2) / (((d' + 1 : ℕ) : ℚ) + 1))| * (M : ℚ) := by ring
    _ ≤ |f 0| * (M : ℚ) ^ (d' + 2) + max C 0 * (M : ℚ) ^ (d' + 2) + |L| * Cp * (M : ℚ) ^ (d' + 2) :=
        add_le_add (add_le_add herr_0 herr_Ico) herr_pow
    _ = (|f 0| + max C 0 + |L| * Cp) * (M : ℚ) ^ (d' + 2) := by ring

/-! ### HasPolyLead combinators -/

lemma poly_abs_bound (p : ℚ[X]) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ x : ℚ, 0 ≤ x → x ≤ 1 → |p.eval x| ≤ B := by
  refine ⟨∑ k ∈ p.support, |p.coeff k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun x hx0 hx1 => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc |p.sum fun k a => a * x ^ k|
      ≤ ∑ k ∈ p.support, |p.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ p.support, |p.coeff k| := by
        apply Finset.sum_le_sum; intro k _
        rw [abs_mul, abs_pow, abs_of_nonneg hx0]
        have hxpow : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
        calc |p.coeff k| * x ^ k ≤ |p.coeff k| * 1 := mul_le_mul_of_nonneg_left hxpow (abs_nonneg _)
          _ = |p.coeff k| := mul_one _

lemma HasPolyLead_congr (d : ℕ) (F G : ℕ → ℕ → ℚ) (p : ℚ[X])
    (hFG : ∀ M t, 1 ≤ M → t < M → F M t = G M t)
    (hF : HasPolyLead d F p) : HasPolyLead d G p := by
  rcases hF with ⟨C, hC⟩
  exact ⟨C, fun M t hM ht => by rw [← hFG M t hM ht]; exact hC M t hM ht⟩

lemma HasPolyLead_const (c : ℚ) : HasPolyLead 0 (fun _ _ => c) (C c) := by
  refine ⟨0, fun M t _ _ => ?_⟩; simp

lemma HasPolyLead_one : HasPolyLead 0 (fun _ _ => (1 : ℚ)) 1 := by
  simpa using HasPolyLead_const 1

lemma HasPolyLead_bound (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ M t : ℕ, 1 ≤ M → t < M → |F M t| ≤ B * (M : ℚ) ^ d := by
  rcases hF with ⟨C, hC⟩
  rcases poly_abs_bound p with ⟨Bp, hBp0, hBp⟩
  refine ⟨|C| + Bp, by positivity, fun M t hM ht => ?_⟩
  have hMd : (0 : ℚ) ≤ (M : ℚ) ^ d := by positivity
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  have hM1 : (1 : ℚ) ≤ (M : ℚ) := Nat.one_le_cast.mpr hM
  have hx0 : 0 ≤ (t : ℚ) / (M : ℚ) := div_nonneg (Nat.cast_nonneg t) (le_of_lt hMpos)
  have hx1 : (t : ℚ) / (M : ℚ) ≤ 1 := (div_le_one hMpos).mpr (Nat.cast_le.mpr (le_of_lt ht))
  have h1 : |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| ≤ |C| * (M : ℚ) ^ d := by
    have hle := hC M t hM ht
    have h2 : |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| * 1 ≤
        |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ) :=
      mul_le_mul_of_nonneg_left hM1 (abs_nonneg _)
    have h3 : C * (M : ℚ) ^ d ≤ |C| * (M : ℚ) ^ d := mul_le_mul_of_nonneg_right (le_abs_self C) hMd
    linarith
  calc |F M t|
      = |(F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))) + (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| := by ring_nf
    _ ≤ |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| + |(M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| := abs_add_le _ _
    _ = |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| + (M : ℚ) ^ d * |p.eval ((t : ℚ) / (M : ℚ))| := by
        rw [abs_mul, abs_of_nonneg hMd]
    _ ≤ |C| * (M : ℚ) ^ d + (M : ℚ) ^ d * Bp := add_le_add h1 (mul_le_mul_of_nonneg_left (hBp _ hx0 hx1) hMd)
    _ = (|C| + Bp) * (M : ℚ) ^ d := by ring

lemma HasPolyLead_add (d : ℕ) (F G : ℕ → ℕ → ℚ) (p q : ℚ[X])
    (hF : HasPolyLead d F p) (hG : HasPolyLead d G q) :
    HasPolyLead d (fun M t => F M t + G M t) (p + q) := by
  rcases hF with ⟨C₁, hC₁⟩; rcases hG with ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂, fun M t hM ht => ?_⟩
  have heq : F M t + G M t - (M : ℚ) ^ d * (p + q).eval ((t : ℚ) / (M : ℚ)) =
      (F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))) +
      (G M t - (M : ℚ) ^ d * q.eval ((t : ℚ) / (M : ℚ))) := by rw [eval_add]; ring
  calc |F M t + G M t - (M : ℚ) ^ d * (p + q).eval ((t : ℚ) / (M : ℚ))| * (M : ℚ)
      ≤ (|F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| +
          |G M t - (M : ℚ) ^ d * q.eval ((t : ℚ) / (M : ℚ))|) * (M : ℚ) := by
        rw [heq]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ = |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ) +
        |G M t - (M : ℚ) ^ d * q.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ) := by ring
    _ ≤ C₁ * (M : ℚ) ^ d + C₂ * (M : ℚ) ^ d := add_le_add (hC₁ M t hM ht) (hC₂ M t hM ht)
    _ = (C₁ + C₂) * (M : ℚ) ^ d := by ring

lemma HasPolyLead_const_mul (d : ℕ) (c : ℚ) (F : ℕ → ℕ → ℚ) (p : ℚ[X])
    (hF : HasPolyLead d F p) : HasPolyLead d (fun M t => c * F M t) (C c * p) := by
  rcases hF with ⟨Cf, hCf⟩
  refine ⟨|c| * max Cf 0, fun M t hM ht => ?_⟩
  have heq : c * F M t - (M : ℚ) ^ d * (C c * p).eval ((t : ℚ) / (M : ℚ)) =
      c * (F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))) := by rw [eval_mul, eval_C]; ring
  rw [heq, abs_mul, mul_assoc]
  have h1 : |F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ) ≤ max Cf 0 * (M : ℚ) ^ d :=
    le_trans (hCf M t hM ht) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  calc |c| * (|F M t - (M : ℚ) ^ d * p.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ))
      ≤ |c| * (max Cf 0 * (M : ℚ) ^ d) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ = |c| * max Cf 0 * (M : ℚ) ^ d := by ring

lemma HasPolyLead_sub (d : ℕ) (F G : ℕ → ℕ → ℚ) (p q : ℚ[X])
    (hF : HasPolyLead d F p) (hG : HasPolyLead d G q) :
    HasPolyLead d (fun M t => F M t - G M t) (p - q) := by
  have h := HasPolyLead_add d F (fun M t => (-1) * G M t) p (C (-1) * q) hF (HasPolyLead_const_mul d (-1) G q hG)
  have hp : p + C (-1 : ℚ) * q = p - q := by simp [sub_eq_add_neg]
  rw [hp] at h
  exact HasPolyLead_congr d _ _ _ (fun M t _ _ => by ring) h

lemma HasPolyLead_neg (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasPolyLead d (fun M t => -F M t) (-p) := by
  have h := HasPolyLead_const_mul d (-1) F p hF
  have hp : C (-1 : ℚ) * p = -p := by simp
  rw [hp] at h
  exact HasPolyLead_congr d _ _ _ (fun M t _ _ => by ring) h

lemma HasPolyLead_mul (d₁ d₂ : ℕ) (F G : ℕ → ℕ → ℚ) (p q : ℚ[X])
    (hF : HasPolyLead d₁ F p) (hG : HasPolyLead d₂ G q) :
    HasPolyLead (d₁ + d₂) (fun M t => F M t * G M t) (p * q) := by
  rcases hF with ⟨C₁, hC₁⟩; rcases hG with ⟨C₂, hC₂⟩
  rcases HasPolyLead_bound d₂ G q ⟨C₂, hC₂⟩ with ⟨B₂, hB₂0, hB₂⟩
  rcases poly_abs_bound p with ⟨Bp, hBp0, hBp⟩
  refine ⟨max C₁ 0 * B₂ + Bp * max C₂ 0, fun M t hM ht => ?_⟩
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  have hMd1 : (0 : ℚ) ≤ (M : ℚ) ^ d₁ := by positivity
  have hMd2 : (0 : ℚ) ≤ (M : ℚ) ^ d₂ := by positivity
  have hx0 : 0 ≤ (t : ℚ) / (M : ℚ) := div_nonneg (Nat.cast_nonneg t) (le_of_lt hMpos)
  have hx1 : (t : ℚ) / (M : ℚ) ≤ 1 := (div_le_one hMpos).mpr (Nat.cast_le.mpr (le_of_lt ht))
  have h1 : |F M t - (M : ℚ) ^ d₁ * p.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ) ≤ max C₁ 0 * (M : ℚ) ^ d₁ :=
    le_trans (hC₁ M t hM ht) (mul_le_mul_of_nonneg_right (le_max_left _ _) hMd1)
  have h2 : |G M t - (M : ℚ) ^ d₂ * q.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ) ≤ max C₂ 0 * (M : ℚ) ^ d₂ :=
    le_trans (hC₂ M t hM ht) (mul_le_mul_of_nonneg_right (le_max_left _ _) hMd2)
  have heq : F M t * G M t - (M : ℚ) ^ (d₁ + d₂) * (p * q).eval ((t : ℚ) / (M : ℚ)) =
      (F M t - (M : ℚ) ^ d₁ * p.eval ((t : ℚ) / (M : ℚ))) * G M t +
      (M : ℚ) ^ d₁ * p.eval ((t : ℚ) / (M : ℚ)) * (G M t - (M : ℚ) ^ d₂ * q.eval ((t : ℚ) / (M : ℚ))) := by
    rw [eval_mul, pow_add]; ring
  calc |F M t * G M t - (M : ℚ) ^ (d₁ + d₂) * (p * q).eval ((t : ℚ) / (M : ℚ))| * (M : ℚ)
      ≤ (|(F M t - (M : ℚ) ^ d₁ * p.eval ((t : ℚ) / (M : ℚ))) * G M t| +
          |(M : ℚ) ^ d₁ * p.eval ((t : ℚ) / (M : ℚ)) * (G M t - (M : ℚ) ^ d₂ * q.eval ((t : ℚ) / (M : ℚ)))|) * (M : ℚ) := by
        rw [heq]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (le_of_lt hMpos)
    _ = (|F M t - (M : ℚ) ^ d₁ * p.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ)) * |G M t| +
        (M : ℚ) ^ d₁ * |p.eval ((t : ℚ) / (M : ℚ))| * (|G M t - (M : ℚ) ^ d₂ * q.eval ((t : ℚ) / (M : ℚ))| * (M : ℚ)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hMd1]; ring
    _ ≤ (max C₁ 0 * (M : ℚ) ^ d₁) * (B₂ * (M : ℚ) ^ d₂) +
        (M : ℚ) ^ d₁ * Bp * (max C₂ 0 * (M : ℚ) ^ d₂) := by
        apply add_le_add
        · exact mul_le_mul h1 (hB₂ M t hM ht) (abs_nonneg _) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left (hBp _ hx0 hx1) hMd1) h2 (by positivity) (by positivity)
    _ = (max C₁ 0 * B₂ + Bp * max C₂ 0) * (M : ℚ) ^ (d₁ + d₂) := by rw [pow_add]; ring

lemma sum_range_poly_bound (p : ℚ[X]) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ M t : ℕ, 1 ≤ M → t ≤ M →
      |(∑ u ∈ Finset.range t, p.eval ((u : ℚ) / (M : ℚ))) -
        (M : ℚ) * (pint0 p).eval ((t : ℚ) / (M : ℚ))| ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨Cp, hCp0, hCp⟩; rcases hq with ⟨Cq, hCq0, hCq⟩
    refine ⟨Cp + Cq, by positivity, fun M t hM ht => ?_⟩
    have heq : (∑ u ∈ Finset.range t, (p + q).eval ((u : ℚ) / (M : ℚ))) -
        (M : ℚ) * (pint0 (p + q)).eval ((t : ℚ) / (M : ℚ)) =
        ((∑ u ∈ Finset.range t, p.eval ((u : ℚ) / (M : ℚ))) - (M : ℚ) * (pint0 p).eval ((t : ℚ) / (M : ℚ))) +
        ((∑ u ∈ Finset.range t, q.eval ((u : ℚ) / (M : ℚ))) - (M : ℚ) * (pint0 q).eval ((t : ℚ) / (M : ℚ))) := by
      simp_rw [eval_add, Finset.sum_add_distrib, pint0_add, eval_add]; ring
    rw [heq]
    exact le_trans (abs_add_le _ _) (add_le_add (hCp M t hM ht) (hCq M t hM ht))
  | monomial k a =>
    rcases sum_range_pow_bound k with ⟨Ck, hCk0, hCk⟩
    refine ⟨|a| * Ck, by positivity, fun M t hM ht => ?_⟩
    have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
    have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
    have hMkpos : (0 : ℚ) < (M : ℚ) ^ k := by positivity
    have hsum : ∑ u ∈ Finset.range t, (monomial k a).eval ((u : ℚ) / (M : ℚ)) =
        a * (∑ u ∈ Finset.range t, (u : ℚ) ^ k) / (M : ℚ) ^ k := by
      simp_rw [eval_monomial, div_pow, ← mul_div_assoc, ← Finset.sum_div, ← Finset.mul_sum]
    have hint : (M : ℚ) * (pint0 (monomial k a)).eval ((t : ℚ) / (M : ℚ)) =
        a * ((t : ℚ) ^ (k + 1) / ((k : ℚ) + 1)) / (M : ℚ) ^ k := by
      rw [pint0_monomial, eval_mul, eval_C, eval_pow, eval_X, div_pow, pow_succ]
      field_simp; rw [pow_succ]; ring
    rw [hsum, hint]
    have hsub : a * (∑ u ∈ Finset.range t, (u : ℚ) ^ k) / (M : ℚ) ^ k -
        a * ((t : ℚ) ^ (k + 1) / ((k : ℚ) + 1)) / (M : ℚ) ^ k =
        a * ((∑ u ∈ Finset.range t, (u : ℚ) ^ k) - (t : ℚ) ^ (k + 1) / ((k : ℚ) + 1)) / (M : ℚ) ^ k := by ring
    rw [hsub, abs_div, abs_mul, abs_of_pos hMkpos]
    calc |a| * |(∑ u ∈ Finset.range t, (u : ℚ) ^ k) - (t : ℚ) ^ (k + 1) / ((k : ℚ) + 1)| / (M : ℚ) ^ k
        ≤ |a| * (Ck * (M : ℚ) ^ k) / (M : ℚ) ^ k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hCk M t hM ht) (abs_nonneg a)) (le_of_lt hMkpos)
      _ = |a| * Ck := by field_simp

lemma HasPolyLead_sum_range (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasPolyLead (d + 1) (fun M t => ∑ u ∈ Finset.range t, F M u) (pint0 p) := by
  rcases hF with ⟨Cf, hCf⟩
  rcases sum_range_poly_bound p with ⟨Cp, hCp0, hCp⟩
  refine ⟨max Cf 0 + Cp, fun M t hM ht => ?_⟩
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  have hMd : (0 : ℚ) ≤ (M : ℚ) ^ d := by positivity
  have h1 : |∑ u ∈ Finset.range t, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| * (M : ℚ) ≤
      max Cf 0 * (M : ℚ) ^ (d + 1) := by
    have hterm : ∀ u ∈ Finset.range t,
        |F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ))| * (M : ℚ) ≤ max Cf 0 * (M : ℚ) ^ d := by
      intro u hu
      exact le_trans (hCf M u hM (lt_trans (Finset.mem_range.mp hu) ht))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hMd)
    calc |∑ u ∈ Finset.range t, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| * (M : ℚ)
        ≤ (∑ u ∈ Finset.range t, |F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ))|) * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hMpos)
      _ = ∑ u ∈ Finset.range t, (|F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ))| * (M : ℚ)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _u ∈ Finset.range t, (max Cf 0 * (M : ℚ) ^ d) := Finset.sum_le_sum hterm
      _ = (t : ℚ) * (max Cf 0 * (M : ℚ) ^ d) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (M : ℚ) * (max Cf 0 * (M : ℚ) ^ d) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt ht)) (by positivity)
      _ = max Cf 0 * (M : ℚ) ^ (d + 1) := by rw [pow_succ]; ring
  have h2 : |(M : ℚ) ^ d * ((∑ u ∈ Finset.range t, p.eval ((u : ℚ) / (M : ℚ))) -
      (M : ℚ) * (pint0 p).eval ((t : ℚ) / (M : ℚ)))| * (M : ℚ) ≤ Cp * (M : ℚ) ^ (d + 1) := by
    rw [abs_mul, abs_of_nonneg hMd]
    calc (M : ℚ) ^ d * |(∑ u ∈ Finset.range t, p.eval ((u : ℚ) / (M : ℚ))) -
            (M : ℚ) * (pint0 p).eval ((t : ℚ) / (M : ℚ))| * (M : ℚ)
        ≤ (M : ℚ) ^ d * Cp * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCp M t hM (le_of_lt ht)) hMd) (le_of_lt hMpos)
      _ = Cp * (M : ℚ) ^ (d + 1) := by rw [pow_succ]; ring
  have hdecomp : (∑ u ∈ Finset.range t, F M u) - (M : ℚ) ^ (d + 1) * (pint0 p).eval ((t : ℚ) / (M : ℚ)) =
      (∑ u ∈ Finset.range t, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))) +
      (M : ℚ) ^ d * ((∑ u ∈ Finset.range t, p.eval ((u : ℚ) / (M : ℚ))) -
        (M : ℚ) * (pint0 p).eval ((t : ℚ) / (M : ℚ))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, pow_succ]; ring
  rw [hdecomp]
  calc _ ≤ (|∑ u ∈ Finset.range t, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| +
          |(M : ℚ) ^ d * ((∑ u ∈ Finset.range t, p.eval ((u : ℚ) / (M : ℚ))) -
            (M : ℚ) * (pint0 p).eval ((t : ℚ) / (M : ℚ)))|) * (M : ℚ) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (le_of_lt hMpos)
    _ = |∑ u ∈ Finset.range t, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| * (M : ℚ) +
        |(M : ℚ) ^ d * ((∑ u ∈ Finset.range t, p.eval ((u : ℚ) / (M : ℚ))) -
          (M : ℚ) * (pint0 p).eval ((t : ℚ) / (M : ℚ)))| * (M : ℚ) := by ring
    _ ≤ max Cf 0 * (M : ℚ) ^ (d + 1) + Cp * (M : ℚ) ^ (d + 1) := add_le_add h1 h2
    _ = (max Cf 0 + Cp) * (M : ℚ) ^ (d + 1) := by ring

lemma HasPolyLead_sum_all (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasLead (d + 1) (fun M => ∑ u ∈ Finset.range M, F M u) (pint01 p) := by
  rcases hF with ⟨Cf, hCf⟩
  rcases sum_range_poly_bound p with ⟨Cp, hCp0, hCp⟩
  refine ⟨max Cf 0 + Cp, fun M hM => ?_⟩
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  have hMd : (0 : ℚ) ≤ (M : ℚ) ^ d := by positivity
  have h1 : |∑ u ∈ Finset.range M, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| * (M : ℚ) ≤
      max Cf 0 * (M : ℚ) ^ (d + 1) := by
    have hterm : ∀ u ∈ Finset.range M,
        |F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ))| * (M : ℚ) ≤ max Cf 0 * (M : ℚ) ^ d := by
      intro u hu
      exact le_trans (hCf M u hM (Finset.mem_range.mp hu))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hMd)
    calc |∑ u ∈ Finset.range M, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| * (M : ℚ)
        ≤ (∑ u ∈ Finset.range M, |F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ))|) * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hMpos)
      _ = ∑ u ∈ Finset.range M, (|F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ))| * (M : ℚ)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _u ∈ Finset.range M, (max Cf 0 * (M : ℚ) ^ d) := Finset.sum_le_sum hterm
      _ = (M : ℚ) * (max Cf 0 * (M : ℚ) ^ d) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = max Cf 0 * (M : ℚ) ^ (d + 1) := by rw [pow_succ]; ring
  have h2 : |(M : ℚ) ^ d * ((∑ u ∈ Finset.range M, p.eval ((u : ℚ) / (M : ℚ))) -
      (M : ℚ) * (pint0 p).eval ((M : ℚ) / (M : ℚ)))| * (M : ℚ) ≤ Cp * (M : ℚ) ^ (d + 1) := by
    rw [abs_mul, abs_of_nonneg hMd]
    calc (M : ℚ) ^ d * |(∑ u ∈ Finset.range M, p.eval ((u : ℚ) / (M : ℚ))) -
            (M : ℚ) * (pint0 p).eval ((M : ℚ) / (M : ℚ))| * (M : ℚ)
        ≤ (M : ℚ) ^ d * Cp * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCp M M hM (le_refl M)) hMd) (le_of_lt hMpos)
      _ = Cp * (M : ℚ) ^ (d + 1) := by rw [pow_succ]; ring
  have hMM : (M : ℚ) / (M : ℚ) = 1 := div_self (ne_of_gt hMpos)
  have hdecomp : (∑ u ∈ Finset.range M, F M u) - pint01 p * (M : ℚ) ^ (d + 1) =
      (∑ u ∈ Finset.range M, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))) +
      (M : ℚ) ^ d * ((∑ u ∈ Finset.range M, p.eval ((u : ℚ) / (M : ℚ))) -
        (M : ℚ) * (pint0 p).eval ((M : ℚ) / (M : ℚ))) := by
    rw [hMM, ← pint01, Finset.sum_sub_distrib, ← Finset.mul_sum, pow_succ]; ring
  rw [hdecomp]
  calc _ ≤ (|∑ u ∈ Finset.range M, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| +
          |(M : ℚ) ^ d * ((∑ u ∈ Finset.range M, p.eval ((u : ℚ) / (M : ℚ))) -
            (M : ℚ) * (pint0 p).eval ((M : ℚ) / (M : ℚ)))|) * (M : ℚ) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (le_of_lt hMpos)
    _ = |∑ u ∈ Finset.range M, (F M u - (M : ℚ) ^ d * p.eval ((u : ℚ) / (M : ℚ)))| * (M : ℚ) +
        |(M : ℚ) ^ d * ((∑ u ∈ Finset.range M, p.eval ((u : ℚ) / (M : ℚ))) -
          (M : ℚ) * (pint0 p).eval ((M : ℚ) / (M : ℚ)))| * (M : ℚ) := by ring
    _ ≤ max Cf 0 * (M : ℚ) ^ (d + 1) + Cp * (M : ℚ) ^ (d + 1) := add_le_add h1 h2
    _ = (max Cf 0 + Cp) * (M : ℚ) ^ (d + 1) := by ring

lemma HasPolyLead_sum_Ico_succ (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasPolyLead (d + 1) (fun M t => ∑ u ∈ Finset.Ico (t + 1) M, F M u) (pint1 p) := by
  have hall := HasPolyLead_sum_all d F p hF
  have hpre := HasPolyLead_sum_range d F p hF
  rcases hall with ⟨Ca, hCa⟩
  rcases hpre with ⟨Cr, hCr⟩
  rcases HasPolyLead_bound d F p hF with ⟨Bf, hBf0, hBf⟩
  refine ⟨Ca + Cr + Bf, fun M t hM ht => ?_⟩
  have hM0 : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hsplit : ∑ u ∈ Finset.Ico (t + 1) M, F M u =
      (∑ u ∈ Finset.range M, F M u) - (∑ u ∈ Finset.range t, F M u) - F M t := by
    have hdisj : Finset.range M = Finset.range (t + 1) ∪ Finset.Ico (t + 1) M := by
      ext u; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hdisj, Finset.sum_union (Finset.disjoint_left.mpr fun u h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), Finset.sum_range_succ]
    ring
  dsimp only
  rw [hsplit]
  set A : ℚ := (∑ u ∈ Finset.range M, F M u) - pint01 p * (M : ℚ) ^ (d + 1)
  set B : ℚ := (∑ u ∈ Finset.range t, F M u) - (M : ℚ) ^ (d + 1) * (pint0 p).eval ((t : ℚ) / (M : ℚ))
  set D : ℚ := F M t
  have heq : (∑ u ∈ Finset.range M, F M u) - (∑ u ∈ Finset.range t, F M u) - F M t -
      (M : ℚ) ^ (d + 1) * (pint1 p).eval ((t : ℚ) / (M : ℚ)) = A - B - D := by
    dsimp only [A, B, D]
    rw [pint1, eval_sub, eval_C, pint01]; ring
  rw [heq]
  have habs : |A - B - D| ≤ |A| + |B| + |D| :=
    le_trans (abs_sub (A - B) D) (add_le_add (abs_sub A B) (le_refl |D|))
  have hmul : |A - B - D| * (M : ℚ) ≤ (|A| + |B| + |D|) * (M : ℚ) :=
    mul_le_mul_of_nonneg_right habs hM0
  have hdist : (|A| + |B| + |D|) * (M : ℚ) = |A| * (M : ℚ) + |B| * (M : ℚ) + |D| * (M : ℚ) := by ring
  have hA : |A| * (M : ℚ) ≤ Ca * (M : ℚ) ^ (d + 1) := hCa M hM
  have hB : |B| * (M : ℚ) ≤ Cr * (M : ℚ) ^ (d + 1) := hCr M t hM ht
  have hD : |D| * (M : ℚ) ≤ (Bf * (M : ℚ) ^ d) * (M : ℚ) :=
    mul_le_mul_of_nonneg_right (hBf M t hM ht) hM0
  have hsum : |A| * (M : ℚ) + |B| * (M : ℚ) + |D| * (M : ℚ) ≤
      Ca * (M : ℚ) ^ (d + 1) + Cr * (M : ℚ) ^ (d + 1) + (Bf * (M : ℚ) ^ d) * (M : ℚ) :=
    add_le_add (add_le_add hA hB) hD
  have hfin : Ca * (M : ℚ) ^ (d + 1) + Cr * (M : ℚ) ^ (d + 1) + (Bf * (M : ℚ) ^ d) * (M : ℚ) =
      (Ca + Cr + Bf) * (M : ℚ) ^ (d + 1) := by rw [pow_succ]; ring
  exact hfin ▸ le_trans (hdist ▸ hmul) hsum

/-! ### Vector/Kernel operators and their HasPolyLead theorems -/

def K_vec_R (m M : ℕ) (f : ℕ → ℚ) (x : ℕ) : ℚ :=
  ∑ y ∈ Finset.range M, Kstep m x y * f y

def K_vec_L (m M : ℕ) (f : ℕ → ℚ) (y : ℕ) : ℚ :=
  ∑ x ∈ Finset.range M, f x * Kstep m x y

def S_vec_R (M : ℕ) (f : ℕ → ℚ) (x : ℕ) : ℚ :=
  ∑ y ∈ Finset.range M, sgnQ x y * f y

def S_vec_L (M : ℕ) (f : ℕ → ℚ) (y : ℕ) : ℚ :=
  ∑ x ∈ Finset.range M, f x * sgnQ x y

lemma S_vec_L_eq (M : ℕ) (f : ℕ → ℚ) (t : ℕ) (ht : t < M) :
    S_vec_L M f t = (∑ u ∈ Finset.range t, f u) - (∑ u ∈ Finset.Ico (t + 1) M, f u) := by
  unfold S_vec_L
  have h1 : ∀ u ∈ Finset.range M, f u * sgnQ u t =
      (if u ∈ Finset.range t then f u else 0) - (if u ∈ Finset.Ico (t + 1) M then f u else 0) := by
    intro u hu
    have huM : u < M := Finset.mem_range.mp hu
    unfold sgnQ; simp only [Finset.mem_range, Finset.mem_Ico]
    rcases lt_trichotomy u t with h | rfl | h
    · rw [if_pos h, if_pos h, if_neg (by omega)]; ring
    · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (by omega)]; ring
    · rw [if_neg (not_lt_of_gt h), if_pos h, if_neg (not_lt_of_gt h), if_pos ⟨by omega, huM⟩]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

lemma S_vec_R_eq_neg_S_vec_L (M : ℕ) (f : ℕ → ℚ) (t : ℕ) :
    S_vec_R M f t = -S_vec_L M f t := by
  unfold S_vec_R S_vec_L
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro u _
  rw [sgnQ_antisymm t u]; ring

lemma HasPolyLead_S_vec_L (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasPolyLead (d + 1) (fun M t => S_vec_L M (F M) t) (psgn p) := by
  have h := HasPolyLead_sub (d + 1) _ _ (pint0 p) (pint1 p)
    (HasPolyLead_sum_range d F p hF) (HasPolyLead_sum_Ico_succ d F p hF)
  exact HasPolyLead_congr (d + 1) _ _ (psgn p) (fun M t _ ht => (S_vec_L_eq M (F M) t ht).symm) h

lemma HasPolyLead_S_vec_R (d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasPolyLead (d + 1) (fun M t => S_vec_R M (F M) t) (-psgn p) := by
  have h := HasPolyLead_neg (d + 1) _ (psgn p) (HasPolyLead_S_vec_L d F p hF)
  exact HasPolyLead_congr (d + 1) _ _ (-psgn p) (fun M t _ _ => (S_vec_R_eq_neg_S_vec_L M (F M) t).symm) h

lemma HasPolyLead_K_vec_L (m d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasPolyLead (d + m + 1) (fun M y => K_vec_L m M (F M) y) (Km m p) := by
  induction m with
  | zero =>
    rw [Nat.add_zero, Km_zero]
    have h := HasPolyLead_sum_range d F p hF
    refine HasPolyLead_congr (d + 1) _ _ (pint0 p) (fun M y _ hy => ?_) h
    unfold K_vec_L Kstep
    have h1 : ∀ x ∈ Finset.range M, F M x * (if x < y then (1 : ℚ) else 0) = if x < y then F M x else 0 := by
      intro x _; split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    symm; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  | succ m ih =>
    have h := HasPolyLead_sum_range (d + m + 1) _ (Km m p) ih
    have hdeg : d + (m + 1) + 1 = d + m + 1 + 1 := by omega
    rw [hdeg, Km_succ]
    refine HasPolyLead_congr (d + m + 1 + 1) _ _ (pint0 (Km m p)) (fun M y _ _ => ?_) h
    unfold K_vec_L
    conv_rhs =>
      arg 2; ext x
      change F M x * (∑ t ∈ Finset.range y, Kstep m x t)
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]

lemma HasPolyLead_K_vec_R (m d : ℕ) (F : ℕ → ℕ → ℚ) (p : ℚ[X]) (hF : HasPolyLead d F p) :
    HasPolyLead (d + m + 1) (fun M x => K_vec_R m M (F M) x) (KmT m p) := by
  induction m with
  | zero =>
    rw [Nat.add_zero, KmT_zero]
    have h := HasPolyLead_sum_Ico_succ d F p hF
    refine HasPolyLead_congr (d + 1) _ _ (pint1 p) (fun M x _ hx => ?_) h
    unfold K_vec_R Kstep
    have h1 : ∀ y ∈ Finset.range M, (if x < y then (1 : ℚ) else 0) * F M y =
        if y ∈ Finset.Ico (x + 1) M then F M y else 0 := by
      intro y hy
      have hyM : y < M := Finset.mem_range.mp hy
      simp only [Finset.mem_Ico]
      by_cases hxy : x < y
      · rw [if_pos hxy, one_mul, if_pos ⟨by omega, hyM⟩]
      · rw [if_neg hxy, zero_mul, if_neg (by omega)]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    symm; congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  | succ m ih =>
    have h := HasPolyLead_sum_Ico_succ (d + m + 1) _ (KmT m p) ih
    have hdeg : d + (m + 1) + 1 = d + m + 1 + 1 := by omega
    rw [hdeg, KmT_succ]
    refine HasPolyLead_congr (d + m + 1 + 1) _ _ (pint1 (KmT m p)) (fun M x _ _ => ?_) h
    unfold K_vec_R
    have h1 : ∀ y ∈ Finset.range M, Kstep (m + 1) x y * F M y =
        ∑ t ∈ Finset.Ico (x + 1) M, Kstep m t y * F M y := by
      intro y hy
      rw [Kstep_eq_sum_Ico, Finset.sum_mul]
      apply Finset.sum_subset (Finset.Ico_subset_Ico_right (le_of_lt (Finset.mem_range.mp hy)))
      intro t ht htn
      simp only [Finset.mem_Ico] at ht htn
      rw [Kstep_zero_of_le m t y (by omega), zero_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]

def Kstep0_pad : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, t => Kstep (k + 1) 0 t

lemma Kstep0_pad_mul_Kstep (m a b : ℕ) :
    Kstep m 0 b * Kstep (m + 1) a b = Kstep0_pad m b * Kstep (m + 1) a b := by
  cases m with
  | zero =>
    unfold Kstep0_pad
    by_cases hb : 0 < b
    · unfold Kstep; rw [if_pos hb]
    · have hb0 : b = 0 := by omega
      subst hb0
      rw [Kstep_zero_of_le 1 a 0 (Nat.zero_le a), mul_zero, mul_zero]
  | succ m => rfl

lemma HasPolyLead_Kstep0_pad (k : ℕ) :
    HasPolyLead k (fun _ t => Kstep0_pad k t) (mono0 k) := by
  induction k with
  | zero =>
    have hmono : mono0 0 = 1 := by simp [mono0]
    rw [hmono]; exact HasPolyLead_one
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : HasPolyLead 1 (fun _ t => Kstep 1 0 t) (mono0 1) := by
        refine ⟨1, fun M t hM ht => ?_⟩
        have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
        have hval : Kstep 1 0 t = ((t - 1 : ℕ) : ℚ) := by
          rw [Kstep_eq_choose]
          by_cases h0 : 0 < t
          · rw [if_pos h0, Nat.sub_zero, Nat.choose_one_right]
          · have ht0 : t = 0 := by omega
            subst ht0; simp
        have hev : (M : ℚ) ^ 1 * (mono0 1).eval ((t : ℚ) / (M : ℚ)) = (t : ℚ) := by
          simp only [mono0, eval_mul, eval_C, eval_pow, eval_X, pow_one, Nat.factorial_one,
            Nat.cast_one, div_one, one_mul]
          field_simp
        dsimp only
        rw [hval, hev, pow_one]
        have hdiff : |((t - 1 : ℕ) : ℚ) - (t : ℚ)| ≤ 1 := by
          cases t with
          | zero => simp
          | succ t' =>
            rw [Nat.add_sub_cancel]; push_cast
            have : (t' : ℚ) - ((t' : ℚ) + 1) = -1 := by ring
            rw [this]; norm_num
        exact mul_le_mul_of_nonneg_right hdiff (le_of_lt hMpos)
      exact h1
    | succ k' =>
      have h := HasPolyLead_sum_range (k' + 1) _ (mono0 (k' + 1)) ih
      rw [pint0_mono0] at h
      exact h

/-! ### Exact HasLead theorems for V1_disc, C2_disc, P3_disc, P5_disc, C4_disc -/

def V1_disc (m M : ℕ) : ℚ :=
  ∑ x ∈ Finset.range M, K_vec_R m M (fun _ => 1) x

lemma HasLead_V1_disc (m : ℕ) : HasLead (m + 2) (V1_disc m) (J1 (m + 2)) := by
  have h1 := HasPolyLead_K_vec_R m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  rw [Nat.zero_add, KmT_one] at h1
  have h2 := HasPolyLead_sum_all (m + 1) _ (mono1 (m + 1)) h1
  rw [pint01_mono1] at h2
  exact h2

def P3_disc (m M : ℕ) : ℚ :=
  ∑ y0 ∈ Finset.range M,
    K_vec_L m M (fun _ => 1) y0 *
      S_vec_R M (K_vec_L m M (S_vec_R M (K_vec_R m M (fun _ => 1)))) y0

lemma HasLead_P3_disc (m : ℕ) :
    HasLead (3 * m + 6) (P3_disc m) (-(J1 (m + 2)) ^ 3 + 4 * J3 (m + 2) m (m + 2)) := by
  have h1 := HasPolyLead_K_vec_R m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  have h2 := HasPolyLead_S_vec_R (0 + m + 1) _ _ h1
  have h3 := HasPolyLead_K_vec_L m (0 + m + 1 + 1) _ _ h2
  have h4 := HasPolyLead_S_vec_R (0 + m + 1 + 1 + m + 1) _ _ h3
  have hL := HasPolyLead_K_vec_L m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  have hmul := HasPolyLead_mul (0 + m + 1) (0 + m + 1 + 1 + m + 1 + 1) _ _ _ _ hL h4
  have hall := HasPolyLead_sum_all _ _ _ hmul
  rw [P3_poly_eq m] at hall
  have hdeg : 0 + m + 1 + (0 + m + 1 + 1 + m + 1 + 1) + 1 = 3 * m + 6 := by omega
  rw [hdeg] at hall
  exact hall

def P5_disc (m M : ℕ) : ℚ :=
  ∑ y0 ∈ Finset.range M,
    K_vec_L m M (fun _ => 1) y0 *
      S_vec_R M (K_vec_L m M (S_vec_R M (K_vec_R m M
        (S_vec_R M (K_vec_L m M (S_vec_R M (K_vec_R m M (fun _ => 1)))))))) y0

lemma HasLead_P5_disc (m : ℕ) :
    HasLead (5 * m + 10) (P5_disc m)
      (4 * (J1 (m + 2)) ^ 2 * J3 (m + 2) m (m + 2)
        - 16 * J1 (m + 2) * J4 (m + 2) m (m + 1) (m + 2)
        + 16 * J5 (m + 2) (m + 1) m (m + 1) (m + 2)) := by
  have h1 := HasPolyLead_K_vec_R m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  have h2 := HasPolyLead_S_vec_R _ _ _ h1
  have h3 := HasPolyLead_K_vec_L m _ _ _ h2
  have h4 := HasPolyLead_S_vec_R _ _ _ h3
  have h5 := HasPolyLead_K_vec_R m _ _ _ h4
  have h6 := HasPolyLead_S_vec_R _ _ _ h5
  have h7 := HasPolyLead_K_vec_L m _ _ _ h6
  have h8 := HasPolyLead_S_vec_R _ _ _ h7
  have hL := HasPolyLead_K_vec_L m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  have hmul := HasPolyLead_mul _ _ _ _ _ _ hL h8
  have hall := HasPolyLead_sum_all _ _ _ hmul
  rw [P5_poly_eq m] at hall
  have hdeg : 0 + m + 1 + (0 + m + 1 + 1 + m + 1 + 1 + m + 1 + 1 + m + 1 + 1) + 1 = 5 * m + 10 := by omega
  rw [hdeg] at hall
  exact hall

def C2_disc (m M : ℕ) : ℚ :=
  ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
    (∑ y0 ∈ Finset.range M, Kstep m x0 y0 * sgnQ y0 y1) *
    (∑ x1 ∈ Finset.range M, sgnQ x1 x0 * Kstep m x1 y1)

lemma HasLead_sum_sq_Kstep (k : ℕ) :
    HasLead (2 * k + 2) (fun M => ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, (Kstep k x y) ^ 2)
      (1 / (((k.factorial : ℚ) ^ 2) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2))) := by
  have hsq : HasLead (2 * k) (fun d => ((d.choose k : ℚ) ^ 2)) (1 / (k.factorial : ℚ) ^ 2) := by
    have h := HasLead_mul k k (fun d => (d.choose k : ℚ)) (fun d => (d.choose k : ℚ))
      (1 / (k.factorial : ℚ)) (1 / (k.factorial : ℚ)) (HasLead_choose k) (HasLead_choose k)
    have hdeg : k + k = 2 * k := by omega
    rw [hdeg] at h
    have h' : HasLead (2 * k) (fun d => (d.choose k : ℚ) * (d.choose k : ℚ)) (1 / (k.factorial : ℚ) ^ 2) := by
      simpa [sq, one_div_mul_one_div] using h
    exact HasLead_congr (2 * k) _ _ _ (fun d _ => by ring) h'
  -- Note: for k = 0, 2*k = 0, so handle k = 0 vs k >= 1 cleanly!
  cases k with
  | zero =>
    have hval : ∀ M : ℕ, ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, (Kstep 0 x y) ^ 2 =
        (M.choose 2 : ℚ) := by
      intro M
      have h1 : ∀ x ∈ Finset.range M, ∑ y ∈ Finset.range M, (Kstep 0 x y) ^ 2 =
          ∑ y ∈ Finset.range M, Kstep 0 x y := by
        intro x _; apply Finset.sum_congr rfl; intro y _; unfold Kstep; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1]
      have h2 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, Kstep 0 x y =
          ∑ y ∈ Finset.range M, (y : ℚ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y hy
        have hyM : y < M := Finset.mem_range.mp hy
        have h3 : ∀ x ∈ Finset.range M, Kstep 0 x y = if x ∈ Finset.range y then (1 : ℚ) else 0 := by
          intro x _; unfold Kstep; simp only [Finset.mem_range]
        rw [Finset.sum_congr rfl h3, ← Finset.sum_filter]
        have hf : (Finset.range M).filter (fun x => x ∈ Finset.range y) = Finset.range y := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [h2]
      have h3 := sum_range_choose_eq 1 M
      simpa using h3
    have hch := HasLead_choose 2
    refine HasLead_congr 2 _ _ _ (fun M _ => (hval M).symm) ?_
    convert hch using 1; norm_num
  | succ k' =>
    have hinner : HasLead (2 * (k' + 1) + 1)
        (fun y => ∑ d ∈ Finset.range y, ((d.choose (k' + 1) : ℚ) ^ 2))
        ((1 / ((k' + 1).factorial : ℚ) ^ 2) / ((2 * (k' + 1) : ℕ) + 1 : ℚ)) :=
      HasLead_sum_range (2 * (k' + 1)) (by omega) _ _ hsq
    have houter : HasLead (2 * (k' + 1) + 2)
        (fun M => ∑ y ∈ Finset.range M, ∑ d ∈ Finset.range y, ((d.choose (k' + 1) : ℚ) ^ 2))
        (((1 / ((k' + 1).factorial : ℚ) ^ 2) / ((2 * (k' + 1) : ℕ) + 1 : ℚ)) /
          (((2 * (k' + 1) + 1 : ℕ) : ℚ) + 1)) :=
      HasLead_sum_range (2 * (k' + 1) + 1) (by omega) _ _ hinner
    have heq_sum : ∀ M : ℕ,
        ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, (Kstep (k' + 1) x y) ^ 2 =
        ∑ y ∈ Finset.range M, ∑ d ∈ Finset.range y, ((d.choose (k' + 1) : ℚ) ^ 2) := by
      intro M
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y hy
      have hyM : y < M := Finset.mem_range.mp hy
      have h1 : ∀ x ∈ Finset.range M, (Kstep (k' + 1) x y) ^ 2 =
          if x ∈ Finset.range y then ((y - 1 - x).choose (k' + 1) : ℚ) ^ 2 else 0 := by
        intro x _
        rw [Kstep_eq_choose]; simp only [Finset.mem_range]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hf : (Finset.range M).filter (fun x => x ∈ Finset.range y) = Finset.range y := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
      refine Finset.sum_bij (fun x _ => y - 1 - x) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
      · intro x1 hx1 x2 hx2 h; simp only [Finset.mem_range] at hx1 hx2; omega
      · intro d hd; refine ⟨y - 1 - d, ?_, by have := Finset.mem_range.mp hd; omega⟩
        simp only [Finset.mem_range] at hd ⊢; omega
      · intro _ _; rfl
    refine HasLead_congr (2 * (k' + 1) + 2) _ _ _ (fun M _ => (heq_sum M).symm) ?_
    convert houter using 1
    push_cast
    have hne1 : (((k' + 1).factorial : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hne2 : (2 * ((k' : ℚ) + 1) + 1) ≠ 0 := by positivity
    have hne3 : (2 * ((k' : ℚ) + 1) + 2) ≠ 0 := by positivity
    have h4 : (2 * ((k' : ℚ) + 1) + 1 + 1) = 2 * ((k' : ℚ) + 1) + 2 := by ring
    rw [h4]; field_simp

lemma HasLead_C2_disc (m : ℕ) :
    HasLead (2 * m + 4) (C2_disc m) (-1 / (((m + 2).factorial : ℚ) ^ 2 * (2 * (m : ℚ) + 3))) := by
  -- Express inner sums via Kstep (m+1) and 1D vectors + O(M^m) error!
  have hBR : ∀ M x0 y1 : ℕ, y1 < M →
      (∑ y0 ∈ Finset.range M, Kstep m x0 y0 * sgnQ y0 y1) =
        (2 * Kstep (m + 1) x0 y1 - K_vec_R m M (fun _ => 1) x0) + Kstep m x0 y1 := by
    intro M x0 y1 hy1
    have h1 : ∀ y0 ∈ Finset.range M, Kstep m x0 y0 * sgnQ y0 y1 =
        2 * (Kstep m x0 y0 * Kstep 0 y0 y1) - Kstep m x0 y0 * 1 + Kstep m x0 y0 * eqQ y0 y1 := by
      intro y0 _; rw [sgnQ_eq_two_lt_sub]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Kstep_conv_right m M x0 y1 (le_of_lt hy1)]
    have heq : ∑ y0 ∈ Finset.range M, Kstep m x0 y0 * eqQ y0 y1 = Kstep m x0 y1 := by
      unfold eqQ
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hy1, ↓reduceIte]
    rw [heq]; rfl
  have hBL : ∀ M x0 y1 : ℕ, x0 < M → y1 < M →
      (∑ x1 ∈ Finset.range M, sgnQ x1 x0 * Kstep m x1 y1) =
        (K_vec_L m M (fun _ => 1) y1 - 2 * Kstep (m + 1) x0 y1) - Kstep m x0 y1 := by
    intro M x0 y1 hx0 hy1
    have h1 : ∀ x1 ∈ Finset.range M, sgnQ x1 x0 * Kstep m x1 y1 =
        1 * Kstep m x1 y1 - 2 * (Kstep 0 x0 x1 * Kstep m x1 y1) - eqQ x1 x0 * Kstep m x1 y1 := by
      intro x1 _; rw [sgnQ_eq_sub_two_gt]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ x1 ∈ Finset.range M, 2 * (Kstep 0 x0 x1 * Kstep m x1 y1) = 2 * Kstep (m + 1) x0 y1 := by
      rw [← Finset.mul_sum, Kstep_conv_left m M x0 y1 (le_of_lt hy1)]
    rw [h2]
    have heq : ∑ x1 ∈ Finset.range M, eqQ x1 x0 * Kstep m x1 y1 = Kstep m x0 y1 := by
      unfold eqQ
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hx0, ↓reduceIte]
    rw [heq]; rfl
  -- Decompose C2_disc = -4 * S_sq + 2 * S_KL + 2 * S_KR - (V1_disc)^2 + E_err
  let S_sq : ℕ → ℚ := fun M => ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, (Kstep (m + 1) x0 y1) ^ 2
  let S_KL : ℕ → ℚ := fun M => ∑ y1 ∈ Finset.range M, K_vec_L (m + 1) M (fun _ => 1) y1 * K_vec_L m M (fun _ => 1) y1
  let S_KR : ℕ → ℚ := fun M => ∑ x0 ∈ Finset.range M, K_vec_R m M (fun _ => 1) x0 * K_vec_R (m + 1) M (fun _ => 1) x0
  let S_V : ℕ → ℚ := fun M => V1_disc m M * (∑ y1 ∈ Finset.range M, K_vec_L m M (fun _ => 1) y1)
  let E_err : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
      (Kstep m x0 y1 * (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 - 4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1))
  have hdecomp : ∀ M : ℕ, C2_disc m M = -4 * S_sq M + 2 * S_KL M + 2 * S_KR M - S_V M + E_err M := by
    intro M
    have hterm : ∀ x0 ∈ Finset.range M, ∀ y1 ∈ Finset.range M,
        (∑ y0 ∈ Finset.range M, Kstep m x0 y0 * sgnQ y0 y1) *
        (∑ x1 ∈ Finset.range M, sgnQ x1 x0 * Kstep m x1 y1) =
        (-4 * (Kstep (m + 1) x0 y1) ^ 2
          + 2 * (Kstep (m + 1) x0 y1 * K_vec_L m M (fun _ => 1) y1)
          + 2 * (K_vec_R m M (fun _ => 1) x0 * Kstep (m + 1) x0 y1)
          - K_vec_R m M (fun _ => 1) x0 * K_vec_L m M (fun _ => 1) y1)
        + Kstep m x0 y1 * (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 -
            4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1) := by
      intro x0 hx0 y1 hy1
      rw [hBR M x0 y1 (Finset.mem_range.mp hy1), hBL M x0 y1 (Finset.mem_range.mp hx0) (Finset.mem_range.mp hy1)]
      ring
    have hsum1 : C2_disc m M =
        ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
          ((-4 * (Kstep (m + 1) x0 y1) ^ 2
            + 2 * (Kstep (m + 1) x0 y1 * K_vec_L m M (fun _ => 1) y1)
            + 2 * (K_vec_R m M (fun _ => 1) x0 * Kstep (m + 1) x0 y1)
            - K_vec_R m M (fun _ => 1) x0 * K_vec_L m M (fun _ => 1) y1)
          + Kstep m x0 y1 * (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 -
              4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1)) := by
      unfold C2_disc
      apply Finset.sum_congr rfl; intro x0 hx0
      apply Finset.sum_congr rfl; intro y1 hy1
      exact hterm x0 hx0 y1 hy1
    rw [hsum1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hKL : ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
        Kstep (m + 1) x0 y1 * K_vec_L m M (fun _ => 1) y1 = S_KL M := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y1 _
      rw [← Finset.sum_mul]; unfold K_vec_L; simp only [one_mul]
    have hKR : ∑ x0 ∈ Finset.range M, K_vec_R m M (fun _ => 1) x0 *
        ∑ y1 ∈ Finset.range M, Kstep (m + 1) x0 y1 = S_KR M := by
      unfold S_KR K_vec_R; simp only [mul_one]
    have hV : ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
        K_vec_R m M (fun _ => 1) x0 * K_vec_L m M (fun _ => 1) y1 = S_V M := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
    rw [hV]
    simp_rw [← Finset.mul_sum]
    rw [hKL, hKR]
  have h1 := HasLead_const_mul (2 * m + 4) (-4) S_sq _ (by
    have h := HasLead_sum_sq_Kstep (m + 1)
    have hd : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    rw [hd] at h; exact h)
  have h2 : HasLead (2 * m + 4) S_KL ((1 / 2 : ℚ) * (J1 (m + 2)) ^ 2) := by
    have ha := HasPolyLead_K_vec_L (m + 1) 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
    have hb := HasPolyLead_K_vec_L m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
    rw [Nat.zero_add, Km_one] at ha hb
    have hmul := HasPolyLead_mul (m + 2) (m + 1) _ _ (mono0 (m + 2)) (mono0 (m + 1)) ha hb
    have hall := HasPolyLead_sum_all _ _ _ hmul
    rw [pint01_mono0_succ_mul] at hall
    have hd : m + 2 + (m + 1) + 1 = 2 * m + 4 := by omega
    rw [hd] at hall; exact hall
  have h3 : HasLead (2 * m + 4) S_KR ((1 / 2 : ℚ) * (J1 (m + 2)) ^ 2) := by
    have ha := HasPolyLead_K_vec_R m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
    have hb := HasPolyLead_K_vec_R (m + 1) 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
    rw [Nat.zero_add, KmT_one] at ha hb
    have hmul := HasPolyLead_mul (m + 1) (m + 2) _ _ (mono1 (m + 1)) (mono1 (m + 2)) ha hb
    have hall := HasPolyLead_sum_all _ _ _ hmul
    rw [mul_comm, pint01_mono1_succ_mul] at hall
    have hd : m + 1 + (m + 2) + 1 = 2 * m + 4 := by omega
    rw [hd] at hall; exact hall
  have h4 : HasLead (2 * m + 4) S_V ((J1 (m + 2)) ^ 2) := by
    have hL : HasLead (m + 2) (fun M => ∑ y1 ∈ Finset.range M, K_vec_L m M (fun _ => 1) y1) (J1 (m + 2)) := by
      have ha := HasPolyLead_K_vec_L m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
      rw [Nat.zero_add, Km_one] at ha
      have hall := HasPolyLead_sum_all (m + 1) _ (mono0 (m + 1)) ha
      rw [pint01_mono0] at hall; exact hall
    have hm := HasLead_mul (m + 2) (m + 2) _ _ _ _ (HasLead_V1_disc m) hL
    have hd : m + 2 + (m + 2) = 2 * m + 4 := by omega
    rw [hd, ← sq] at hm; exact hm
  have h5 : HasLead (2 * m + 4) E_err 0 := by
    apply HasLead_zero_of_le_pow (2 * m + 3) E_err 7
    intro M hM
    have hM1 : (1 : ℚ) ≤ (M : ℚ) := Nat.one_le_cast.mpr hM
    have hterm : ∀ x0 ∈ Finset.range M, ∀ y1 ∈ Finset.range M,
        |Kstep m x0 y1 * (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 -
            4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1)| ≤ 7 * (M : ℚ) ^ (2 * m + 1) := by
      intro x0 hx0 y1 hy1
      have hkm : Kstep m x0 y1 ≤ (M : ℚ) ^ m := Kstep_le_M_pow m x0 y1 M (le_of_lt (Finset.mem_range.mp hy1))
      have hkm1 : Kstep (m + 1) x0 y1 ≤ (M : ℚ) ^ (m + 1) := Kstep_le_M_pow (m + 1) x0 y1 M (le_of_lt (Finset.mem_range.mp hy1))
      have hKLb : |K_vec_L m M (fun _ => 1) y1| ≤ (M : ℚ) ^ (m + 1) := by
        unfold K_vec_L
        calc |∑ x ∈ Finset.range M, 1 * Kstep m x y1|
            ≤ ∑ x ∈ Finset.range M, |1 * Kstep m x y1| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ Finset.range M, (M : ℚ) ^ m := by
              apply Finset.sum_le_sum; intro x _
              rw [one_mul, abs_of_nonneg (Kstep_nonneg m x y1)]
              exact Kstep_le_M_pow m x y1 M (le_of_lt (Finset.mem_range.mp hy1))
          _ = (M : ℚ) ^ (m + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']
      have hKRb : |K_vec_R m M (fun _ => 1) x0| ≤ (M : ℚ) ^ (m + 1) := by
        unfold K_vec_R
        calc |∑ y ∈ Finset.range M, Kstep m x0 y * 1|
            ≤ ∑ y ∈ Finset.range M, |Kstep m x0 y * 1| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y ∈ Finset.range M, (M : ℚ) ^ m := by
              apply Finset.sum_le_sum; intro y hy
              rw [mul_one, abs_of_nonneg (Kstep_nonneg m x0 y)]
              exact Kstep_le_M_pow m x0 y M (le_of_lt (Finset.mem_range.mp hy))
          _ = (M : ℚ) ^ (m + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']
      have hkm_le : (M : ℚ) ^ m ≤ (M : ℚ) ^ (m + 1) := pow_le_pow_right₀ hM1 (by omega)
      have hbr : |K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 -
          4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1| ≤ 7 * (M : ℚ) ^ (m + 1) := by
        have htri1 := abs_sub (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 - 4 * Kstep (m + 1) x0 y1) (Kstep m x0 y1)
        have htri2 := abs_sub (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0) (4 * Kstep (m + 1) x0 y1)
        have htri3 := abs_add_le (K_vec_L m M (fun _ => 1) y1) (K_vec_R m M (fun _ => 1) x0)
        have h4k : |4 * Kstep (m + 1) x0 y1| ≤ 4 * (M : ℚ) ^ (m + 1) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 4), abs_of_nonneg (Kstep_nonneg _ _ _)]
          linarith
        have h1k : |Kstep m x0 y1| ≤ (M : ℚ) ^ (m + 1) := by
          rw [abs_of_nonneg (Kstep_nonneg _ _ _)]; linarith
        linarith
      rw [abs_mul, abs_of_nonneg (Kstep_nonneg m x0 y1)]
      calc Kstep m x0 y1 * |K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 -
              4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1|
          ≤ (M : ℚ) ^ m * (7 * (M : ℚ) ^ (m + 1)) := mul_le_mul hkm hbr (abs_nonneg _) (by positivity)
        _ = 7 * (M : ℚ) ^ (2 * m + 1) := by
            have he : m + (m + 1) = 2 * m + 1 := by omega
            rw [← he, pow_add]; ring
    calc |E_err M| ≤ ∑ x0 ∈ Finset.range M, |∑ y1 ∈ Finset.range M,
            Kstep m x0 y1 * (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 -
              4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
            |Kstep m x0 y1 * (K_vec_L m M (fun _ => 1) y1 + K_vec_R m M (fun _ => 1) x0 -
              4 * Kstep (m + 1) x0 y1 - Kstep m x0 y1)| :=
          Finset.sum_le_sum fun x0 _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x0 ∈ Finset.range M, ∑ _y1 ∈ Finset.range M, (7 * (M : ℚ) ^ (2 * m + 1)) :=
          Finset.sum_le_sum fun x0 hx0 => Finset.sum_le_sum fun y1 hy1 => hterm x0 hx0 y1 hy1
      _ = 7 * (M : ℚ) ^ (2 * m + 3) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have he : 2 * m + 3 = (2 * m + 1) + 1 + 1 := by omega
          rw [he, pow_succ, pow_succ]; ring
  have hcomb := HasLead_add _ _ _ _ _
    (HasLead_sub _ _ _ _ _
      (HasLead_add _ _ _ _ _
        (HasLead_add _ _ _ _ _ h1 (HasLead_const_mul _ 2 S_KL _ h2))
        (HasLead_const_mul _ 2 S_KR _ h3)) h4) h5
  refine HasLead_congr (2 * m + 4) _ _ _ (fun M _ => (hdecomp M).symm) ?_
  convert hcomb using 1
  unfold J1
  have hfac : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hne3 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  rw [hfac]
  push_cast
  have h5a : 2 * ((m : ℚ) + 1) + 1 = 2 * (m : ℚ) + 3 := by ring
  have h5b : 2 * ((m : ℚ) + 1) + 2 = 2 * ((m : ℚ) + 2) := by ring
  rw [h5a, h5b]; field_simp; ring

/-! ### C4_disc: 4-step telescoping + discrete translation invariance -/

def M1_disc (m M x0 x1 : ℕ) : ℚ :=
  ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1

lemma M1_disc_antisymm (m M x0 x1 : ℕ) : M1_disc m M x1 x0 = -M1_disc m M x0 x1 := by
  unfold M1_disc
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro y0 _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro y1 _
  rw [sgnQ_antisymm y1 y0]; ring

lemma M1_disc_abs_le (m M x0 x1 : ℕ) : |M1_disc m M x0 x1| ≤ (M : ℚ) ^ (2 * m + 2) := by
  unfold M1_disc
  calc |∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1|
      ≤ ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, |Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _y0 ∈ Finset.range M, ∑ _y1 ∈ Finset.range M, (M : ℚ) ^ (2 * m) := by
        apply Finset.sum_le_sum; intro y0 hy0
        apply Finset.sum_le_sum; intro y1 hy1
        rw [abs_mul, abs_mul, abs_of_nonneg (Kstep_nonneg _ _ _), abs_of_nonneg (Kstep_nonneg _ _ _)]
        have h1 : Kstep m x0 y0 ≤ (M : ℚ) ^ m := Kstep_le_M_pow m x0 y0 M (le_of_lt (Finset.mem_range.mp hy0))
        have h2 : Kstep m x1 y1 ≤ (M : ℚ) ^ m := Kstep_le_M_pow m x1 y1 M (le_of_lt (Finset.mem_range.mp hy1))
        have hs : |sgnQ y0 y1| ≤ 1 := sgnQ_abs_le y0 y1
        calc Kstep m x0 y0 * |sgnQ y0 y1| * Kstep m x1 y1
            ≤ (M : ℚ) ^ m * 1 * (M : ℚ) ^ m :=
              mul_le_mul (mul_le_mul h1 hs (abs_nonneg _) (by positivity)) h2 (Kstep_nonneg _ _ _) (by positivity)
          _ = (M : ℚ) ^ (2 * m) := by rw [mul_one, ← pow_add, two_mul]
    _ = (M : ℚ) ^ (2 * m + 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have he : 2 * m + 2 = 2 * m + 1 + 1 := by omega
        rw [he, pow_succ, pow_succ]; ring

def C4_disc (m M : ℕ) : ℚ :=
  ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
    M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * sgnQ x3 x0

def T1_disc (m M : ℕ) : ℚ :=
  ∑ x0 ∈ Finset.range M,
    K_vec_R (m + 1) M (fun _ => 1) x0 *
      K_vec_R m M (S_vec_R M (K_vec_L m M (S_vec_R M (K_vec_R m M (fun _ => 1))))) x0

def T2_disc (m M : ℕ) : ℚ :=
  ∑ x0 ∈ Finset.range M,
    K_vec_R m M (fun _ => 1) x0 *
      K_vec_R (m + 2) M (K_vec_L m M (S_vec_L M (K_vec_R m M (fun _ => 1)))) x0

def T3_disc (m M : ℕ) : ℚ :=
  ∑ x0 ∈ Finset.range M,
    K_vec_R (m + 1) M (K_vec_L m M (fun _ => 1)) x0 *
      K_vec_R (m + 2) M (K_vec_L m M (fun _ => 1)) x0

def Z4_disc (m M : ℕ) : ℚ :=
  ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
    Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2

def ZA_inner (m N : ℕ) : ℚ :=
  ∑ a ∈ Finset.range N,
    K_vec_R m N (Kstep0_pad (m + 1)) a * K_vec_R (m + 1) N (Kstep0_pad (m + 2)) a

def ZB_inner (m N : ℕ) : ℚ :=
  ∑ a ∈ Finset.range N,
    K_vec_R (m + 1) N (Kstep0_pad m) a * K_vec_R (m + 2) N (Kstep0_pad (m + 1)) a

lemma HasLead_T1_disc (m : ℕ) :
    HasLead (4 * m + 8) (T1_disc m)
      (2 * J1 (m + 2) * J3 (m + 2) m (m + 2) - (1 / 2 : ℚ) * (J1 (m + 2)) ^ 4) := by
  have h1 := HasPolyLead_K_vec_R m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  have h2 := HasPolyLead_S_vec_R _ _ _ h1
  have h3 := HasPolyLead_K_vec_L m _ _ _ h2
  have h4 := HasPolyLead_S_vec_R _ _ _ h3
  have h5 := HasPolyLead_K_vec_R m _ _ _ h4
  have hL := HasPolyLead_K_vec_R (m + 1) 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  rw [Nat.zero_add, KmT_one] at hL
  have hmul := HasPolyLead_mul _ _ _ _ _ _ hL h5
  have hall := HasPolyLead_sum_all _ _ _ hmul
  rw [T1_poly_eq m] at hall
  have hd : m + 1 + 1 + (0 + m + 1 + 1 + m + 1 + 1 + m + 1) + 1 = 4 * m + 8 := by omega
  rw [hd] at hall; exact hall

lemma HasLead_T2_disc (m : ℕ) :
    HasLead (4 * m + 8) (T2_disc m)
      (J1 (m + 2) * J3 (m + 1) (m + 2) (m + 1) - 2 * J4 (m + 1) (m + 2) m (m + 2)) := by
  have h1 := HasPolyLead_K_vec_R m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  rw [Nat.zero_add, KmT_one] at h1
  have h2 := HasPolyLead_S_vec_L _ _ _ h1
  have h3 := HasPolyLead_K_vec_L m _ _ _ h2
  have h4 := HasPolyLead_K_vec_R (m + 2) _ _ _ h3
  have hmul := HasPolyLead_mul _ _ _ _ _ _ h1 h4
  have hall := HasPolyLead_sum_all _ _ _ hmul
  rw [T2_poly_eq m] at hall
  have hd : m + 1 + (m + 1 + 1 + m + 1 + (m + 2) + 1) + 1 = 4 * m + 8 := by omega
  rw [hd] at hall; exact hall

lemma HasLead_T3_disc (m : ℕ) :
    HasLead (4 * m + 8) (T3_disc m) (J4 (m + 1) (m + 2) (m + 1) (m + 1)) := by
  have hL := HasPolyLead_K_vec_L m 0 (fun _ _ => (1 : ℚ)) 1 HasPolyLead_one
  rw [Nat.zero_add, Km_one] at hL
  have ha := HasPolyLead_K_vec_R (m + 1) _ _ _ hL
  have hb := HasPolyLead_K_vec_R (m + 2) _ _ _ hL
  have hmul := HasPolyLead_mul _ _ _ _ _ _ ha hb
  have hall := HasPolyLead_sum_all _ _ _ hmul
  rw [pint01_KmT_mono0_KmT_mono0] at hall
  have hd : m + 1 + (m + 1) + 1 + (m + 1 + (m + 2) + 1) + 1 = 4 * m + 8 := by omega
  rw [hd] at hall; exact hall

lemma HasLead_ZA_inner (m : ℕ) :
    HasLead (4 * m + 7) (ZA_inner m) (J4 (m + 2) (m + 1) m (m + 1)) := by
  have ha := HasPolyLead_K_vec_R m (m + 1) _ (mono0 (m + 1)) (HasPolyLead_Kstep0_pad (m + 1))
  have hb := HasPolyLead_K_vec_R (m + 1) (m + 2) _ (mono0 (m + 2)) (HasPolyLead_Kstep0_pad (m + 2))
  have hmul := HasPolyLead_mul _ _ _ _ _ _ ha hb
  have hall := HasPolyLead_sum_all _ _ _ hmul
  rw [pint01_KmT_mono0_KmT_mono0] at hall
  have hd : m + 1 + m + 1 + (m + 2 + (m + 1) + 1) + 1 = 4 * m + 7 := by omega
  rw [hd] at hall; exact hall

lemma HasLead_ZB_inner (m : ℕ) :
    HasLead (4 * m + 7) (ZB_inner m) (J4 (m + 1) (m + 2) (m + 1) m) := by
  have ha := HasPolyLead_K_vec_R (m + 1) m _ (mono0 m) (HasPolyLead_Kstep0_pad m)
  have hb := HasPolyLead_K_vec_R (m + 2) (m + 1) _ (mono0 (m + 1)) (HasPolyLead_Kstep0_pad (m + 1))
  have hmul := HasPolyLead_mul _ _ _ _ _ _ ha hb
  have hall := HasPolyLead_sum_all _ _ _ hmul
  rw [pint01_KmT_mono0_KmT_mono0] at hall
  have hd : m + (m + 1) + 1 + (m + 1 + (m + 2) + 1) + 1 = 4 * m + 7 := by omega
  rw [hd] at hall; exact hall

lemma Z4_disc_hA (m M : ℕ) :
    (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, if x0 ≤ x1 then
      ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2 else 0) =
    ∑ N ∈ Finset.range M, ZA_inner m N + ZA_inner m M := by
  have hshift_x0 : ∀ x0 ∈ Finset.range M,
      (∑ x1 ∈ Finset.range M, if x0 ≤ x1 then
        ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2 else 0) =
      ZA_inner m (M - x0) := by
    intro x0 hx0
    have hx0M : x0 < M := Finset.mem_range.mp hx0
    rw [← Finset.sum_filter]
    have hf : (Finset.range M).filter (fun x1 => x0 ≤ x1) = Finset.Ico x0 M := by
      ext x1; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf]
    unfold ZA_inner
    refine Finset.sum_bij (fun x1 _ => x1 - x0) ?_ ?_ ?_ ?_
    · intro x1 hx1; simp only [Finset.mem_Ico, Finset.mem_range] at hx1 ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
    · intro a ha; refine ⟨a + x0, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at ha ⊢; omega
    · intro x1 hx1
      have hx01 : x0 ≤ x1 := (Finset.mem_Ico.mp hx1).1
      have hfac : (∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2) =
          (∑ y1 ∈ Finset.range M, Kstep m x1 y1 * Kstep (m + 1) x0 y1) *
          (∑ y2 ∈ Finset.range M, Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y2 _; ring
      rw [hfac]
      have hpart : ∀ k1 k2 : ℕ,
          (∑ y ∈ Finset.range M, Kstep k1 x1 y * Kstep (k2 + 1) x0 y) =
          K_vec_R k1 (M - x0) (Kstep0_pad (k2 + 1)) (x1 - x0) := by
        intro k1 k2
        unfold K_vec_R
        have hsp : Finset.range M = Finset.range x0 ∪ Finset.Ico x0 M := by
          ext y; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun y h1 h2 => by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
        have hz : ∑ y ∈ Finset.range x0, Kstep k1 x1 y * Kstep (k2 + 1) x0 y = 0 := by
          apply Finset.sum_eq_zero; intro y hy
          rw [Kstep_zero_of_le (k2 + 1) x0 y (by have := Finset.mem_range.mp hy; omega), mul_zero]
        rw [hz, zero_add]
        refine Finset.sum_bij (fun y _ => y - x0) ?_ ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_Ico, Finset.mem_range] at hy ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro b hb; refine ⟨b + x0, ?_, by omega⟩
          simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
        · intro y hy
          have hy0 : x0 ≤ y := (Finset.mem_Ico.mp hy).1
          have hsh1 : Kstep k1 x1 y = Kstep k1 (x1 - x0) (y - x0) := by
            conv_lhs => rw [show x1 = (x1 - x0) + x0 by omega, show y = (y - x0) + x0 by omega]
            exact Kstep_shift k1 x0 (x1 - x0) (y - x0)
          have hsh2 : Kstep (k2 + 1) x0 y = Kstep (k2 + 1) 0 (y - x0) := by
            conv_lhs => rw [show x0 = 0 + x0 by omega, show y = (y - x0) + x0 by omega]
            exact Kstep_shift (k2 + 1) x0 0 (y - x0)
          rw [hsh1, hsh2]; rfl
      rw [hpart m m, hpart (m + 1) (m + 1)]
  rw [Finset.sum_congr rfl hshift_x0]
  have hbij : ∑ x0 ∈ Finset.range M, ZA_inner m (M - x0) = ∑ N ∈ Finset.Ico 1 (M + 1), ZA_inner m N := by
    refine Finset.sum_bij (fun x0 _ => M - x0) ?_ ?_ ?_ ?_
    · intro x0 hx0; simp only [Finset.mem_range, Finset.mem_Ico] at hx0 ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
    · intro N hN; refine ⟨M - N, ?_, by simp only [Finset.mem_Ico] at hN; omega⟩
      simp only [Finset.mem_Ico, Finset.mem_range] at hN ⊢; omega
    · intro _ _; rfl
  rw [hbij]
  have h0 : ZA_inner m 0 = 0 := by simp [ZA_inner]
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext N; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [← Finset.sum_range_succ, hrange, Finset.sum_insert (by simp), h0, zero_add]

lemma Z4_disc_hB (m M : ℕ) :
    (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, if x1 ≤ x0 then
      ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2 else 0) =
    ∑ N ∈ Finset.range M, ZB_inner m N + ZB_inner m M := by
  rw [Finset.sum_comm]
  have hshift_x1 : ∀ x1 ∈ Finset.range M,
      (∑ x0 ∈ Finset.range M, if x1 ≤ x0 then
        ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2 else 0) =
      ZB_inner m (M - x1) := by
    intro x1 hx1
    have hx1M : x1 < M := Finset.mem_range.mp hx1
    rw [← Finset.sum_filter]
    have hf : (Finset.range M).filter (fun x0 => x1 ≤ x0) = Finset.Ico x1 M := by
      ext x0; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf]
    unfold ZB_inner
    refine Finset.sum_bij (fun x0 _ => x0 - x1) ?_ ?_ ?_ ?_
    · intro x0 hx0; simp only [Finset.mem_Ico, Finset.mem_range] at hx0 ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
    · intro a ha; refine ⟨a + x1, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at ha ⊢; omega
    · intro x0 hx0
      have hx10 : x1 ≤ x0 := (Finset.mem_Ico.mp hx0).1
      have hfac : (∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2) =
          (∑ y1 ∈ Finset.range M, Kstep (m + 1) x0 y1 * Kstep m x1 y1) *
          (∑ y2 ∈ Finset.range M, Kstep (m + 2) x0 y2 * Kstep (m + 1) x1 y2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y2 _; ring
      rw [hfac]
      have hpart : ∀ k : ℕ,
          (∑ y ∈ Finset.range M, Kstep (k + 1) x0 y * Kstep k x1 y) =
          K_vec_R (k + 1) (M - x1) (Kstep0_pad k) (x0 - x1) := by
        intro k
        unfold K_vec_R
        have hsp : Finset.range M = Finset.range x1 ∪ Finset.Ico x1 M := by
          ext y; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun y h1 h2 => by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
        have hz : ∑ y ∈ Finset.range x1, Kstep (k + 1) x0 y * Kstep k x1 y = 0 := by
          apply Finset.sum_eq_zero; intro y hy
          rw [Kstep_zero_of_le k x1 y (by have := Finset.mem_range.mp hy; omega), mul_zero]
        rw [hz, zero_add]
        refine Finset.sum_bij (fun y _ => y - x1) ?_ ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_Ico, Finset.mem_range] at hy ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro b hb; refine ⟨b + x1, ?_, by omega⟩
          simp only [Finset.mem_range, Finset.mem_Ico] at hb ⊢; omega
        · intro y hy
          have hy1 : x1 ≤ y := (Finset.mem_Ico.mp hy).1
          have hsh1 : Kstep (k + 1) x0 y = Kstep (k + 1) (x0 - x1) (y - x1) := by
            conv_lhs => rw [show x0 = (x0 - x1) + x1 by omega, show y = (y - x1) + x1 by omega]
            exact Kstep_shift (k + 1) x1 (x0 - x1) (y - x1)
          have hsh2 : Kstep k x1 y = Kstep k 0 (y - x1) := by
            conv_lhs => rw [show x1 = 0 + x1 by omega, show y = (y - x1) + x1 by omega]
            exact Kstep_shift k x1 0 (y - x1)
          rw [hsh1, hsh2, mul_comm, Kstep0_pad_mul_Kstep, mul_comm]
      rw [hpart m, hpart (m + 1)]
  rw [Finset.sum_congr rfl hshift_x1]
  have hbij : ∑ x1 ∈ Finset.range M, ZB_inner m (M - x1) = ∑ N ∈ Finset.Ico 1 (M + 1), ZB_inner m N := by
    refine Finset.sum_bij (fun x1 _ => M - x1) ?_ ?_ ?_ ?_
    · intro x1 hx1; simp only [Finset.mem_range, Finset.mem_Ico] at hx1 ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
    · intro N hN; refine ⟨M - N, ?_, by simp only [Finset.mem_Ico] at hN; omega⟩
      simp only [Finset.mem_Ico, Finset.mem_range] at hN ⊢; omega
    · intro _ _; rfl
  rw [hbij]
  have h0 : ZB_inner m 0 = 0 := by simp [ZB_inner]
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext N; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [← Finset.sum_range_succ, hrange, Finset.sum_insert (by simp), h0, zero_add]

def Z4_diag (m M : ℕ) : ℚ :=
  ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
    Kstep (m + 1) x0 y1 * Kstep m x0 y1 * Kstep (m + 1) x0 y2 * Kstep (m + 2) x0 y2

lemma HasLead_Z4_diag (m : ℕ) : HasLead (4 * m + 8) (Z4_diag m) 0 := by
  apply HasLead_zero_of_le_pow (4 * m + 7) (Z4_diag m) 1
  intro M _
  have hm0 : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hp1 : (0 : ℚ) ≤ (M : ℚ) ^ (m + 1) := pow_nonneg hm0 (m + 1)
  have hp2 : (0 : ℚ) ≤ (M : ℚ) ^ m := pow_nonneg hm0 m
  have h1 : |Z4_diag m M| ≤ ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
      |Kstep (m + 1) x0 y1 * Kstep m x0 y1 * Kstep (m + 1) x0 y2 * Kstep (m + 2) x0 y2| := by
    unfold Z4_diag
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
  have h2 : (∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
      |Kstep (m + 1) x0 y1 * Kstep m x0 y1 * Kstep (m + 1) x0 y2 * Kstep (m + 2) x0 y2|) ≤
      ∑ _x0 ∈ Finset.range M, ∑ _y1 ∈ Finset.range M, ∑ _y2 ∈ Finset.range M, (M : ℚ) ^ (4 * m + 4) := by
    apply Finset.sum_le_sum; intro x0 _
    apply Finset.sum_le_sum; intro y1 hy1
    apply Finset.sum_le_sum; intro y2 hy2
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Kstep_nonneg _ _ _) (Kstep_nonneg _ _ _))
        (Kstep_nonneg _ _ _)) (Kstep_nonneg _ _ _))]
    have a1 := Kstep_le_M_pow (m + 1) x0 y1 M (le_of_lt (Finset.mem_range.mp hy1))
    have a2 := Kstep_le_M_pow m x0 y1 M (le_of_lt (Finset.mem_range.mp hy1))
    have a3 := Kstep_le_M_pow (m + 1) x0 y2 M (le_of_lt (Finset.mem_range.mp hy2))
    have a4 := Kstep_le_M_pow (m + 2) x0 y2 M (le_of_lt (Finset.mem_range.mp hy2))
    have hb12 := mul_le_mul a1 a2 (Kstep_nonneg _ _ _) hp1
    have hb123 := mul_le_mul hb12 a3 (Kstep_nonneg _ _ _) (mul_nonneg hp1 hp2)
    have hb1234 := mul_le_mul hb123 a4 (Kstep_nonneg _ _ _) (mul_nonneg (mul_nonneg hp1 hp2) hp1)
    have he : m + 1 + m + (m + 1) + (m + 2) = 4 * m + 4 := by omega
    have hrhs : (M : ℚ) ^ (m + 1) * (M : ℚ) ^ m * (M : ℚ) ^ (m + 1) * (M : ℚ) ^ (m + 2) =
        (M : ℚ) ^ (4 * m + 4) := by
      rw [← pow_add, ← pow_add, ← pow_add, he]
    exact hrhs ▸ hb1234
  have h3 : (∑ _x0 ∈ Finset.range M, ∑ _y1 ∈ Finset.range M, ∑ _y2 ∈ Finset.range M, (M : ℚ) ^ (4 * m + 4)) =
      1 * (M : ℚ) ^ (4 * m + 7) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]
    have he : 4 * m + 7 = (4 * m + 4) + 1 + 1 + 1 := by omega
    rw [he, pow_succ, pow_succ, pow_succ]; ring
  exact h3 ▸ le_trans h1 h2

lemma HasLead_Z4_disc (m : ℕ) :
    HasLead (4 * m + 8) (Z4_disc m)
      ((J4 (m + 2) (m + 1) m (m + 1) + J4 (m + 1) (m + 2) (m + 1) m) / (4 * ((m : ℚ) + 2))) := by
  have hdecomp : ∀ M : ℕ, Z4_disc m M =
      (∑ N ∈ Finset.range M, ZA_inner m N) + ZA_inner m M +
      ((∑ N ∈ Finset.range M, ZB_inner m N) + ZB_inner m M) - Z4_diag m M := by
    intro M
    rw [← Z4_disc_hA m M, ← Z4_disc_hB m M]
    unfold Z4_disc Z4_diag
    have hdiag : ∀ x0 ∈ Finset.range M,
        (∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x0 y1 * Kstep (m + 1) x0 y2 * Kstep (m + 2) x0 y2) =
        ∑ x1 ∈ Finset.range M, if x0 = x1 then
          ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 1) x1 y2 * Kstep (m + 2) x0 y2 else 0 := by
      intro x0 hx0
      simp only [Finset.sum_ite_eq, hx0, ↓reduceIte]
    rw [Finset.sum_congr rfl hdiag]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro x1 _
    rcases lt_trichotomy x0 x1 with h | rfl | h
    · rw [if_pos (le_of_lt h), if_neg (not_le_of_gt h), if_neg (ne_of_lt h)]; ring
    · simp
    · rw [if_neg (not_le_of_gt h), if_pos (le_of_lt h), if_neg (ne_of_gt h)]; ring
  have hZA_sum := HasLead_sum_range (4 * m + 7) (by omega) _ _ (HasLead_ZA_inner m)
  have hZB_sum := HasLead_sum_range (4 * m + 7) (by omega) _ _ (HasLead_ZB_inner m)
  have hZA_top : HasLead (4 * m + 8) (ZA_inner m) 0 := by
    rcases HasLead_bound (4 * m + 7) _ _ (HasLead_ZA_inner m) with ⟨B, _, hB⟩
    exact HasLead_zero_of_le_pow (4 * m + 7) _ B hB
  have hZB_top : HasLead (4 * m + 8) (ZB_inner m) 0 := by
    rcases HasLead_bound (4 * m + 7) _ _ (HasLead_ZB_inner m) with ⟨B, _, hB⟩
    exact HasLead_zero_of_le_pow (4 * m + 7) _ B hB
  have hcomb := HasLead_sub _ _ _ _ _
    (HasLead_add _ _ _ _ _ (HasLead_add _ _ _ _ _ hZA_sum hZA_top) (HasLead_add _ _ _ _ _ hZB_sum hZB_top))
    (HasLead_Z4_diag m)
  have hL : (J4 (m + 2) (m + 1) m (m + 1) / ((4 * m + 7 : ℕ) + 1 : ℚ) + 0 +
      (J4 (m + 1) (m + 2) (m + 1) m / ((4 * m + 7 : ℕ) + 1 : ℚ) + 0) - 0) =
      (J4 (m + 2) (m + 1) m (m + 1) + J4 (m + 1) (m + 2) (m + 1) m) / (4 * ((m : ℚ) + 2)) := by
    push_cast
    have h4 : 4 * (m : ℚ) + 7 + 1 = 4 * ((m : ℚ) + 2) := by ring
    rw [h4]; ring
  rw [hL] at hcomb
  exact HasLead_congr (4 * m + 8) _ (Z4_disc m) _ (fun M _ => (hdecomp M).symm) hcomb

lemma HasLead_C4_disc (m : ℕ) :
    HasLead (4 * m + 8) (C4_disc m)
      (-2 * (2 * J1 (m + 2) * J3 (m + 2) m (m + 2) - (1 / 2 : ℚ) * (J1 (m + 2)) ^ 4)
        - 4 * (J1 (m + 2) * J3 (m + 1) (m + 2) (m + 1) - 2 * J4 (m + 1) (m + 2) m (m + 2))
        - 8 * J4 (m + 1) (m + 2) (m + 1) (m + 1)
        + (4 / ((m : ℚ) + 2)) * (J4 (m + 2) (m + 1) m (m + 1) + J4 (m + 1) (m + 2) (m + 1) m)) := by
  let R1 : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
      ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
        M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * sgnQ y2 y3 * Kstep (m + 1) x0 y3
  let E1 : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
      M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x0
  let R2 : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
      ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2
  let E2 : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
      M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y2
  let R3 : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
      ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        Kstep (m + 1) x0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2
  let E3 : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
      ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        Kstep m x0 y0 * Kstep m x1 y0 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2
  let E4 : ℕ → ℚ := fun M =>
    ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
      Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep m x1 y2 * Kstep (m + 2) x0 y2
  -- Step 1: C4_disc = -2 * R1 - E1 (using 4-path symmetry = 0)
  have hstep1 : ∀ M : ℕ, C4_disc m M = -2 * R1 M - E1 M := by
    intro M
    have hpath0 : ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
        M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 = 0 := by
      have hneg : (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3) =
          -(∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3) := by
        -- Swap (x0, x1, x2, x3) -> (x3, x2, x1, x0)
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x1; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x2; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        simp_rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro x3 _
        apply Finset.sum_congr rfl; intro x2 _
        apply Finset.sum_congr rfl; intro x1 _
        apply Finset.sum_congr rfl; intro x0 _
        rw [M1_disc_antisymm m M x3 x2, M1_disc_antisymm m M x1 x0, sgnQ_antisymm x2 x1]; ring
      linarith
    have hC4 : C4_disc m M =
        (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3)
        - 2 * (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * Kstep 0 x0 x3)
        - (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * eqQ x3 x0) := by
      unfold C4_disc
      have h1 : ∀ x0 x1 x2 x3 : ℕ,
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * sgnQ x3 x0 =
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 -
          2 * (M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * Kstep 0 x0 x3) -
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * eqQ x3 x0 := by
        intro x0 x1 x2 x3; rw [sgnQ_eq_sub_two_gt x3 x0]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hC4, hpath0, zero_sub]
    have hR1 : (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
        M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * Kstep 0 x0 x3) = R1 M := by
      apply Finset.sum_congr rfl; intro x0 _
      apply Finset.sum_congr rfl; intro x1 _
      apply Finset.sum_congr rfl; intro x2 _
      have h2 : ∀ x3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * Kstep 0 x0 x3 =
          ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * sgnQ y2 y3 * (Kstep 0 x0 x3 * Kstep m x3 y3) := by
        intro x3 _
        conv_lhs => rw [show M1_disc m M x2 x3 = ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M, Kstep m x2 y2 * sgnQ y2 y3 * Kstep m x3 y3 from rfl]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y2 _
        apply Finset.sum_congr rfl; intro y3 _; ring
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y2 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y3 hy3
      rw [← Finset.mul_sum, Kstep_conv_left m M x0 y3 (le_of_lt (Finset.mem_range.mp hy3))]
    have hE1 : (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
        M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x3 * eqQ x3 x0) = E1 M := by
      apply Finset.sum_congr rfl; intro x0 hx0
      apply Finset.sum_congr rfl; intro x1 _
      apply Finset.sum_congr rfl; intro x2 _
      unfold eqQ; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hx0, ↓reduceIte]
    rw [hR1, hE1]; ring
  -- Step 2: R1 = T1_disc - 2 * R2 - E2
  have hstep2 : ∀ M : ℕ, R1 M = T1_disc m M - 2 * R2 M - E2 M := by
    intro M
    have h1 : ∀ x0 x1 x2 y2 y3 : ℕ,
        M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * sgnQ y2 y3 * Kstep (m + 1) x0 y3 =
        M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y3 -
        2 * (M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * (Kstep (m + 1) x0 y3 * Kstep 0 y3 y2)) -
        M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y3 * eqQ y2 y3 := by
      intro x0 x1 x2 y2 y3; rw [sgnQ_eq_sub_two_gt y2 y3]; ring
    have hR1 : R1 M =
        (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
          ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y3) -
        2 * (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
          ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * (Kstep (m + 1) x0 y3 * Kstep 0 y3 y2)) -
        (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
          ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y3 * eqQ y2 y3) := by
      dsimp only [R1]; simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hR1]
    have hT1 : (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y3) = T1_disc m M := by
      unfold T1_disc
      apply Finset.sum_congr rfl; intro x0 _
      have hfac1 : (∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y3) =
          (∑ y3 ∈ Finset.range M, Kstep (m + 1) x0 y3) *
          (∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2) := by
        simp_rw [← Finset.mul_sum, mul_comm _ (∑ y3 ∈ Finset.range M, Kstep (m + 1) x0 y3)]
        simp_rw [← Finset.mul_sum]
      rw [hfac1]
      congr 1
      · unfold K_vec_R; simp only [mul_one]
      · unfold K_vec_R K_vec_L S_vec_R M1_disc
        simp_rw [Finset.sum_mul]
        have hstep_y0 : (∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
              Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2) =
            ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
              ∑ y2 ∈ Finset.range M, Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 := by
          have r1 : ∀ x1 : ℕ,
              (∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
                Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2) =
              (∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
                Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2) := by
            intro x1
            conv_lhs => arg 2; ext x2; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y0 _
            conv_lhs => arg 2; ext x2; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          simp_rw [r1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y0 _
          rw [Finset.sum_comm]
        rw [hstep_y0]
        apply Finset.sum_congr rfl; intro y0 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y1 _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x1 _
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x2 _
        apply Finset.sum_congr rfl; intro y2 _; ring
    have hR2 : (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * (Kstep (m + 1) x0 y3 * Kstep 0 y3 y2)) = R2 M := by
      dsimp only [R2]
      apply Finset.sum_congr rfl; intro x0 _
      have hconv : ∀ x1 x2 : ℕ, ∀ y2 ∈ Finset.range M,
          (∑ y3 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * (Kstep (m + 1) x0 y3 * Kstep 0 y3 y2)) =
          M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 := by
        intro x1 x2 y2 hy2
        rw [← Finset.mul_sum, Kstep_conv_right (m + 1) M x0 y2 (le_of_lt (Finset.mem_range.mp hy2))]
      have hs : (∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          ∑ y3 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * (Kstep (m + 1) x0 y3 * Kstep 0 y3 y2)) =
          ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 := by
        apply Finset.sum_congr rfl; intro x1 _
        apply Finset.sum_congr rfl; intro x2 _
        apply Finset.sum_congr rfl; intro y2 hy2
        exact hconv x1 x2 y2 hy2
      rw [hs]
      unfold M1_disc
      simp_rw [Finset.sum_mul]
      have r1 : ∀ x1 : ℕ,
          (∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
            Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) =
          (∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) := by
        intro x1
        conv_lhs => arg 2; ext x2; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y0 _
        conv_lhs => arg 2; ext x2; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      simp_rw [r1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y0 _
      rw [Finset.sum_comm]
    have hE2 : (∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
          M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y3 * eqQ y2 y3) = E2 M := by
      dsimp only [E2]
      apply Finset.sum_congr rfl; intro x0 _
      apply Finset.sum_congr rfl; intro x1 _
      apply Finset.sum_congr rfl; intro x2 _
      apply Finset.sum_congr rfl; intro y2 hy2
      unfold eqQ; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hy2, ↓reduceIte]
    rw [hT1, hR2, hE2]
  -- Step 3: R2 = 2 * R3 - T2_disc + E3
  have hstep3 : ∀ M : ℕ, R2 M = 2 * R3 M - T2_disc m M + E3 M := by
    intro M
    have h1 : ∀ x0 y0 y1 x1 x2 y2 : ℕ,
        Kstep m x0 y0 * sgnQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 =
        2 * ((Kstep m x0 y0 * Kstep 0 y0 y1) * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) -
        Kstep m x0 y0 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 +
        Kstep m x0 y0 * eqQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 := by
      intro x0 y0 y1 x1 x2 y2; rw [sgnQ_eq_two_lt_sub y0 y1]; ring
    have hR2 : R2 M =
        2 * (∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
          ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            (Kstep m x0 y0 * Kstep 0 y0 y1) * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) -
        (∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
          ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep m x0 y0 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) +
        (∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
          ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep m x0 y0 * eqQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) := by
      dsimp only [R2]; simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hR2]
    have hR3' : (∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
        ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          (Kstep m x0 y0 * Kstep 0 y0 y1) * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) = R3 M := by
      dsimp only [R3]
      apply Finset.sum_congr rfl; intro x0 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y1 hy1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x2 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y2 _
      simp_rw [← Finset.sum_mul, Kstep_conv_right m M x0 y1 (le_of_lt (Finset.mem_range.mp hy1))]
    have hT2 : (∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
        ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep m x0 y0 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) = T2_disc m M := by
      unfold T2_disc
      apply Finset.sum_congr rfl; intro x0 _
      have hfac1 : (∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
          ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep m x0 y0 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) =
          (∑ y0 ∈ Finset.range M, Kstep m x0 y0) *
          (∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y0 _
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y1 _
        apply Finset.sum_congr rfl; intro x1 _
        apply Finset.sum_congr rfl; intro x2 _
        apply Finset.sum_congr rfl; intro y2 _; ring
      rw [hfac1]
      congr 1
      · unfold K_vec_R; simp only [mul_one]
      · unfold K_vec_R K_vec_L S_vec_L
        -- Swap (y1, x1, x2, y2) on LHS to (y2, x2, x1, y1) matching RHS!
        have hswap : (∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) =
            ∑ y2 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
              Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 := by
          conv_lhs => arg 2; ext y1; arg 2; ext x1; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext y1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y2 _
          conv_lhs => arg 2; ext y1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x2 _
          rw [Finset.sum_comm]
        rw [hswap]
        apply Finset.sum_congr rfl; intro y2 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x2 _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x1 _
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y1 _; ring
    have hE3 : (∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
        ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep m x0 y0 * eqQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) = E3 M := by
      dsimp only [E3]
      apply Finset.sum_congr rfl; intro x0 _
      apply Finset.sum_congr rfl; intro y0 hy0
      have hite : ∀ y1 ∈ Finset.range M,
          (∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep m x0 y0 * eqQ y0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) =
          if y0 = y1 then
            ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
              Kstep m x0 y0 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2
          else 0 := by
        intro y1 _
        unfold eqQ; split_ifs with h
        · simp only [mul_one]
        · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hite]
      simp only [Finset.sum_ite_eq, hy0, ↓reduceIte]
    rw [hR3', hT2, hE3]
  -- Step 4: R3 = 2 * Z4_disc - T3_disc + E4
  have hstep4 : ∀ M : ℕ, R3 M = 2 * Z4_disc m M - T3_disc m M + E4 M := by
    intro M
    have h1 : ∀ x0 y1 x1 x2 y2 : ℕ,
        Kstep (m + 1) x0 y1 * Kstep m x1 y1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 =
        2 * (Kstep (m + 1) x0 y1 * Kstep m x1 y1 * (Kstep 0 x1 x2 * Kstep m x2 y2) * Kstep (m + 2) x0 y2) -
        Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 +
        Kstep (m + 1) x0 y1 * Kstep m x1 y1 * eqQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2 := by
      intro x0 y1 x1 x2 y2; rw [sgnQ_eq_two_lt_sub x1 x2]; ring
    have hR3 : R3 M =
        2 * (∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
          ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep (m + 1) x0 y1 * Kstep m x1 y1 * (Kstep 0 x1 x2 * Kstep m x2 y2) * Kstep (m + 2) x0 y2) -
        (∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
          ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) +
        (∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
          ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            Kstep (m + 1) x0 y1 * Kstep m x1 y1 * eqQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) := by
      dsimp only [R3]; simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hR3]
    have hZ4 : (∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
        ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * (Kstep 0 x1 x2 * Kstep m x2 y2) * Kstep (m + 2) x0 y2) = Z4_disc m M := by
      unfold Z4_disc
      apply Finset.sum_congr rfl; intro x0 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x1 _
      apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y2 hy2
      have hpull : ∀ x2 : ℕ,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * (Kstep 0 x1 x2 * Kstep m x2 y2) * Kstep (m + 2) x0 y2 =
          (Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep (m + 2) x0 y2) * (Kstep 0 x1 x2 * Kstep m x2 y2) := by
        intro x2; ring
      simp_rw [hpull, ← Finset.mul_sum, Kstep_conv_left m M x1 y2 (le_of_lt (Finset.mem_range.mp hy2))]
      ring
    have hT3 : (∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
        ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) = T3_disc m M := by
      unfold T3_disc K_vec_R K_vec_L
      apply Finset.sum_congr rfl; intro x0 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y1 _
      conv_lhs => arg 2; ext x1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y2 _
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x1 _
      apply Finset.sum_congr rfl; intro x2 _; ring
    have hE4 : (∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M,
        ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          Kstep (m + 1) x0 y1 * Kstep m x1 y1 * eqQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) = E4 M := by
      dsimp only [E4]
      apply Finset.sum_congr rfl; intro x0 _
      apply Finset.sum_congr rfl; intro y1 _
      apply Finset.sum_congr rfl; intro x1 hx1
      have hite : ∀ x2 ∈ Finset.range M,
          (∑ y2 ∈ Finset.range M,
            Kstep (m + 1) x0 y1 * Kstep m x1 y1 * eqQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2) =
          if x1 = x2 then
            ∑ y2 ∈ Finset.range M,
              Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep (m + 2) x0 y2
          else 0 := by
        intro x2 _
        unfold eqQ; split_ifs with h
        · simp only [mul_one]
        · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hite]
      simp only [Finset.sum_ite_eq, hx1, ↓reduceIte]
    rw [hZ4, hT3, hE4]
  -- Error bounds E1, E2, E3, E4 = O(M^(4m+7)) -> HasLead (4m+8) _ 0
  have hE1_zero : HasLead (4 * m + 8) E1 0 := by
    apply HasLead_zero_of_le_pow (4 * m + 7) E1 1
    intro M _
    calc |E1 M|
        ≤ ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
            |M1_disc m M x0 x1 * sgnQ x1 x2 * M1_disc m M x2 x0| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _x0 ∈ Finset.range M, ∑ _x1 ∈ Finset.range M, ∑ _x2 ∈ Finset.range M, (M : ℚ) ^ (4 * m + 4) := by
          apply Finset.sum_le_sum; intro x0 _
          apply Finset.sum_le_sum; intro x1 _
          apply Finset.sum_le_sum; intro x2 _
          rw [abs_mul, abs_mul]
          calc |M1_disc m M x0 x1| * |sgnQ x1 x2| * |M1_disc m M x2 x0|
              ≤ (M : ℚ) ^ (2 * m + 2) * 1 * (M : ℚ) ^ (2 * m + 2) :=
                mul_le_mul (mul_le_mul (M1_disc_abs_le m M x0 x1) (sgnQ_abs_le x1 x2) (abs_nonneg _) (by positivity))
                  (M1_disc_abs_le m M x2 x0) (abs_nonneg _) (by positivity)
            _ = (M : ℚ) ^ (4 * m + 4) := by
                have he : 2 * m + 2 + (2 * m + 2) = 4 * m + 4 := by omega
                rw [mul_one, ← pow_add, he]
      _ = 1 * (M : ℚ) ^ (4 * m + 7) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]
          have he : 4 * m + 7 = (4 * m + 4) + 1 + 1 + 1 := by omega
          rw [he, pow_succ, pow_succ, pow_succ]; ring
  have hE2_zero : HasLead (4 * m + 8) E2 0 := by
    apply HasLead_zero_of_le_pow (4 * m + 7) E2 1
    intro M _
    calc |E2 M|
        ≤ ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            |M1_disc m M x0 x1 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 1) x0 y2| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ _x0 ∈ Finset.range M, ∑ _x1 ∈ Finset.range M, ∑ _x2 ∈ Finset.range M, ∑ _y2 ∈ Finset.range M,
            (M : ℚ) ^ (4 * m + 3) := by
          apply Finset.sum_le_sum; intro x0 _
          apply Finset.sum_le_sum; intro x1 _
          apply Finset.sum_le_sum; intro x2 _
          apply Finset.sum_le_sum; intro y2 hy2
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Kstep_nonneg _ _ _), abs_of_nonneg (Kstep_nonneg _ _ _)]
          have a1 := Kstep_le_M_pow m x2 y2 M (le_of_lt (Finset.mem_range.mp hy2))
          have a2 := Kstep_le_M_pow (m + 1) x0 y2 M (le_of_lt (Finset.mem_range.mp hy2))
          calc |M1_disc m M x0 x1| * |sgnQ x1 x2| * Kstep m x2 y2 * Kstep (m + 1) x0 y2
              ≤ (M : ℚ) ^ (2 * m + 2) * 1 * (M : ℚ) ^ m * (M : ℚ) ^ (m + 1) :=
                mul_le_mul (mul_le_mul (mul_le_mul (M1_disc_abs_le m M x0 x1) (sgnQ_abs_le x1 x2) (abs_nonneg _) (by positivity))
                  a1 (Kstep_nonneg _ _ _) (by positivity)) a2 (Kstep_nonneg _ _ _) (by positivity)
            _ = (M : ℚ) ^ (4 * m + 3) := by
                have he : 2 * m + 2 + m + (m + 1) = 4 * m + 3 := by omega
                rw [mul_one, ← pow_add, ← pow_add, he]
      _ = 1 * (M : ℚ) ^ (4 * m + 7) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]
          have he : 4 * m + 7 = (4 * m + 3) + 1 + 1 + 1 + 1 := by omega
          rw [he, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  have hE3_zero : HasLead (4 * m + 8) E3 0 := by
    apply HasLead_zero_of_le_pow (4 * m + 7) E3 1
    intro M _
    calc |E3 M|
        ≤ ∑ x0 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
            ∑ y2 ∈ Finset.range M, |Kstep m x0 y0 * Kstep m x1 y0 * sgnQ x1 x2 * Kstep m x2 y2 * Kstep (m + 2) x0 y2| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
                le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))))
      _ ≤ ∑ _x0 ∈ Finset.range M, ∑ _y0 ∈ Finset.range M, ∑ _x1 ∈ Finset.range M, ∑ _x2 ∈ Finset.range M,
            ∑ _y2 ∈ Finset.range M, (M : ℚ) ^ (4 * m + 2) := by
          apply Finset.sum_le_sum; intro x0 _
          apply Finset.sum_le_sum; intro y0 hy0
          apply Finset.sum_le_sum; intro x1 _
          apply Finset.sum_le_sum; intro x2 _
          apply Finset.sum_le_sum; intro y2 hy2
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (Kstep_nonneg _ _ _), abs_of_nonneg (Kstep_nonneg _ _ _),
              abs_of_nonneg (Kstep_nonneg _ _ _), abs_of_nonneg (Kstep_nonneg _ _ _)]
          have a1 := Kstep_le_M_pow m x0 y0 M (le_of_lt (Finset.mem_range.mp hy0))
          have a2 := Kstep_le_M_pow m x1 y0 M (le_of_lt (Finset.mem_range.mp hy0))
          have a3 := Kstep_le_M_pow m x2 y2 M (le_of_lt (Finset.mem_range.mp hy2))
          have a4 := Kstep_le_M_pow (m + 2) x0 y2 M (le_of_lt (Finset.mem_range.mp hy2))
          calc Kstep m x0 y0 * Kstep m x1 y0 * |sgnQ x1 x2| * Kstep m x2 y2 * Kstep (m + 2) x0 y2
              ≤ (M : ℚ) ^ m * (M : ℚ) ^ m * 1 * (M : ℚ) ^ m * (M : ℚ) ^ (m + 2) :=
                mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (Kstep_nonneg _ _ _) (by positivity))
                  (sgnQ_abs_le x1 x2) (abs_nonneg _) (by positivity)) a3 (Kstep_nonneg _ _ _) (by positivity))
                  a4 (Kstep_nonneg _ _ _) (by positivity)
            _ = (M : ℚ) ^ (4 * m + 2) := by
                have he : m + m + m + (m + 2) = 4 * m + 2 := by omega
                rw [mul_one, ← pow_add, ← pow_add, ← pow_add, he]
      _ = 1 * (M : ℚ) ^ (4 * m + 7) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]
          have he : 4 * m + 7 = (4 * m + 2) + 1 + 1 + 1 + 1 + 1 := by omega
          rw [he, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  have hE4_zero : HasLead (4 * m + 8) E4 0 := by
    apply HasLead_zero_of_le_pow (4 * m + 7) E4 1
    intro M _
    calc |E4 M|
        ≤ ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            |Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep m x1 y2 * Kstep (m + 2) x0 y2| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ _x0 ∈ Finset.range M, ∑ _y1 ∈ Finset.range M, ∑ _x1 ∈ Finset.range M, ∑ _y2 ∈ Finset.range M,
            (M : ℚ) ^ (4 * m + 3) := by
          apply Finset.sum_le_sum; intro x0 _
          apply Finset.sum_le_sum; intro y1 hy1
          apply Finset.sum_le_sum; intro x1 _
          apply Finset.sum_le_sum; intro y2 hy2
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Kstep_nonneg _ _ _) (Kstep_nonneg _ _ _))
              (Kstep_nonneg _ _ _)) (Kstep_nonneg _ _ _))]
          have a1 := Kstep_le_M_pow (m + 1) x0 y1 M (le_of_lt (Finset.mem_range.mp hy1))
          have a2 := Kstep_le_M_pow m x1 y1 M (le_of_lt (Finset.mem_range.mp hy1))
          have a3 := Kstep_le_M_pow m x1 y2 M (le_of_lt (Finset.mem_range.mp hy2))
          have a4 := Kstep_le_M_pow (m + 2) x0 y2 M (le_of_lt (Finset.mem_range.mp hy2))
          calc Kstep (m + 1) x0 y1 * Kstep m x1 y1 * Kstep m x1 y2 * Kstep (m + 2) x0 y2
              ≤ (M : ℚ) ^ (m + 1) * (M : ℚ) ^ m * (M : ℚ) ^ m * (M : ℚ) ^ (m + 2) :=
                mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (Kstep_nonneg _ _ _) (by positivity))
                  a3 (Kstep_nonneg _ _ _) (by positivity)) a4 (Kstep_nonneg _ _ _) (by positivity)
            _ = (M : ℚ) ^ (4 * m + 3) := by
                have he : m + 1 + m + m + (m + 2) = 4 * m + 3 := by omega
                rw [← pow_add, ← pow_add, ← pow_add, he]
      _ = 1 * (M : ℚ) ^ (4 * m + 7) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]
          have he : 4 * m + 7 = (4 * m + 3) + 1 + 1 + 1 + 1 := by omega
          rw [he, pow_succ, pow_succ, pow_succ, pow_succ]; ring
  have hcomb_eq : ∀ M : ℕ, C4_disc m M =
      (-2 * T1_disc m M - 4 * T2_disc m M - 8 * T3_disc m M + 16 * Z4_disc m M) +
      (8 * E4 M + 4 * E3 M + 2 * E2 M - E1 M) := by
    intro M
    rw [hstep1 M, hstep2 M, hstep3 M, hstep4 M]; ring
  have hmain := HasLead_add _ _ _ _ _
    (HasLead_sub _ _ _ _ _
      (HasLead_sub _ _ _ _ _
        (HasLead_const_mul _ (-2) _ _ (HasLead_T1_disc m))
        (HasLead_const_mul _ 4 _ _ (HasLead_T2_disc m)))
      (HasLead_const_mul _ 8 _ _ (HasLead_T3_disc m)))
    (HasLead_const_mul _ 16 _ _ (HasLead_Z4_disc m))
  have herr := HasLead_sub _ _ _ _ _
    (HasLead_add _ _ _ _ _
      (HasLead_add _ _ _ _ _
        (HasLead_const_mul _ 8 _ _ hE4_zero)
        (HasLead_const_mul _ 4 _ _ hE3_zero))
      (HasLead_const_mul _ 2 _ _ hE2_zero))
    hE1_zero
  have htot := HasLead_add _ _ _ _ _ hmain herr
  refine HasLead_congr (4 * m + 8) _ _ _ (fun M _ => (hcomb_eq M).symm) ?_
  convert htot using 1
  have hne : ((m : ℚ) + 2) ≠ 0 := by positivity
  field_simp; ring


/-! ### Part B2: Combinatorics, Cauchy-Binet, Pfaffians (H=3, 5), and Final Glue -/

def ValidH (H n : ℕ) (f : Fin H × Fin n → ℕ) : Prop :=
  ∀ i i' : Fin H, ∀ j j' : Fin n,
    ((i = i' ∧ (j' : ℕ) = (j : ℕ) + 1) → f (i, j) < f (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ j = j') → f (i, j) < f (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → f (i, j) < f (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → f (i, j') < f (i', j))

def WeakValidH (H n : ℕ) (f : Fin H × Fin n → ℕ) : Prop :=
  ∀ i i' : Fin H, ∀ j j' : Fin n,
    ((i = i' ∧ (j' : ℕ) = (j : ℕ) + 1) → f (i, j) < f (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ j = j') → f (i, j) < f (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → f (i, j) < f (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → f (i, j') ≤ f (i', j))

open Classical in
noncomputable def aH (H n : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Fin H × Fin n ≃ Fin (H * n) => ValidH H n (fun p => (M p : ℕ)))).card

open Classical in
noncomputable def StrictMap (H n M : ℕ) : Finset (Fin H × Fin n → Fin M) :=
  Finset.univ.filter (fun f => Function.Injective f ∧ ValidH H n (fun p => (f p : ℕ)))

open Classical in
noncomputable def WeakMap (H n M : ℕ) : Finset (Fin H × Fin n → Fin M) :=
  Finset.univ.filter (fun f => WeakValidH H n (fun p => (f p : ℕ)))

lemma StrictMap_card (H n M : ℕ) :
    (StrictMap H n M).card = aH H n * M.choose (H * n) := by
  classical
  unfold StrictMap aH
  have hchoose : M.choose (H * n) = ((Finset.univ : Finset (Fin M)).powersetCard (H * n)).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hchoose, ← Finset.card_product]
  refine Finset.card_bij
    (fun f hf =>
      let hinj : Function.Injective f := (Finset.mem_filter.mp hf).2.1
      let S : Finset (Fin M) := Finset.univ.image f
      have hS : S.card = H * n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
      let eS : Fin (H * n) ≃o S := S.orderIsoOfFin hS
      let ef : Fin H × Fin n ≃ S :=
        Equiv.ofBijective (fun p => (⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩ : S))
          ⟨fun p q hpq => hinj (congrArg Subtype.val hpq),
           fun y => by
             rcases Finset.mem_image.mp y.2 with ⟨p, _, hp⟩
             exact ⟨p, Subtype.ext hp⟩⟩
      (ef.trans eS.symm.toEquiv, S))
    ?_ ?_ ?_
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨_, hinj, hval⟩
    set S : Finset (Fin M) := Finset.univ.image f
    have hS : S.card = H * n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
    set eS : Fin (H * n) ≃o S := S.orderIsoOfFin hS
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    refine ⟨?_, hS⟩
    have hlt_iff : ∀ p q : Fin H × Fin n,
        ((eS.symm ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩ : Fin (H * n)) : ℕ) <
        ((eS.symm ⟨f q, Finset.mem_image_of_mem f (Finset.mem_univ q)⟩ : Fin (H * n)) : ℕ) ↔
        (f p : ℕ) < (f q : ℕ) := by
      intro p q
      rw [← Fin.lt_iff_val_lt_val, OrderIso.lt_iff_lt eS.symm]
      change f p < f q ↔ (f p : ℕ) < (f q : ℕ)
      exact Fin.lt_iff_val_lt_val
    intro i i' j j'
    have hv := hval i i' j j'
    exact ⟨fun h => (hlt_iff _ _).mpr (hv.1 h),
           fun h => (hlt_iff _ _).mpr (hv.2.1 h),
           fun h => (hlt_iff _ _).mpr (hv.2.2.1 h),
           fun h => (hlt_iff _ _).mpr (hv.2.2.2 h)⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    have hS_eq : Finset.univ.image f₁ = Finset.univ.image f₂ := congrArg Prod.snd heq
    have hN_eq := congrArg Prod.fst heq
    funext p
    have hp := congrArg (fun e => e p) hN_eq
    dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply] at hp
    have hinj₁ : Function.Injective f₁ := (Finset.mem_filter.mp hf₁).2.1
    have hinj₂ : Function.Injective f₂ := (Finset.mem_filter.mp hf₂).2.1
    have hS₁ : (Finset.univ.image f₁).card = H * n := by
      rw [Finset.card_image_of_injective _ hinj₁, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
    have hS₂ : (Finset.univ.image f₂).card = H * n := by
      rw [Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
    have h1 := congrArg (fun x => ((Finset.univ.image f₁).orderEmbOfFin hS₁ x)) hp
    have hl : (Finset.univ.image f₁).orderEmbOfFin hS₁
        (((Finset.univ.image f₁).orderIsoOfFin hS₁).symm ⟨f₁ p, Finset.mem_image_of_mem f₁ (Finset.mem_univ p)⟩) = f₁ p := by
      change (((Finset.univ.image f₁).orderIsoOfFin hS₁)
        (((Finset.univ.image f₁).orderIsoOfFin hS₁).symm ⟨f₁ p, Finset.mem_image_of_mem f₁ (Finset.mem_univ p)⟩)).1 = f₁ p
      simp
    have hr : (Finset.univ.image f₁).orderEmbOfFin hS₁
        (((Finset.univ.image f₂).orderIsoOfFin hS₂).symm ⟨f₂ p, Finset.mem_image_of_mem f₂ (Finset.mem_univ p)⟩) = f₂ p := by
      have hcast : ∀ (S₁ S₂ : Finset (Fin M)) (h₁ : S₁.card = H * n) (h₂ : S₂.card = H * n)
          (hEq : S₁ = S₂) (x : S₂),
          S₁.orderEmbOfFin h₁ ((S₂.orderIsoOfFin h₂).symm x) = x.1 := by
        intro S₁ S₂ h₁ h₂ hEq x; subst hEq
        change ((S₁.orderIsoOfFin h₁) ((S₁.orderIsoOfFin h₁).symm x)).1 = x.1
        simp
      exact hcast _ _ hS₁ hS₂ hS_eq _
    exact hl.symm.trans (h1.trans hr)
  · intro ⟨N, S⟩ hNS
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ] at hNS
    rcases hNS with ⟨hNval, hScard⟩
    let f : Fin H × Fin n → Fin M := fun p => S.orderEmbOfFin hScard (N p)
    have hfinj : Function.Injective f := (S.orderEmbOfFin hScard).injective.comp N.injective
    have hfval : ValidH H n (fun p => (f p : ℕ)) := by
      have hlt : ∀ p q : Fin H × Fin n, (f p : ℕ) < (f q : ℕ) ↔ (N p : ℕ) < (N q : ℕ) := by
        intro p q
        rw [← Fin.lt_def, ← Fin.lt_def]
        exact (S.orderEmbOfFin hScard).lt_iff_lt
      intro i i' j j'
      have hv := hNval i i' j j'
      exact ⟨fun h => (hlt _ _).mpr (hv.1 h),
             fun h => (hlt _ _).mpr (hv.2.1 h),
             fun h => (hlt _ _).mpr (hv.2.2.1 h),
             fun h => (hlt _ _).mpr (hv.2.2.2 h)⟩
    have hfmem : f ∈ Finset.univ.filter (fun g : Fin H × Fin n → Fin M => Function.Injective g ∧ ValidH H n (fun p => (g p : ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hfinj, hfval⟩
    refine ⟨f, hfmem, ?_⟩
    have himg : Finset.univ.image f = S := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, rfl⟩; exact S.orderEmbOfFin_mem hScard (N p)
      · intro hy
        let k := (S.orderIsoOfFin hScard).symm ⟨y, hy⟩
        refine ⟨N.symm k, ?_⟩
        change ((S.orderIsoOfFin hScard) (N (N.symm k))).1 = y
        simp [k]
    apply Prod.ext
    · ext p
      dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply]
      have hcast : ∀ (S₁ S₂ : Finset (Fin M)) (h₁ : S₁.card = H * n) (h₂ : S₂.card = H * n)
          (hEq : S₁ = S₂) (k : Fin (H * n)),
          ((S₁.orderIsoOfFin h₁).symm ⟨S₂.orderEmbOfFin h₂ k, by rw [hEq]; exact S₂.orderEmbOfFin_mem h₂ k⟩ : Fin (H * n)) = k := by
        intro S₁ S₂ h₁ h₂ hEq k; subst hEq
        change (S₁.orderIsoOfFin h₁).symm (S₁.orderIsoOfFin h₁ k) = k
        simp
      have hk := hcast (Finset.univ.image f) S
        (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, Fintype.card_fin]) hScard himg (N p)
      exact congrArg Fin.val hk
    · exact himg

lemma HasLead_WeakMap (H n : ℕ) (hHn : 1 ≤ H * n) :
    HasLead (H * n) (fun M => ((WeakMap H n M).card : ℚ)) ((aH H n : ℚ) / ((H * n).factorial : ℚ)) := by
  classical
  have hS : HasLead (H * n) (fun M => ((StrictMap H n M).card : ℚ))
      ((aH H n : ℚ) / ((H * n).factorial : ℚ)) := by
    have h := HasLead_const_mul (H * n) (aH H n : ℚ) (fun M => (M.choose (H * n) : ℚ))
      (1 / ((H * n).factorial : ℚ)) (HasLead_choose (H * n))
    have h' : HasLead (H * n) (fun M => (aH H n : ℚ) * (M.choose (H * n) : ℚ))
        ((aH H n : ℚ) / ((H * n).factorial : ℚ)) := by
      convert h using 1; ring
    refine HasLead_congr (H * n) _ _ _ (fun M _ => ?_) h'
    rw [StrictMap_card, Nat.cast_mul]
  have hdiff : HasLead (H * n) (fun M => ((WeakMap H n M).card : ℚ) - ((StrictMap H n M).card : ℚ)) 0 := by
    have hex : ∃ d' : ℕ, H * n = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rcases hex with ⟨d', hd'⟩
    rw [hd']
    apply HasLead_zero_of_le_pow d' _ ((H * n : ℚ) ^ 2)
    intro M hM
    have hsub : StrictMap H n M ⊆ WeakMap H n M := by
      intro f hf; simp only [StrictMap, WeakMap, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro i i' j j'
      have hv := hf.2 i i' j j'
      exact ⟨hv.1, hv.2.1, hv.2.2.1, fun h => le_of_lt (hv.2.2.2 h)⟩
    have hcard_diff : ((WeakMap H n M).card : ℚ) - ((StrictMap H n M).card : ℚ) =
        (((WeakMap H n M \ StrictMap H n M).card : ℕ) : ℚ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hcard_diff, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsdiff_sub : WeakMap H n M \ StrictMap H n M ⊆
        (Finset.univ.filter (fun pq : (Fin H × Fin n) × (Fin H × Fin n) => pq.1 ≠ pq.2)).biUnion
          (fun pq => Finset.univ.filter (fun f : Fin H × Fin n → Fin M => f pq.1 = f pq.2)) := by
      intro f hf
      rw [Finset.mem_sdiff] at hf
      have hninj : ¬ Function.Injective f := by
        intro hinj
        apply hf.2
        simp only [StrictMap, WeakMap, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        refine ⟨hinj, fun i i' j j' => ?_⟩
        have hv := hf.1 i i' j j'
        refine ⟨hv.1, hv.2.1, hv.2.2.1, fun h => lt_of_le_of_ne (hv.2.2.2 h) ?_⟩
        intro heq
        have hp : ((i, j') : Fin H × Fin n) = (i', j) := hinj (Fin.ext heq)
        have hi : (i : ℕ) = (i' : ℕ) := congrArg (fun p : Fin H × Fin n => (p.1 : ℕ)) hp
        omega
      unfold Function.Injective at hninj
      push Not at hninj
      rcases hninj with ⟨p, q, hpq_eq, hpq_ne⟩
      rw [Finset.mem_biUnion]
      exact ⟨(p, q), by simp [hpq_ne], by simp [hpq_eq]⟩
    have hcard_pair : ∀ pq : (Fin H × Fin n) × (Fin H × Fin n), pq.1 ≠ pq.2 →
        (Finset.univ.filter (fun f : Fin H × Fin n → Fin M => f pq.1 = f pq.2)).card ≤ M ^ d' := by
      intro ⟨p, q⟩ hpq
      have hbij : (Finset.univ.filter (fun f : Fin H × Fin n → Fin M => f p = f q)).card =
          Fintype.card ({x : Fin H × Fin n // x ≠ p} → Fin M) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun f _ x => f x.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.mp hf₁).2
          have h2 := (Finset.mem_filter.mp hf₂).2
          funext x
          by_cases hx : x = p
          · subst hx; rw [h1, h2]
            exact congrFun heq ⟨q, hpq.symm⟩
          · exact congrFun heq ⟨x, hx⟩
        · intro g _
          refine ⟨fun x => if hx : x = p then g ⟨q, hpq.symm⟩ else g ⟨x, hx⟩, ?_, ?_⟩
          · simp [hpq.symm]
          · funext ⟨x, hx⟩; simp [dif_neg hx]
      have hsub_card : Fintype.card {x : Fin H × Fin n // x ≠ p} = d' := by
        rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_unique, hd', Nat.add_sub_cancel]
      rw [hbij, Fintype.card_fun, Fintype.card_fin, hsub_card]
    have hle_nat : (WeakMap H n M \ StrictMap H n M).card ≤ (H * n) ^ 2 * M ^ d' := by
      calc (WeakMap H n M \ StrictMap H n M).card
          ≤ ((Finset.univ.filter (fun pq : (Fin H × Fin n) × (Fin H × Fin n) => pq.1 ≠ pq.2)).biUnion
              (fun pq => Finset.univ.filter (fun f : Fin H × Fin n → Fin M => f pq.1 = f pq.2))).card :=
            Finset.card_le_card hsdiff_sub
        _ ≤ ∑ pq ∈ Finset.univ.filter (fun pq : (Fin H × Fin n) × (Fin H × Fin n) => pq.1 ≠ pq.2),
              (Finset.univ.filter (fun f : Fin H × Fin n → Fin M => f pq.1 = f pq.2)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _pq ∈ Finset.univ.filter (fun pq : (Fin H × Fin n) × (Fin H × Fin n) => pq.1 ≠ pq.2),
              M ^ d' := Finset.sum_le_sum fun pq hpq => hcard_pair pq (Finset.mem_filter.mp hpq).2
        _ = (Finset.univ.filter (fun pq : (Fin H × Fin n) × (Fin H × Fin n) => pq.1 ≠ pq.2)).card * M ^ d' := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.univ : Finset ((Fin H × Fin n) × (Fin H × Fin n))).card * M ^ d' :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = (H * n) ^ 2 * M ^ d' := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
                Fintype.card_fin, sq]
    exact_mod_cast hle_nat
  have hadd := HasLead_add (H * n) _ _ _ _ hS hdiff
  rw [add_zero] at hadd
  exact HasLead_congr (H * n) _ _ _ (fun M _ => by ring) hadd

/-! ### Interlacing columns, 1-step determinant, and discrete Cauchy-Binet -/

open Classical in
noncomputable def StrictCol (H M : ℕ) : Finset (Fin H → Fin M) :=
  Finset.univ.filter StrictMono

def Interlace (H M : ℕ) (c d : Fin H → Fin M) : Prop :=
  (∀ i : Fin H, (c i : ℕ) < (d i : ℕ)) ∧
  (∀ i : ℕ, ∀ hi : i + 1 < H, (d ⟨i, by omega⟩ : ℕ) ≤ (c ⟨i + 1, hi⟩ : ℕ))

def Kmat (H M : ℕ) (K : ℕ → ℕ → ℚ) (c d : Fin H → Fin M) : Matrix (Fin H) (Fin H) ℚ :=
  Matrix.of fun i k => K (c i : ℕ) (d k : ℕ)

open Classical in
lemma det_Kstep0_eq_interlace (H M : ℕ) (c d : Fin H → Fin M)
    (hc : StrictMono c) (hd : StrictMono d) :
    (Kmat H M (Kstep 0) c d).det = if Interlace H M c d then 1 else 0 := by
  by_cases hint : Interlace H M c d
  · rw [if_pos hint]
    have hUT : (Kmat H M (Kstep 0) c d).BlockTriangular id := by
      intro i k hik
      have hki : (k : ℕ) < (i : ℕ) := hik
      have hiH : (i : ℕ) < H := i.2
      change Kstep 0 (c i : ℕ) (d k : ℕ) = 0
      rw [Kstep_zero_eq, if_neg]
      have hk1 : (k : ℕ) + 1 < H := by omega
      have h1 : (d k : ℕ) ≤ (c ⟨(k : ℕ) + 1, hk1⟩ : ℕ) := hint.2 (k : ℕ) hk1
      have h2 : (c ⟨(k : ℕ) + 1, hk1⟩ : ℕ) ≤ (c i : ℕ) := by
        have hle : (⟨(k : ℕ) + 1, hk1⟩ : Fin H) ≤ i := by
          change (k : ℕ) + 1 ≤ (i : ℕ); omega
        exact Fin.le_iff_val_le_val.mp (hc.monotone hle)
      omega
    rw [Matrix.det_of_upperTriangular hUT]
    apply Finset.prod_eq_one; intro i _
    change Kstep 0 (c i : ℕ) (d i : ℕ) = 1
    rw [Kstep_zero_eq, if_pos (hint.1 i)]
  · rw [if_neg hint]
    by_cases h1 : ∀ i : Fin H, (c i : ℕ) < (d i : ℕ)
    · have hex : ∃ i : ℕ, ∃ hi : i + 1 < H, (c ⟨i + 1, hi⟩ : ℕ) < (d ⟨i, by omega⟩ : ℕ) := by
        by_contra hno; push Not at hno
        exact hint ⟨h1, hno⟩
      classical
      let P : ℕ → Prop := fun i => ∃ hi : i + 1 < H, (c ⟨i + 1, hi⟩ : ℕ) < (d ⟨i, by omega⟩ : ℕ)
      let i0 := Nat.find hex
      have hi0_spec : P i0 := Nat.find_spec hex
      rcases hi0_spec with ⟨hi0H, hlt0⟩
      have hmin : ∀ k : ℕ, ∀ hk : k < i0, (d ⟨k, by omega⟩ : ℕ) ≤ (c ⟨k + 1, by omega⟩ : ℕ) := by
        intro k hk
        have hnot : ¬ P k := Nat.find_min hex hk
        dsimp only [P] at hnot; push Not at hnot
        exact hnot (by omega)
      have hrow : (Kmat H M (Kstep 0) c d) ⟨i0, by omega⟩ = (Kmat H M (Kstep 0) c d) ⟨i0 + 1, hi0H⟩ := by
        funext k
        change Kstep 0 (c ⟨i0, by omega⟩ : ℕ) (d k : ℕ) = Kstep 0 (c ⟨i0 + 1, hi0H⟩ : ℕ) (d k : ℕ)
        rw [Kstep_zero_eq, Kstep_zero_eq]
        by_cases hk : (k : ℕ) < i0
        · have hdk : (d k : ℕ) ≤ (c ⟨(k : ℕ) + 1, by omega⟩ : ℕ) := hmin (k : ℕ) hk
          have hle1 : (c ⟨(k : ℕ) + 1, by omega⟩ : ℕ) ≤ (c ⟨i0, by omega⟩ : ℕ) :=
            Fin.le_iff_val_le_val.mp (hc.monotone (show (⟨(k : ℕ) + 1, by omega⟩ : Fin H) ≤ ⟨i0, by omega⟩ by
              change (k : ℕ) + 1 ≤ i0; omega))
          have hle2 : (c ⟨i0, by omega⟩ : ℕ) < (c ⟨i0 + 1, hi0H⟩ : ℕ) :=
            Fin.lt_def.mp (hc (show (⟨i0, by omega⟩ : Fin H) < ⟨i0 + 1, hi0H⟩ by
              change i0 < i0 + 1; omega))
          rw [if_neg (by omega), if_neg (by omega)]
        · have hdi : (d ⟨i0, by omega⟩ : ℕ) ≤ (d k : ℕ) :=
            Fin.le_iff_val_le_val.mp (hd.monotone (show (⟨i0, by omega⟩ : Fin H) ≤ k by
              change i0 ≤ (k : ℕ); omega))
          have hci : (c ⟨i0, by omega⟩ : ℕ) < (c ⟨i0 + 1, hi0H⟩ : ℕ) :=
            Fin.lt_def.mp (hc (show (⟨i0, by omega⟩ : Fin H) < ⟨i0 + 1, hi0H⟩ by
              change i0 < i0 + 1; omega))
          rw [if_pos (by omega), if_pos (by omega)]
      have hne : (⟨i0, by omega⟩ : Fin H) ≠ ⟨i0 + 1, hi0H⟩ := by
        intro h; have hv : i0 = i0 + 1 := congrArg Fin.val h; omega
      exact Matrix.det_zero_of_row_eq hne hrow
    · push Not at h1
      rcases h1 with ⟨i0, hle0⟩
      rw [← Matrix.det_transpose, Matrix.det_apply]
      apply Finset.sum_eq_zero; intro σ _
      have hex_r : ∃ r : Fin H, (i0 : ℕ) ≤ (r : ℕ) ∧ (σ r : ℕ) ≤ (i0 : ℕ) := by
        by_contra hno; push Not at hno
        let A : Finset (Fin H) := Finset.univ.filter (fun r : Fin H => (i0 : ℕ) ≤ (r : ℕ))
        let B : Finset (Fin H) := Finset.univ.filter (fun k : Fin H => (i0 : ℕ) < (k : ℕ))
        have himg : A.image σ ⊆ B := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hno r (Finset.mem_filter.mp hr).2
        have hcardA : A.card = H - (i0 : ℕ) := by
          have hbij : A.card = (Finset.Ico (i0 : ℕ) H).card := by
            refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
            · intro r hr; simp only [A, Finset.mem_filter, Finset.mem_Ico] at hr ⊢; exact ⟨hr.2, r.2⟩
            · intro a _ b _ h; exact Fin.ext h
            · intro k hk; refine ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, ?_, rfl⟩
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_Ico.mp hk).1
          rw [hbij, Nat.card_Ico]
        have hcardB : B.card = H - ((i0 : ℕ) + 1) := by
          have hbij : B.card = (Finset.Ico ((i0 : ℕ) + 1) H).card := by
            refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
            · intro k hk; simp only [B, Finset.mem_filter, Finset.mem_Ico] at hk ⊢; exact ⟨hk.2, k.2⟩
            · intro a _ b _ h; exact Fin.ext h
            · intro k hk; refine ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩, ?_, rfl⟩
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_Ico.mp hk).1
          rw [hbij, Nat.card_Ico]
        have hle := Finset.card_le_card himg
        rw [Finset.card_image_of_injective _ σ.injective, hcardA, hcardB] at hle
        have := i0.2; omega
      rcases hex_r with ⟨r, hr1, hr2⟩
      have hzero : (Kmat H M (Kstep 0) c d).transpose (σ r) r = 0 := by
        change Kstep 0 (c r : ℕ) (d (σ r) : ℕ) = 0
        rw [Kstep_zero_eq, if_neg]
        have hcr : (c i0 : ℕ) ≤ (c r : ℕ) := Fin.le_iff_val_le_val.mp (hc.monotone (Fin.le_iff_val_le_val.mpr hr1))
        have hdr : (d (σ r) : ℕ) ≤ (d i0 : ℕ) := Fin.le_iff_val_le_val.mp (hd.monotone (Fin.le_iff_val_le_val.mpr hr2))
        omega
      have hprod : ∏ i : Fin H, (Kmat H M (Kstep 0) c d).transpose (σ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) hzero
      rw [hprod, smul_zero]

lemma strict_perm_sum {H M : ℕ} (f : (Fin H → Fin M) → ℚ)
    (hzero : ∀ z : Fin H → Fin M, ¬ Function.Injective z → f z = 0) :
    ∑ z : Fin H → Fin M, f z =
      ∑ c ∈ StrictCol H M, ∑ σ : Equiv.Perm (Fin H), f (c ∘ σ) := by
  classical
  have hfilt : ∑ z : Fin H → Fin M, f z =
      ∑ z ∈ Finset.univ.filter Function.Injective, f z := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hzn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzn
    exact hzero z hzn
  rw [hfilt, ← Finset.sum_product']
  refine Finset.sum_bij (fun z hz =>
      let hinj : Function.Injective z := (Finset.mem_filter.mp hz).2
      let S : Finset (Fin M) := Finset.univ.image z
      have hS : S.card = H := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let eS : Fin H ≃o S := S.orderIsoOfFin hS
      let ez : Fin H ≃ S :=
        Equiv.ofBijective (fun i => (⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩ : S))
          ⟨fun i j hij => hinj (congrArg Subtype.val hij),
           fun y => by rcases Finset.mem_image.mp y.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
      (fun i => S.orderEmbOfFin hS i, ez.trans eS.symm.toEquiv)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_product, StrictCol, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact (Finset.univ.image z).orderEmbOfFin _ |>.strictMono
  · intro z₁ hz₁ z₂ hz₂ heq
    have hS₁ : (Finset.univ.image z₁).card = H := by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hz₁).2, Finset.card_univ, Fintype.card_fin]
    have hS₂ : (Finset.univ.image z₂).card = H := by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hz₂).2, Finset.card_univ, Fintype.card_fin]
    have hc_eq : (fun i => (Finset.univ.image z₁).orderEmbOfFin hS₁ i) =
        (fun i => (Finset.univ.image z₂).orderEmbOfFin hS₂ i) := congrArg Prod.fst heq
    have hσ_eq := congrArg Prod.snd heq
    funext i
    have h1 : ((Finset.univ.image z₁).orderEmbOfFin hS₁ (((Finset.univ.image z₁).orderIsoOfFin hS₁).symm
        ⟨z₁ i, Finset.mem_image_of_mem z₁ (Finset.mem_univ i)⟩)) = z₁ i := by
      change (((Finset.univ.image z₁).orderIsoOfFin hS₁) (((Finset.univ.image z₁).orderIsoOfFin hS₁).symm _)).1 = z₁ i
      simp
    have h2 : ((Finset.univ.image z₂).orderEmbOfFin hS₂ (((Finset.univ.image z₂).orderIsoOfFin hS₂).symm
        ⟨z₂ i, Finset.mem_image_of_mem z₂ (Finset.mem_univ i)⟩)) = z₂ i := by
      change (((Finset.univ.image z₂).orderIsoOfFin hS₂) (((Finset.univ.image z₂).orderIsoOfFin hS₂).symm _)).1 = z₂ i
      simp
    rw [← h1, ← h2]
    have hσi : ((Finset.univ.image z₁).orderIsoOfFin hS₁).symm
        ⟨z₁ i, Finset.mem_image_of_mem z₁ (Finset.mem_univ i)⟩ =
        ((Finset.univ.image z₂).orderIsoOfFin hS₂).symm
        ⟨z₂ i, Finset.mem_image_of_mem z₂ (Finset.mem_univ i)⟩ :=
      congrArg (fun σ => σ i) hσ_eq
    rw [hσi]
    exact congrFun hc_eq _
  · intro ⟨c, σ⟩ hcσ
    have hc_mono : StrictMono c := (Finset.mem_filter.mp (Finset.mem_product.mp hcσ).1).2
    have hcinj : Function.Injective (c ∘ σ) := hc_mono.injective.comp σ.injective
    refine ⟨c ∘ σ, by simp [hcinj], ?_⟩
    have himg : Finset.univ.image (c ∘ σ) = Finset.univ.image c := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
    have hc_emb : ∀ (S : Finset (Fin M)) (hS : S.card = H), S = Finset.univ.image c →
        (fun i => S.orderEmbOfFin hS i) = c := by
      intro S hS hEq
      exact (Finset.orderEmbOfFin_unique hS
        (fun i => by rw [hEq]; exact Finset.mem_image_of_mem c (Finset.mem_univ i)) hc_mono).symm
    have hSc : (Finset.univ.image (c ∘ σ)).card = H := by
      rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]
    have hfst : (fun i => (Finset.univ.image (c ∘ σ)).orderEmbOfFin hSc i) = c :=
      hc_emb _ hSc himg
    apply Prod.ext hfst
    ext i
    have hval : c (((Finset.univ.image (c ∘ σ)).orderIsoOfFin hSc).symm
        ⟨c (σ i), Finset.mem_image_of_mem (c ∘ σ) (Finset.mem_univ i)⟩) = c (σ i) := by
      rw [← congrFun hfst]
      change (((Finset.univ.image (c ∘ σ)).orderIsoOfFin hSc)
        (((Finset.univ.image (c ∘ σ)).orderIsoOfFin hSc).symm _)).1 = c (σ i)
      simp
    exact congrArg Fin.val (hc_mono.injective hval)
  · intro z hz
    have hSz : (Finset.univ.image z).card = H := by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hz).2, Finset.card_univ, Fintype.card_fin]
    congr 1; funext i
    change z i = (((Finset.univ.image z).orderIsoOfFin hSz)
      (((Finset.univ.image z).orderIsoOfFin hSz).symm ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩)).1
    simp

lemma cauchy_binet_strict (H M : ℕ) (K1 K2 : ℕ → ℕ → ℚ) (c d : Fin H → Fin M) :
    ∑ z ∈ StrictCol H M, (Kmat H M K1 c z).det * (Kmat H M K2 z d).det =
      (Kmat H M (fun a b => ∑ t ∈ Finset.range M, K1 a t * K2 t b) c d).det := by
  classical
  have hRHS : (Kmat H M (fun a b => ∑ t ∈ Finset.range M, K1 a t * K2 t b) c d).det =
      ∑ z : Fin H → Fin M, (∏ i : Fin H, K1 (c i : ℕ) (z i : ℕ)) * (Kmat H M K2 z d).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin H),
        Equiv.Perm.sign σ • (∏ i : Fin H, (Kmat H M (fun a b => ∑ t ∈ Finset.range M, K1 a t * K2 t b) c d).transpose (σ i) i) =
        ∑ z : Fin H → Fin M, (∏ i : Fin H, K1 (c i : ℕ) (z i : ℕ)) *
          (Equiv.Perm.sign σ • ∏ i : Fin H, K2 (z i : ℕ) (d (σ i) : ℕ)) := by
      intro σ
      have hfin : ∀ i : Fin H,
          (Kmat H M (fun a b => ∑ t ∈ Finset.range M, K1 a t * K2 t b) c d).transpose (σ i) i =
          ∑ t : Fin M, K1 (c i : ℕ) (t : ℕ) * K2 (t : ℕ) (d (σ i) : ℕ) := by
        intro i; change ∑ t ∈ Finset.range M, K1 (c i : ℕ) t * K2 t (d (σ i) : ℕ) = _
        exact (Fin.sum_univ_eq_sum_range (fun t => K1 (c i : ℕ) t * K2 t (d (σ i) : ℕ)) M).symm
      simp_rw [hfin]
      rw [Fintype.prod_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [Finset.prod_mul_distrib, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [← Finset.mul_sum, ← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [hRHS]
  rw [strict_perm_sum (fun z => (∏ i : Fin H, K1 (c i : ℕ) (z i : ℕ)) * (Kmat H M K2 z d).det)]
  · apply Finset.sum_congr rfl; intro z _
    have hperm : ∀ σ : Equiv.Perm (Fin H),
        (Kmat H M K2 (z ∘ σ) d).det = (Equiv.Perm.sign σ : ℚ) * (Kmat H M K2 z d).det := by
      intro σ
      have hsub : Kmat H M K2 (z ∘ σ) d = (Kmat H M K2 z d).submatrix σ id := rfl
      rw [hsub, Matrix.det_permute]
    simp_rw [hperm]
    have hfac : (∑ σ : Equiv.Perm (Fin H),
        (∏ i : Fin H, K1 (c i : ℕ) ((z ∘ σ) i : ℕ)) * ((Equiv.Perm.sign σ : ℚ) * (Kmat H M K2 z d).det)) =
        (∑ σ : Equiv.Perm (Fin H), Equiv.Perm.sign σ • (∏ i : Fin H, K1 (c i : ℕ) (z (σ i) : ℕ))) *
          (Kmat H M K2 z d).det := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]; simp only [Function.comp_apply]; ring
    rw [hfac, ← Matrix.det_transpose (Kmat H M K1 c z), Matrix.det_apply]
    rfl
  · intro z hninj
    unfold Function.Injective at hninj; push Not at hninj
    rcases hninj with ⟨i, j, hij_eq, hij_ne⟩
    have hrow : Kmat H M K2 z d i = Kmat H M K2 z d j := by
      funext k; change K2 (z i : ℕ) (d k : ℕ) = K2 (z j : ℕ) (d k : ℕ); rw [hij_eq]
    rw [Matrix.det_zero_of_row_eq hij_ne hrow, mul_zero]

open Classical in
noncomputable def W_chain (H M : ℕ) : ℕ → (Fin H → Fin M) → (Fin H → Fin M) → ℚ
  | 0, c, d => if Interlace H M c d then 1 else 0
  | k + 1, c, d => ∑ z ∈ StrictCol H M, W_chain H M k c z * (if Interlace H M z d then 1 else 0)

lemma WeakMap_eq_sum_det (H m M : ℕ) :
    ((WeakMap H (m + 2) M).card : ℚ) =
      ∑ c ∈ StrictCol H M, ∑ d ∈ StrictCol H M, (Kmat H M (Kstep m) c d).det := by
  classical
  have hW_det : ∀ k : ℕ, ∀ c ∈ StrictCol H M, ∀ d ∈ StrictCol H M,
      W_chain H M k c d = (Kmat H M (Kstep k) c d).det := by
    intro k
    induction k with
    | zero =>
      intro c hc d hd
      simp only [W_chain]
      exact (det_Kstep0_eq_interlace H M c d (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2).symm
    | succ k ih =>
      intro c hc d hd
      simp only [W_chain]
      have h1 : ∀ z ∈ StrictCol H M,
          W_chain H M k c z * (if Interlace H M z d then 1 else 0) =
          (Kmat H M (Kstep k) c z).det * (Kmat H M (Kstep 0) z d).det := by
        intro z hz
        rw [ih c hc z hz, det_Kstep0_eq_interlace H M z d (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hd).2]
      rw [Finset.sum_congr rfl h1, cauchy_binet_strict]
      congr 1
      ext i j
      change ∑ t ∈ Finset.range M, Kstep k (c i : ℕ) t * Kstep 0 t (d j : ℕ) = Kstep (k + 1) (c i : ℕ) (d j : ℕ)
      exact Kstep_conv_right k M (c i : ℕ) (d j : ℕ) (le_of_lt (d j).2)
  -- Bijection between WeakMap H (k+2) M and chains of length k+2!
  have hW_card : ∀ k : ℕ,
      ((WeakMap H (k + 2) M).card : ℚ) = ∑ c ∈ StrictCol H M, ∑ d ∈ StrictCol H M, W_chain H M k c d := by
    intro k
    -- Prove by induction on k that for fixed last column d, count of ValidH H (k+2) M with last col = d is ∑ c, W_chain H M k c d
    have hcol : ∀ k : ℕ, ∀ d ∈ StrictCol H M,
        (((WeakMap H (k + 2) M).filter (fun f => (fun i => f (i, ⟨k + 1, by omega⟩)) = d)).card : ℚ) =
          ∑ c ∈ StrictCol H M, W_chain H M k c d := by
      intro k
      induction k with
      | zero =>
        intro d hd
        have hbij : ((WeakMap H 2 M).filter (fun f => (fun i => f (i, ⟨1, by omega⟩)) = d)).card =
            ((StrictCol H M).filter (fun c => Interlace H M c d)).card := by
          refine Finset.card_bij (fun f _ i => f (i, ⟨0, by omega⟩)) ?_ ?_ ?_
          · intro f hf
            have hfm := Finset.mem_filter.mp hf
            have hval : WeakValidH H 2 (fun p => (f p : ℕ)) := (Finset.mem_filter.mp hfm.1).2
            have hfd : (fun i => f (i, ⟨1, by omega⟩)) = d := hfm.2
            simp only [StrictCol, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_, ?_⟩
            · intro i₁ i₂ h12
              have hlt : ∀ a b : ℕ, a < b → ∀ ha : a < H, ∀ hb : b < H,
                  (f (⟨a, ha⟩, ⟨0, by omega⟩) : ℕ) < (f (⟨b, hb⟩, ⟨0, by omega⟩) : ℕ) := by
                intro a b hab
                induction b with
                | zero => omega
                | succ b ihb =>
                  intro ha hb
                  by_cases h : a = b
                  · subst h; exact (hval ⟨a, ha⟩ ⟨a + 1, hb⟩ ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 ⟨rfl, rfl⟩
                  · exact lt_trans (ihb (by omega) ha (by omega))
                      ((hval ⟨b, by omega⟩ ⟨b + 1, hb⟩ ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 ⟨rfl, rfl⟩)
              exact Fin.lt_def.mpr (hlt i₁.1 i₂.1 h12 i₁.2 i₂.2)
            · intro i
              rw [← congrFun hfd i]
              exact (hval i i ⟨0, by omega⟩ ⟨1, by omega⟩).1 ⟨rfl, rfl⟩
            · intro i hi
              rw [← congrFun hfd ⟨i, by omega⟩]
              exact (hval ⟨i, by omega⟩ ⟨i + 1, hi⟩ ⟨0, by omega⟩ ⟨1, by omega⟩).2.2.2 ⟨rfl, rfl⟩
          · intro f₁ hf₁ f₂ hf₂ heq
            have hd₁ := (Finset.mem_filter.mp hf₁).2
            have hd₂ := (Finset.mem_filter.mp hf₂).2
            funext ⟨i, j⟩
            fin_cases j
            · exact congrFun heq i
            · exact (congrFun hd₁ i).trans (congrFun hd₂ i).symm
          · intro c hc
            simp only [StrictCol, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rcases hc with ⟨hc_mono, hint⟩
            have hd_mono : StrictMono d := (Finset.mem_filter.mp hd).2
            refine ⟨fun p => if p.2.1 = 0 then c p.1 else d p.1, ?_, ?_⟩
            · simp only [WeakMap, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, by funext i; simp⟩
              intro i i' j j'
              refine ⟨?_, ?_, ?_, ?_⟩
              · rintro ⟨rfl, hj⟩
                have hj0 : j.1 = 0 := by omega
                have hj1 : j'.1 = 1 := by omega
                simp only [hj0, hj1, ↓reduceIte, Nat.one_ne_zero]; exact hint.1 i
              · rintro ⟨hi, rfl⟩
                have hii' : i < i' := Fin.lt_def.mpr (by omega)
                by_cases hj : j.1 = 0
                · simp only [hj, ↓reduceIte]; exact Fin.lt_def.mp (hc_mono hii')
                · simp only [hj, ↓reduceIte]; exact Fin.lt_def.mp (hd_mono hii')
              · rintro ⟨hi, hj⟩
                have hj0 : j.1 = 0 := by omega
                have hj1 : j'.1 = 1 := by omega
                simp only [hj0, hj1, ↓reduceIte, Nat.one_ne_zero]
                have hii' : i < i' := Fin.lt_def.mpr (by omega)
                exact lt_trans (hint.1 i) (Fin.lt_def.mp (hd_mono hii'))
              · rintro ⟨hi, hj⟩
                have hj0 : j.1 = 0 := by omega
                have hj1 : j'.1 = 1 := by omega
                simp only [hj0, hj1, ↓reduceIte, Nat.one_ne_zero]
                have hi1 : i.1 + 1 < H := by omega
                have h1 := hint.2 i.1 hi1
                have heq' : i' = ⟨i.1 + 1, hi1⟩ := Fin.ext hi
                rw [heq']; exact h1
            · funext i; simp
        rw [hbij]
        have hsum : ∑ c ∈ StrictCol H M, W_chain H M 0 c d =
            (((StrictCol H M).filter (fun c => Interlace H M c d)).card : ℚ) := by
          simp only [W_chain]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hsum.symm
      | succ k ih =>
        intro d hd
        -- Partition by the penultimate column z = f (·, k+1)
        have hpart : ((WeakMap H (k + 3) M).filter (fun f => (fun i => f (i, ⟨k + 2, by omega⟩)) = d)).card =
            ∑ z ∈ StrictCol H M,
              if Interlace H M z d then
                ((WeakMap H (k + 2) M).filter (fun g => (fun i => g (i, ⟨k + 1, by omega⟩)) = z)).card
              else 0 := by
          rw [← Finset.sum_filter]
          have hfiber : ((WeakMap H (k + 3) M).filter (fun f => (fun i => f (i, ⟨k + 2, by omega⟩)) = d)).card =
              ∑ z ∈ (StrictCol H M).filter (fun z => Interlace H M z d),
                (((WeakMap H (k + 3) M).filter (fun f => (fun i => f (i, ⟨k + 2, by omega⟩)) = d)).filter
                  (fun f => (fun i => f (i, ⟨k + 1, by omega⟩)) = z)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext f
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, WeakMap, StrictCol]
              constructor
              · rintro ⟨hval, hfd⟩
                refine ⟨fun i => f (i, ⟨k + 1, by omega⟩), ⟨?_, ?_, ?_⟩, ⟨hval, hfd⟩, rfl⟩
                · intro i₁ i₂ h12
                  have hlt : ∀ a b : ℕ, a < b → ∀ ha : a < H, ∀ hb : b < H,
                      (f (⟨a, ha⟩, ⟨k + 1, by omega⟩) : ℕ) < (f (⟨b, hb⟩, ⟨k + 1, by omega⟩) : ℕ) := by
                    intro a b hab
                    induction b with
                    | zero => omega
                    | succ b ihb =>
                      intro ha hb
                      by_cases h : a = b
                      · subst h; exact (hval ⟨a, ha⟩ ⟨a + 1, hb⟩ ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩).2.1 ⟨rfl, rfl⟩
                      · exact lt_trans (ihb (by omega) ha (by omega))
                          ((hval ⟨b, by omega⟩ ⟨b + 1, hb⟩ ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩).2.1 ⟨rfl, rfl⟩)
                  exact Fin.lt_iff_val_lt_val.mpr (hlt i₁.1 i₂.1 h12 i₁.2 i₂.2)
                · intro i; rw [← congrFun hfd i]
                  exact (hval i i ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩).1 ⟨rfl, rfl⟩
                · intro i hi; rw [← congrFun hfd ⟨i, by omega⟩]
                  exact (hval ⟨i, by omega⟩ ⟨i + 1, hi⟩ ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩).2.2.2 ⟨rfl, rfl⟩
              · rintro ⟨_, _, ⟨hval, hfd⟩, _⟩; exact ⟨hval, hfd⟩
            · intro z₁ _ z₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro f hf₁ hf₂
              exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
          rw [hfiber]
          apply Finset.sum_congr rfl; intro z hz
          have hzd : Interlace H M z d := (Finset.mem_filter.mp hz).2
          have hd_mono : StrictMono d := (Finset.mem_filter.mp hd).2
          refine Finset.card_bij (fun f _ p => f (p.1, ⟨p.2.1, by omega⟩)) ?_ ?_ ?_
          · intro f hf
            have h1 := Finset.mem_filter.mp hf
            have h2 := Finset.mem_filter.mp h1.1
            have hval : WeakValidH H (k + 3) (fun p => (f p : ℕ)) := (Finset.mem_filter.mp h2.1).2
            simp only [WeakMap, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, h1.2⟩
            intro i i' j j'
            have hv := hval i i' ⟨j.1, by omega⟩ ⟨j'.1, by omega⟩
            exact ⟨hv.1, fun ⟨hi, hj⟩ => hv.2.1 ⟨hi, by subst hj; rfl⟩, hv.2.2.1, hv.2.2.2⟩
          · intro f₁ hf₁ f₂ hf₂ heq
            have hd₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
            have hd₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
            funext ⟨i, j⟩
            by_cases hj : j.1 < k + 2
            · exact congrFun heq (i, ⟨j.1, hj⟩)
            · have hj2 : j = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hj2]; exact (congrFun hd₁ i).trans (congrFun hd₂ i).symm
          · intro g hg
            have hgm := Finset.mem_filter.mp hg
            have hgval : WeakValidH H (k + 2) (fun p => (g p : ℕ)) := (Finset.mem_filter.mp hgm.1).2
            have hgz : (fun i => g (i, ⟨k + 1, by omega⟩)) = z := hgm.2
            refine ⟨fun p => if hj : p.2.1 < k + 2 then g (p.1, ⟨p.2.1, hj⟩) else d p.1, ?_, ?_⟩
            · simp only [WeakMap, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨?_, by funext i; simp⟩, by funext i; simp; exact congrFun hgz i⟩
              intro i i' j j'
              refine ⟨?_, ?_, ?_, ?_⟩
              · rintro ⟨rfl, hj⟩
                by_cases h1 : j'.1 < k + 2
                · have h0 : j.1 < k + 2 := by omega
                  simp only [dif_pos h0, dif_pos h1]
                  exact (hgval i i ⟨j.1, h0⟩ ⟨j'.1, h1⟩).1 ⟨rfl, hj⟩
                · have hj1 : j.1 = k + 1 := by omega
                  have h0 : j.1 < k + 2 := by omega
                  simp only [dif_pos h0, dif_neg h1]
                  have hg1 : g (i, ⟨j.1, h0⟩) = z i := by
                    rw [← congrFun hgz i]; congr 1; exact Prod.ext rfl (Fin.ext hj1)
                  rw [hg1]; exact hzd.1 i
              · rintro ⟨hi, rfl⟩
                by_cases h0 : j.1 < k + 2
                · simp only [dif_pos h0]
                  exact (hgval i i' ⟨j.1, h0⟩ ⟨j.1, h0⟩).2.1 ⟨hi, rfl⟩
                · simp only [dif_neg h0]
                  exact Fin.lt_def.mp (hd_mono (Fin.lt_def.mpr (by omega)))
              · rintro ⟨hi, hj⟩
                by_cases h1 : j'.1 < k + 2
                · have h0 : j.1 < k + 2 := by omega
                  simp only [dif_pos h0, dif_pos h1]
                  exact (hgval i i' ⟨j.1, h0⟩ ⟨j'.1, h1⟩).2.2.1 ⟨hi, hj⟩
                · have hj1 : j.1 = k + 1 := by omega
                  have h0 : j.1 < k + 2 := by omega
                  simp only [dif_pos h0, dif_neg h1]
                  have hg1 : g (i, ⟨j.1, h0⟩) = z i := by
                    rw [← congrFun hgz i]; congr 1; exact Prod.ext rfl (Fin.ext hj1)
                  rw [hg1]
                  exact lt_trans (hzd.1 i) (Fin.lt_def.mp (hd_mono (Fin.lt_def.mpr (by omega))))
              · rintro ⟨hi, hj⟩
                by_cases h1 : j'.1 < k + 2
                · have h0 : j.1 < k + 2 := by omega
                  simp only [dif_pos h0, dif_pos h1]
                  exact (hgval i i' ⟨j.1, h0⟩ ⟨j'.1, h1⟩).2.2.2 ⟨hi, hj⟩
                · have hj1 : j.1 = k + 1 := by omega
                  have h0 : j.1 < k + 2 := by omega
                  simp only [dif_pos h0, dif_neg h1]
                  have hg1 : g (i', ⟨j.1, h0⟩) = z i' := by
                    rw [← congrFun hgz i']; congr 1; exact Prod.ext rfl (Fin.ext hj1)
                  rw [hg1]
                  have hi1 : i.1 + 1 < H := by omega
                  have hstep := hzd.2 i.1 hi1
                  have heq' : i' = ⟨i.1 + 1, hi1⟩ := Fin.ext hi
                  rw [heq']; exact hstep
            · funext ⟨i, j⟩; simp
        rw [hpart, Nat.cast_sum]
        have h1 : ∀ z ∈ StrictCol H M,
            ((if Interlace H M z d then
                ((WeakMap H (k + 2) M).filter (fun g => (fun i => g (i, ⟨k + 1, by omega⟩)) = z)).card
              else 0 : ℕ) : ℚ) =
            (∑ c ∈ StrictCol H M, W_chain H M k c z) * (if Interlace H M z d then 1 else 0) := by
          intro z hz
          split_ifs with hzd
          · rw [mul_one]; exact ih z hz
          · simp
        rw [Finset.sum_congr rfl h1]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [W_chain]
    -- Sum hcol over all d ∈ StrictCol H M!
    have hall : (WeakMap H (k + 2) M).card =
        ∑ d ∈ StrictCol H M, ((WeakMap H (k + 2) M).filter (fun f => (fun i => f (i, ⟨k + 1, by omega⟩)) = d)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, WeakMap, StrictCol]
        constructor
        · intro hval
          refine ⟨fun i => f (i, ⟨k + 1, by omega⟩), ?_, hval, rfl⟩
          intro i₁ i₂ h12
          have hlt : ∀ a b : ℕ, a < b → ∀ ha : a < H, ∀ hb : b < H,
              (f (⟨a, ha⟩, ⟨k + 1, by omega⟩) : ℕ) < (f (⟨b, hb⟩, ⟨k + 1, by omega⟩) : ℕ) := by
            intro a b hab
            induction b with
            | zero => omega
            | succ b ihb =>
              intro ha hb
              by_cases h : a = b
              · subst h; exact (hval ⟨a, ha⟩ ⟨a + 1, hb⟩ ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩).2.1 ⟨rfl, rfl⟩
              · exact lt_trans (ihb (by omega) ha (by omega))
                  ((hval ⟨b, by omega⟩ ⟨b + 1, hb⟩ ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩).2.1 ⟨rfl, rfl⟩)
          exact Fin.lt_def.mpr (hlt i₁.1 i₂.1 h12 i₁.2 i₂.2)
        · rintro ⟨_, _, hval, _⟩; exact hval
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro f hf₁ hf₂
        exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
    rw [hall, Nat.cast_sum, Finset.sum_congr rfl (hcol k), Finset.sum_comm]
  rw [hW_card m]
  apply Finset.sum_congr rfl; intro c hc
  apply Finset.sum_congr rfl; intro d hd
  exact hW_det m c hc d hd

/-! ### Alternating sign function sgnH and WeakMap -> sgnH formula -/

def sgnH (H : ℕ) (x : Fin H → ℕ) : ℚ :=
  ∏ p ∈ (Finset.univ : Finset (Fin H × Fin H)).filter (fun p => p.1 < p.2), sgnQ (x p.1) (x p.2)

lemma sgnH_of_not_injective (H : ℕ) (x : Fin H → ℕ) (h : ¬ Function.Injective x) :
    sgnH H x = 0 := by
  unfold Function.Injective at h; push_neg at h
  rcases h with ⟨i, j, hij_eq, hij_ne⟩
  unfold sgnH
  rcases lt_or_gt_of_ne hij_ne with hlt | hlt
  · apply Finset.prod_eq_zero (show (i, j) ∈ _ by simp [hlt])
    rw [hij_eq, sgnQ_self]
  · apply Finset.prod_eq_zero (show (j, i) ∈ _ by simp [hlt])
    rw [hij_eq, sgnQ_self]

lemma sgnH_of_strictMono (H : ℕ) (x : Fin H → ℕ) (h : StrictMono x) : sgnH H x = 1 := by
  unfold sgnH
  apply Finset.prod_eq_one; intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  unfold sgnQ; rw [if_pos (h hlt)]

lemma sgnH_comp_swap (H : ℕ) (x : Fin H → ℕ) (a b : Fin H) (hab : a ≠ b) :
    sgnH H (x ∘ Equiv.swap a b) = -sgnH H x := by
  suffices hlt : ∀ a b : Fin H, a < b → sgnH H (x ∘ Equiv.swap a b) = -sgnH H x by
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt a b h
    · rw [Equiv.swap_comm]; exact hlt b a h
  intro a b hab
  set s := Equiv.swap a b
  set P : Finset (Fin H × Fin H) := Finset.univ.filter (fun p => p.1 < p.2)
  let φ : Fin H × Fin H → Fin H × Fin H := fun p =>
    if s p.1 < s p.2 then (s p.1, s p.2) else (s p.2, s p.1)
  have hφ_mem : ∀ p ∈ P, φ p ∈ P := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have hs_ne : s p.1 ≠ s p.2 := s.injective.ne hp_ne
    dsimp only [φ, P]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hs_ne.symm
  have hφ_inv : ∀ p ∈ P, φ (φ p) = p := by
    intro p hp
    have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    dsimp only [φ]
    split_ifs with h1 h2 h3
    · simp [s]
    · simp only [s, Equiv.swap_apply_self] at h2; exact absurd hltp h2
    · simp only [s, Equiv.swap_apply_self] at h3; exact absurd (lt_trans hltp h3) (lt_irrefl _)
    · simp [s]
  -- Sign factor at each p ∈ P: (-1) if s p.2 < s p.1 else 1
  have hterm : ∀ p ∈ P,
      sgnQ (x (s p.1)) (x (s p.2)) =
        (if s p.2 < s p.1 then (-1 : ℚ) else 1) * sgnQ (x (φ p).1) (x (φ p).2) := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have hs_ne : s p.1 ≠ s p.2 := s.injective.ne hp_ne
    dsimp only [φ]
    rcases lt_or_gt_of_ne hs_ne with h | h
    · rw [if_pos h, if_neg (not_lt_of_gt h), one_mul]
    · rw [if_neg (not_lt_of_gt h), if_pos h, sgnQ_antisymm]; ring
  unfold sgnH
  change ∏ p ∈ P, sgnQ (x (s p.1)) (x (s p.2)) = -(∏ p ∈ P, sgnQ (x p.1) (x p.2))
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have hprod_φ : ∏ p ∈ P, sgnQ (x (φ p).1) (x (φ p).2) = ∏ p ∈ P, sgnQ (x p.1) (x p.2) :=
    Finset.prod_bij (fun p _ => φ p) hφ_mem
      (fun p₁ hp₁ p₂ hp₂ h => by rw [← hφ_inv p₁ hp₁, ← hφ_inv p₂ hp₂, h])
      (fun q hq => ⟨φ q, hφ_mem q hq, hφ_inv q hq⟩)
      (fun _ _ => rfl)
  rw [hprod_φ]
  -- Count flipped pairs F = {p ∈ P | s p.2 < s p.1} = {(a,b)} ∪ {(a,k) | a<k<b} ∪ {(k,b) | a<k<b}
  let F : Finset (Fin H × Fin H) := P.filter (fun p => s p.2 < s p.1)
  have hprod_neg : ∏ p ∈ P, (if s p.2 < s p.1 then (-1 : ℚ) else 1) = (-1 : ℚ) ^ F.card := by
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [hprod_neg]
  have hF_eq : F = insert (a, b)
      (((Finset.univ.filter (fun k : Fin H => a < k ∧ k < b)).image (fun k => (a, k))) ∪
       ((Finset.univ.filter (fun k : Fin H => a < k ∧ k < b)).image (fun k => (k, b)))) := by
    ext ⟨i, j⟩
    simp only [F, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hsji⟩
      by_cases hi1 : i = a
      · by_cases hj1 : j = b
        · left; exact ⟨hi1, hj1⟩
        · right; left; refine ⟨j, ⟨hi1 ▸ hij, ?_⟩, hi1.symm, rfl⟩
          have hsj : s j = j := Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hi1 ▸ hij)) hj1
          have hsi : s i = b := by rw [hi1]; exact Equiv.swap_apply_left a b
          rw [hsi, hsj] at hsji; exact hsji
      · by_cases hi2 : i = b
        · have hj_ne_a : j ≠ a := ne_of_gt (lt_trans hab (hi2 ▸ hij))
          have hj_ne_b : j ≠ b := ne_of_gt (hi2 ▸ hij)
          have hsj : s j = j := Equiv.swap_apply_of_ne_of_ne hj_ne_a hj_ne_b
          have hsi : s i = a := by rw [hi2]; exact Equiv.swap_apply_right a b
          rw [hsi, hsj] at hsji; exact absurd (lt_trans (lt_trans hab (hi2 ▸ hij)) hsji) (lt_irrefl _)
        · have hsi : s i = i := Equiv.swap_apply_of_ne_of_ne hi1 hi2
          by_cases hj1 : j = a
          · have hsj : s j = b := by rw [hj1]; exact Equiv.swap_apply_left a b
            rw [hsj, hsi] at hsji; exact absurd (lt_trans (lt_trans (hj1 ▸ hij) hab) hsji) (lt_irrefl _)
          · by_cases hj2 : j = b
            · have hsj : s j = a := by rw [hj2]; exact Equiv.swap_apply_right a b
              rw [hsj, hsi] at hsji
              right; right; exact ⟨i, ⟨hsji, hj2 ▸ hij⟩, rfl, hj2.symm⟩
            · have hsj : s j = j := Equiv.swap_apply_of_ne_of_ne hj1 hj2
              rw [hsi, hsj] at hsji; exact absurd (lt_trans hij hsji) (lt_irrefl _)
    · rintro (⟨rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩ | ⟨k, ⟨hak, hkb⟩, rfl, rfl⟩)
      · exact ⟨hab, by simp [s, hab]⟩
      · have hsk : s k = k := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb)
        exact ⟨hak, by simp [s, hsk, hkb]⟩
      · have hsk : s k = k := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hak) (ne_of_lt hkb)
        exact ⟨hkb, by simp [s, hsk, hak]⟩
  set M_mid : Finset (Fin H) := Finset.univ.filter (fun k : Fin H => a < k ∧ k < b)
  have hnotmem : (a, b) ∉ M_mid.image (fun k => (a, k)) ∪ M_mid.image (fun k => (k, b)) := by
    simp only [M_mid, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq, not_or, not_exists, not_and]
    exact ⟨fun k ⟨_, hkb⟩ h => absurd h (ne_of_lt hkb), fun k ⟨hak, _⟩ h => absurd h.symm (ne_of_lt hak)⟩
  have hdisj : Disjoint (M_mid.image (fun k => (a, k))) (M_mid.image (fun k => (k, b))) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [M_mid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨k1, ⟨_, _⟩, rfl, rfl⟩
    rcases h2 with ⟨k2, ⟨hak2, _⟩, hk2, _⟩
    exact absurd hk2.symm (ne_of_lt hak2)
  have hcardF : F.card = 2 * M_mid.card + 1 := by
    rw [hF_eq, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    omega
  rw [hcardF, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; ring

lemma sgnH_comp_perm (H : ℕ) (x : Fin H → ℕ) (σ : Equiv.Perm (Fin H)) :
    sgnH H (x ∘ σ) = (Equiv.Perm.sign σ : ℚ) * sgnH H x := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => simp
  | swap_mul f a b hab ih =>
    have hcomp : x ∘ ⇑(Equiv.swap a b * f) = (x ∘ Equiv.swap a b) ∘ f := rfl
    rw [hcomp, ih (x ∘ Equiv.swap a b), sgnH_comp_swap H x a b hab]
    rw [map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Int.cast_mul]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring

lemma WeakMap_eq_sum_sgnH (H m M : ℕ) :
    (H.factorial : ℚ) * ((WeakMap H (m + 2) M).card : ℚ) =
      ∑ x : Fin H → Fin M, ∑ y : Fin H → Fin M,
        sgnH H (fun i => (x i : ℕ)) * sgnH H (fun i => (y i : ℕ)) *
          ∏ i : Fin H, Kstep m (x i : ℕ) (y i : ℕ) := by
  rw [WeakMap_eq_sum_det]
  rw [strict_perm_sum (fun x => ∑ y : Fin H → Fin M,
        sgnH H (fun i => (x i : ℕ)) * sgnH H (fun i => (y i : ℕ)) *
          ∏ i : Fin H, Kstep m (x i : ℕ) (y i : ℕ))]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c hc
    have hsum_y : ∀ σ : Equiv.Perm (Fin H),
        (∑ y : Fin H → Fin M, sgnH H (fun i => ((c ∘ σ) i : ℕ)) * sgnH H (fun i => (y i : ℕ)) *
          ∏ i : Fin H, Kstep m ((c ∘ σ) i : ℕ) (y i : ℕ)) =
        ∑ d ∈ StrictCol H M, (Kmat H M (Kstep m) c d).det := by
      intro σ
      rw [strict_perm_sum (fun y => sgnH H (fun i => ((c ∘ σ) i : ℕ)) * sgnH H (fun i => (y i : ℕ)) *
            ∏ i : Fin H, Kstep m ((c ∘ σ) i : ℕ) (y i : ℕ))]
      · apply Finset.sum_congr rfl; intro d hd
        have hc_s : sgnH H (fun i => (c i : ℕ)) = 1 :=
          sgnH_of_strictMono H _ (fun i j hij => Fin.lt_def.mp ((Finset.mem_filter.mp hc).2 hij))
        have hd_s : sgnH H (fun i => (d i : ℕ)) = 1 :=
          sgnH_of_strictMono H _ (fun i j hij => Fin.lt_def.mp ((Finset.mem_filter.mp hd).2 hij))
        have hterm : ∀ τ : Equiv.Perm (Fin H),
            sgnH H (fun i => ((c ∘ σ) i : ℕ)) * sgnH H (fun i => ((d ∘ τ) i : ℕ)) *
              ∏ i : Fin H, Kstep m ((c ∘ σ) i : ℕ) ((d ∘ τ) i : ℕ) =
            Equiv.Perm.sign (τ * σ⁻¹) • ∏ k : Fin H, Kstep m (c k : ℕ) (d ((τ * σ⁻¹) k) : ℕ) := by
          intro τ
          have hs1 : sgnH H (fun i => ((c ∘ σ) i : ℕ)) = (Equiv.Perm.sign σ : ℚ) := by
            change sgnH H ((fun i => (c i : ℕ)) ∘ σ) = _; rw [sgnH_comp_perm, hc_s, mul_one]
          have hs2 : sgnH H (fun i => ((d ∘ τ) i : ℕ)) = (Equiv.Perm.sign τ : ℚ) := by
            change sgnH H ((fun i => (d i : ℕ)) ∘ τ) = _; rw [sgnH_comp_perm, hd_s, mul_one]
          have hprod : ∏ i : Fin H, Kstep m ((c ∘ σ) i : ℕ) ((d ∘ τ) i : ℕ) =
              ∏ k : Fin H, Kstep m (c k : ℕ) (d ((τ * σ⁻¹) k) : ℕ) :=
            Fintype.prod_equiv σ _ _ (fun i => by simp [Equiv.Perm.mul_apply])
          rw [hs1, hs2, hprod, Units.smul_def, zsmul_eq_mul, map_mul, map_inv, Units.val_mul]
          have hinv : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
          rw [hinv, Int.cast_mul]; ring
        rw [Finset.sum_congr rfl fun τ _ => hterm τ]
        rw [← Matrix.det_transpose, Matrix.det_apply]
        exact Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ (fun _ => rfl)
      · intro y hninj
        rw [sgnH_of_not_injective H (fun i => (y i : ℕ)) (fun h => hninj (fun a b hab => h (congrArg Fin.val hab)))]
        ring
    rw [Finset.sum_congr rfl fun σ _ => hsum_y σ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · intro x hninj
    apply Finset.sum_eq_zero; intro y _
    rw [sgnH_of_not_injective H (fun i => (x i : ℕ)) (fun h => hninj (fun a b hab => h (congrArg Fin.val hab)))]
    ring

/-! ### Exact Pfaffian evaluations for H = 3 and H = 5 -/

lemma sgnH_three (x : Fin 3 → ℕ) :
    sgnH 3 x = sgnQ (x 0) (x 1) - sgnQ (x 0) (x 2) + sgnQ (x 1) (x 2) := by
  have hP : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  have hlhs : sgnH 3 x = sgnQ (x 0) (x 1) * (sgnQ (x 0) (x 2) * sgnQ (x 1) (x 2)) := by
    unfold sgnH; rw [hP]; simp [Finset.prod_insert, Finset.prod_singleton]
  rw [hlhs]
  generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
  unfold sgnQ
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma sum_fin3_eq_range (M : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    (∑ x : Fin 3 → Fin M, f (x 0 : ℕ) (x 1 : ℕ) (x 2 : ℕ)) =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, f x0 x1 x2 := by
  let e : (Fin 3 → Fin M) ≃ Fin M × Fin M × Fin M :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun t i => match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  have he : (∑ x : Fin 3 → Fin M, f (x 0 : ℕ) (x 1 : ℕ) (x 2 : ℕ)) =
      ∑ t : Fin M × Fin M × Fin M, f (t.1 : ℕ) (t.2.1 : ℕ) (t.2.2 : ℕ) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he]
  simp_rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun x0 => ∑ x1 : Fin M, ∑ x2 : Fin M, f x0 (x1 : ℕ) (x2 : ℕ)) M]
  apply Finset.sum_congr rfl; intro x0 _
  rw [Fin.sum_univ_eq_sum_range (fun x1 => ∑ x2 : Fin M, f x0 x1 (x2 : ℕ)) M]
  apply Finset.sum_congr rfl; intro x1 _
  exact Fin.sum_univ_eq_sum_range (fun x2 => f x0 x1 x2) M

lemma sum_fin5_eq_range (M : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :
    (∑ x : Fin 5 → Fin M, f (x 0 : ℕ) (x 1 : ℕ) (x 2 : ℕ) (x 3 : ℕ) (x 4 : ℕ)) =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ x3 ∈ Finset.range M, ∑ x4 ∈ Finset.range M, f x0 x1 x2 x3 x4 := by
  let e : (Fin 5 → Fin M) ≃ Fin M × Fin M × Fin M × Fin M × Fin M :=
    { toFun := fun x => (x 0, x 1, x 2, x 3, x 4)
      invFun := fun t i =>
        match i with
        | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1
        | ⟨3, _⟩ => t.2.2.2.1 | ⟨4, _⟩ => t.2.2.2.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d, g⟩ => rfl }
  have he : (∑ x : Fin 5 → Fin M, f (x 0 : ℕ) (x 1 : ℕ) (x 2 : ℕ) (x 3 : ℕ) (x 4 : ℕ)) =
      ∑ t : Fin M × Fin M × Fin M × Fin M × Fin M,
        f (t.1 : ℕ) (t.2.1 : ℕ) (t.2.2.1 : ℕ) (t.2.2.2.1 : ℕ) (t.2.2.2.2 : ℕ) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he]
  simp_rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun x0 => ∑ x1 : Fin M, ∑ x2 : Fin M, ∑ x3 : Fin M, ∑ x4 : Fin M,
    f x0 (x1 : ℕ) (x2 : ℕ) (x3 : ℕ) (x4 : ℕ)) M]
  apply Finset.sum_congr rfl; intro x0 _
  rw [Fin.sum_univ_eq_sum_range (fun x1 => ∑ x2 : Fin M, ∑ x3 : Fin M, ∑ x4 : Fin M,
    f x0 x1 (x2 : ℕ) (x3 : ℕ) (x4 : ℕ)) M]
  apply Finset.sum_congr rfl; intro x1 _
  rw [Fin.sum_univ_eq_sum_range (fun x2 => ∑ x3 : Fin M, ∑ x4 : Fin M,
    f x0 x1 x2 (x3 : ℕ) (x4 : ℕ)) M]
  apply Finset.sum_congr rfl; intro x2 _
  rw [Fin.sum_univ_eq_sum_range (fun x3 => ∑ x4 : Fin M, f x0 x1 x2 x3 (x4 : ℕ)) M]
  apply Finset.sum_congr rfl; intro x3 _
  exact Fin.sum_univ_eq_sum_range (fun x4 => f x0 x1 x2 x3 x4) M

lemma V1_disc_eq (m M : ℕ) :
    V1_disc m M = ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, Kstep m x y := by
  unfold V1_disc K_vec_R; simp only [mul_one]

lemma C2_disc_eq (m M : ℕ) :
    C2_disc m M =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
        sgnQ x1 x0 * sgnQ y0 y1 * Kstep m x0 y0 * Kstep m x1 y1 := by
  unfold C2_disc
  apply Finset.sum_congr rfl; intro x0 _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _; ring

lemma P3_disc_eq (m M : ℕ) :
    P3_disc m M =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          sgnQ y0 y1 * sgnQ x1 x2 * Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 := by
  have hraw : P3_disc m M =
      ∑ y0 ∈ Finset.range M, ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
        ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          sgnQ y0 y1 * sgnQ x1 x2 * Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 := by
    unfold P3_disc
    apply Finset.sum_congr rfl; intro y0 _
    unfold K_vec_L S_vec_R K_vec_R
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x0 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y1 _
    rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x1 _
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x2 _
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y2 _
    ring
  rw [hraw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x0 _
  conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x1 _
  conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma C4_disc_eq (m M : ℕ) :
    C4_disc m M =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ x3 ∈ Finset.range M,
        ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, ∑ y3 ∈ Finset.range M,
          sgnQ y0 y1 * sgnQ x1 x2 * sgnQ y2 y3 * sgnQ x3 x0 *
            Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 := by
  unfold C4_disc M1_disc
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro x3 _
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  apply Finset.sum_congr rfl; intro y3 _; ring

lemma P5_disc_eq (m M : ℕ) :
    P5_disc m M =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ x3 ∈ Finset.range M, ∑ x4 ∈ Finset.range M,
        ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          ∑ y3 ∈ Finset.range M, ∑ y4 ∈ Finset.range M,
            sgnQ y0 y1 * sgnQ x1 x2 * sgnQ y2 y3 * sgnQ x3 x4 *
              Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4 := by
  let f : ℕ → ℚ := S_vec_R M (K_vec_L m M (S_vec_R M (K_vec_R m M (fun _ => 1))))
  have hR : ∀ y2 : ℕ, f y2 =
      ∑ x3 ∈ Finset.range M, ∑ x4 ∈ Finset.range M, ∑ y3 ∈ Finset.range M, ∑ y4 ∈ Finset.range M,
        sgnQ y2 y3 * sgnQ x3 x4 * Kstep m x3 y3 * Kstep m x4 y4 := by
    intro y2
    have hinner : f y2 =
        ∑ y3 ∈ Finset.range M, ∑ x3 ∈ Finset.range M, ∑ x4 ∈ Finset.range M, ∑ y4 ∈ Finset.range M,
          sgnQ y2 y3 * sgnQ x3 x4 * Kstep m x3 y3 * Kstep m x4 y4 := by
      dsimp only [f]
      unfold S_vec_R K_vec_L K_vec_R
      apply Finset.sum_congr rfl; intro y3 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x3 _
      rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x4 _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y4 _
      ring
    rw [hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x3 _
    rw [Finset.sum_comm]
  have houter : P5_disc m M =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          sgnQ y0 y1 * sgnQ x1 x2 * Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * f y2 := by
    have hraw : P5_disc m M =
        ∑ y0 ∈ Finset.range M, ∑ x0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
          ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
            sgnQ y0 y1 * sgnQ x1 x2 * Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * f y2 := by
      change ∑ y0 ∈ Finset.range M,
        K_vec_L m M (fun _ => 1) y0 * S_vec_R M (K_vec_L m M (S_vec_R M (K_vec_R m M f))) y0 = _
      apply Finset.sum_congr rfl; intro y0 _
      unfold K_vec_L S_vec_R K_vec_R
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x0 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x2 _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y2 _
      ring
    rw [hraw, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x0 _
    conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x1 _
    conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [houter]
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x2 _
  simp_rw [hR, Finset.mul_sum]
  conv_lhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x3 _
  conv_lhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x4 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  apply Finset.sum_congr rfl; intro y3 _
  apply Finset.sum_congr rfl; intro y4 _; ring

def F3 (m M : ℕ) (g : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℚ) : ℚ :=
  ∑ x : Fin 3 → Fin M, ∑ y : Fin 3 → Fin M,
    g (fun i => (x i : ℕ)) (fun i => (y i : ℕ)) * ∏ i : Fin 3, Kstep m (x i : ℕ) (y i : ℕ)

lemma F3_reperm (m M : ℕ) (g : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℚ) (π : Equiv.Perm (Fin 3)) :
    F3 m M (fun x y => g (x ∘ π) (y ∘ π)) = F3 m M g := by
  unfold F3
  let e : (Fin 3 → Fin M) ≃ (Fin 3 → Fin M) :=
    { toFun := fun x => x ∘ π, invFun := fun x => x ∘ π.symm
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  refine Fintype.sum_equiv e _ _ (fun y => ?_)
  congr 1
  exact (Fintype.prod_equiv π (fun i => Kstep m (x (π i) : ℕ) (y (π i) : ℕ))
    (fun i => Kstep m (x i : ℕ) (y i : ℕ)) (fun _ => rfl)).symm

lemma F3_C2_V1 (m M : ℕ) :
    F3 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (y 0) (y 1)) = -C2_disc m M * V1_disc m M := by
  unfold F3
  simp_rw [Fin.prod_univ_three]
  have houter := sum_fin3_eq_range M (fun x0 x1 x2 =>
    ∑ y : Fin 3 → Fin M,
      sgnQ x0 x1 * sgnQ (y 0 : ℕ) (y 1 : ℕ) *
        (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ)))
  have hinner : ∀ x0 x1 x2 : ℕ,
      (∑ y : Fin 3 → Fin M,
        sgnQ x0 x1 * sgnQ (y 0 : ℕ) (y 1 : ℕ) *
          (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ))) =
      ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        sgnQ x0 x1 * sgnQ y0 y1 * (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2) :=
    fun x0 x1 x2 => sum_fin3_eq_range M (fun y0 y1 y2 =>
      sgnQ x0 x1 * sgnQ y0 y1 * (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2))
  rw [houter]
  simp_rw [hinner]
  rw [C2_disc_eq, V1_disc_eq]
  have hneg : -(∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M,
      sgnQ x1 x0 * sgnQ y0 y1 * Kstep m x0 y0 * Kstep m x1 y1) *
      (∑ x2 ∈ Finset.range M, ∑ y2 ∈ Finset.range M, Kstep m x2 y2) =
      ∑ x0 ∈ Finset.range M, ∑ x1 ∈ Finset.range M, ∑ x2 ∈ Finset.range M,
        ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
          -(sgnQ x1 x0 * sgnQ y0 y1 * Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2) := by
    rw [neg_mul]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro x1 _
    conv_lhs => arg 2; ext y0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hneg]
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  rw [sgnQ_antisymm x1 x0]; ring

lemma F3_P3 (m M : ℕ) :
    F3 m M (fun x y => sgnQ (x 1) (x 2) * sgnQ (y 0) (y 1)) = P3_disc m M := by
  unfold F3
  simp_rw [Fin.prod_univ_three]
  have houter := sum_fin3_eq_range M (fun x0 x1 x2 =>
    ∑ y : Fin 3 → Fin M,
      sgnQ x1 x2 * sgnQ (y 0 : ℕ) (y 1 : ℕ) *
        (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ)))
  have hinner : ∀ x0 x1 x2 : ℕ,
      (∑ y : Fin 3 → Fin M,
        sgnQ x1 x2 * sgnQ (y 0 : ℕ) (y 1 : ℕ) *
          (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ))) =
      ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        sgnQ x1 x2 * sgnQ y0 y1 * (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2) :=
    fun x0 x1 x2 => sum_fin3_eq_range M (fun y0 y1 y2 =>
      sgnQ x1 x2 * sgnQ y0 y1 * (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2))
  rw [houter]
  simp_rw [hinner]
  rw [P3_disc_eq]
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _; ring

lemma WeakMap_three_eq (m M : ℕ) :
    ((WeakMap 3 (m + 2) M).card : ℚ) = -(1 / 2 : ℚ) * C2_disc m M * V1_disc m M + P3_disc m M := by
  have hmain := WeakMap_eq_sum_sgnH 3 m M
  have hfac : ((3 : ℕ).factorial : ℚ) = 6 := by norm_num
  rw [hfac] at hmain
  have hF3 : (∑ x : Fin 3 → Fin M, ∑ y : Fin 3 → Fin M,
      sgnH 3 (fun i => (x i : ℕ)) * sgnH 3 (fun i => (y i : ℕ)) * ∏ i : Fin 3, Kstep m (x i : ℕ) (y i : ℕ)) =
      F3 m M (fun x y => (sgnQ (x 0) (x 1) - sgnQ (x 0) (x 2) + sgnQ (x 1) (x 2)) *
        (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) := by
    unfold F3
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [sgnH_three, sgnH_three]
  have hlin : ∀ g₁ g₂, F3 m M (fun x y => g₁ x y + g₂ x y) = F3 m M g₁ + F3 m M g₂ := by
    intro g₁ g₂; unfold F3; simp_rw [add_mul, Finset.sum_add_distrib]
  have hneg : ∀ g, F3 m M (fun x y => -g x y) = -F3 m M g := by
    intro g; unfold F3; simp_rw [neg_mul, Finset.sum_neg_distrib]
  -- Expand into 3 * (sgnQ (x 0) (x 1)) * (sgnQ y0 y1 - sgnQ y0 y2 + sgnQ y1 y2) using cyclic permutations of Fin 3!
  have hcyc1 : F3 m M (fun x y => (-sgnQ (x 0) (x 2)) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) =
      F3 m M (fun x y => sgnQ (x 0) (x 1) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) := by
    have h := F3_reperm m M (fun x y => sgnQ (x 0) (x 1) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2)))
      (Equiv.swap (1 : Fin 3) (2 : Fin 3))
    rw [← h]; unfold F3
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)]
    rw [sgnQ_antisymm (y 2) (y 1)]; ring
  have hcyc2 : F3 m M (fun x y => sgnQ (x 1) (x 2) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) =
      F3 m M (fun x y => sgnQ (x 0) (x 1) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) := by
    let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
    have h := F3_reperm m M (fun x y => sgnQ (x 0) (x 1) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) π
    rw [← h]; unfold F3
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    have h0 : π 0 = 1 := by decide
    have h1 : π 1 = 2 := by decide
    have h2 : π 2 = 0 := by decide
    simp only [Function.comp_apply, h0, h1, h2]
    rw [sgnQ_antisymm (y 1) (y 0), sgnQ_antisymm (y 2) (y 0)]; ring
  -- Evaluate the 3 terms of F3 (sgnQ x0 x1 * (sgnQ y0 y1 - sgnQ y0 y2 + sgnQ y1 y2))
  have ht1 := F3_C2_V1 m M
  have ht2 : F3 m M (fun x y => sgnQ (x 0) (x 1) * (-sgnQ (y 0) (y 2))) = P3_disc m M := by
    let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2
    have h := F3_reperm m M (fun x y => sgnQ (x 1) (x 2) * sgnQ (y 0) (y 1)) π
    rw [F3_P3] at h; rw [← h]; unfold F3
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    have h0 : π 0 = 2 := by decide
    have h1 : π 1 = 0 := by decide
    have h2 : π 2 = 1 := by decide
    simp only [Function.comp_apply, h0, h1, h2]
    rw [sgnQ_antisymm (y 2) (y 0)]
  have ht3 : F3 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (y 1) (y 2)) = P3_disc m M := by
    have h := F3_reperm m M (fun x y => sgnQ (x 1) (x 2) * sgnQ (y 0) (y 1))
      (Equiv.swap (0 : Fin 3) (2 : Fin 3))
    rw [F3_P3] at h; rw [← h]; unfold F3
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    have h0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have h1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have h2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    simp only [Function.comp_apply, h0, h1, h2]
    rw [sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (y 2) (y 1)]; ring
  have h1 : F3 m M (fun x y => sgnQ (x 0) (x 1) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) =
      -(C2_disc m M * V1_disc m M) + 2 * P3_disc m M := by
    have hsplit : (fun x y : Fin 3 → ℕ => sgnQ (x 0) (x 1) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) =
        (fun x y => (sgnQ (x 0) (x 1) * sgnQ (y 0) (y 1) + sgnQ (x 0) (x 1) * (-sgnQ (y 0) (y 2))) +
          sgnQ (x 0) (x 1) * sgnQ (y 1) (y 2)) := by
      funext x y; ring
    rw [hsplit, hlin, hlin, ht1, ht2, ht3]; ring
  have htot : F3 m M (fun x y => (sgnQ (x 0) (x 1) - sgnQ (x 0) (x 2) + sgnQ (x 1) (x 2)) *
        (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) =
      3 * (-(C2_disc m M * V1_disc m M) + 2 * P3_disc m M) := by
    have hsplit : (fun x y : Fin 3 → ℕ => (sgnQ (x 0) (x 1) - sgnQ (x 0) (x 2) + sgnQ (x 1) (x 2)) *
          (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) =
        (fun x y => (sgnQ (x 0) (x 1) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2)) +
          (-sgnQ (x 0) (x 2)) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) +
          sgnQ (x 1) (x 2) * (sgnQ (y 0) (y 1) - sgnQ (y 0) (y 2) + sgnQ (y 1) (y 2))) := by
      funext x y; ring
    rw [hsplit, hlin, hlin, hcyc1, hcyc2, h1]; ring
  rw [hF3, htot] at hmain
  linarith

/-! ### Exact Pfaffian for H = 5 and 15-term collapse -/

def Pf5 (x : Fin 5 → ℕ) : ℚ :=
  sgnQ (x 1) (x 2) * sgnQ (x 3) (x 4)
  - sgnQ (x 1) (x 3) * sgnQ (x 2) (x 4)
  + sgnQ (x 1) (x 4) * sgnQ (x 2) (x 3)
  - sgnQ (x 0) (x 2) * sgnQ (x 3) (x 4)
  + sgnQ (x 0) (x 3) * sgnQ (x 2) (x 4)
  - sgnQ (x 0) (x 4) * sgnQ (x 2) (x 3)
  + sgnQ (x 0) (x 1) * sgnQ (x 3) (x 4)
  - sgnQ (x 0) (x 3) * sgnQ (x 1) (x 4)
  + sgnQ (x 0) (x 4) * sgnQ (x 1) (x 3)
  - sgnQ (x 0) (x 1) * sgnQ (x 2) (x 4)
  + sgnQ (x 0) (x 2) * sgnQ (x 1) (x 4)
  - sgnQ (x 0) (x 4) * sgnQ (x 1) (x 2)
  + sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3)
  - sgnQ (x 0) (x 2) * sgnQ (x 1) (x 3)
  + sgnQ (x 0) (x 3) * sgnQ (x 1) (x 2)

lemma Pf5_swap (x : Fin 5 → ℕ) (a b : Fin 5) (hab : a ≠ b) :
    Pf5 (x ∘ Equiv.swap a b) = -Pf5 x := by
  suffices hlt : ∀ a b : Fin 5, a < b → Pf5 (x ∘ Equiv.swap a b) = -Pf5 x by
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt a b h
    · rw [Equiv.swap_comm]; exact hlt b a h
  intro a b hab
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  all_goals
    unfold Pf5
    simp [Equiv.swap_apply_def]
    try simp only [sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (x 2) (x 0), sgnQ_antisymm (x 3) (x 0),
      sgnQ_antisymm (x 4) (x 0), sgnQ_antisymm (x 2) (x 1), sgnQ_antisymm (x 3) (x 1),
      sgnQ_antisymm (x 4) (x 1), sgnQ_antisymm (x 3) (x 2), sgnQ_antisymm (x 4) (x 2),
      sgnQ_antisymm (x 4) (x 3)]
    ring

lemma Pf5_comp_perm (x : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) :
    Pf5 (x ∘ σ) = (Equiv.Perm.sign σ : ℚ) * Pf5 x := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => simp
  | swap_mul f a b hab ih =>
    have hcomp : x ∘ ⇑(Equiv.swap a b * f) = (x ∘ Equiv.swap a b) ∘ f := rfl
    rw [hcomp, ih (x ∘ Equiv.swap a b), Pf5_swap x a b hab, map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Int.cast_mul]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring

lemma Pf5_of_strictMono (x : Fin 5 → ℕ) (hx : StrictMono x) : Pf5 x = 1 := by
  unfold Pf5
  have hs : ∀ i j : Fin 5, i < j → sgnQ (x i) (x j) = 1 := fun i j hij => by
    unfold sgnQ; rw [if_pos (hx hij)]
  rw [hs 1 2 (by decide), hs 3 4 (by decide), hs 1 3 (by decide), hs 2 4 (by decide),
      hs 1 4 (by decide), hs 2 3 (by decide), hs 0 2 (by decide), hs 0 3 (by decide),
      hs 0 4 (by decide), hs 0 1 (by decide)]
  norm_num

lemma sgnH_five (x : Fin 5 → ℕ) : sgnH 5 x = Pf5 x := by
  by_cases hinj : Function.Injective x
  · classical
    -- Sort x via Finset.univ.image x -> orderIsoOfFin
    let S : Finset ℕ := Finset.univ.image x
    have hS : S.card = 5 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let x0 : Fin 5 → ℕ := fun i => S.orderEmbOfFin hS i
    have hx0_mono : StrictMono x0 := (S.orderEmbOfFin hS).strictMono
    let eS : Fin 5 ≃o S := S.orderIsoOfFin hS
    let ex : Fin 5 ≃ S :=
      Equiv.ofBijective (fun i => (⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩ : S))
        ⟨fun i j hij => hinj (congrArg Subtype.val hij),
         fun y => by rcases Finset.mem_image.mp y.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
    let σ : Equiv.Perm (Fin 5) := ex.trans eS.symm.toEquiv
    have hx_eq : x = x0 ∘ σ := by
      funext i
      change x i = (eS (eS.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)).1
      simp
    rw [hx_eq, sgnH_comp_perm, Pf5_comp_perm, sgnH_of_strictMono 5 x0 hx0_mono, Pf5_of_strictMono x0 hx0_mono]
  · rw [sgnH_of_not_injective 5 x hinj]
    unfold Function.Injective at hinj; push Not at hinj
    rcases hinj with ⟨a, b, hab_eq, hab_ne⟩
    have hfix : x ∘ Equiv.swap a b = x := by
      funext i; dsimp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hab_eq]
      · rw [h2, hab_eq]
      · rfl
    have h := Pf5_swap x a b hab_ne
    rw [hfix] at h; linarith


/-! ### F5 helper, 15-term Pfaffian collapse for H = 5, and final glue -/

def F5 (m M : ℕ) (g : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℚ) : ℚ :=
  ∑ x : Fin 5 → Fin M, ∑ y : Fin 5 → Fin M,
    g (fun i => (x i : ℕ)) (fun i => (y i : ℕ)) * ∏ i : Fin 5, Kstep m (x i : ℕ) (y i : ℕ)

lemma F5_reperm (m M : ℕ) (g : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℚ) (π : Equiv.Perm (Fin 5)) :
    F5 m M (fun x y => g (x ∘ π) (y ∘ π)) = F5 m M g := by
  unfold F5
  let e : (Fin 5 → Fin M) ≃ (Fin 5 → Fin M) :=
    { toFun := fun x => x ∘ π, invFun := fun x => x ∘ π.symm
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  refine Fintype.sum_equiv e _ _ (fun y => ?_)
  congr 1
  exact (Fintype.prod_equiv π (fun i => Kstep m (x (π i) : ℕ) (y (π i) : ℕ))
    (fun i => Kstep m (x i : ℕ) (y i : ℕ)) (fun _ => rfl)).symm

lemma F5_add (m M : ℕ) (g₁ g₂ : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℚ) :
    F5 m M (fun x y => g₁ x y + g₂ x y) = F5 m M g₁ + F5 m M g₂ := by
  unfold F5; simp_rw [add_mul, Finset.sum_add_distrib]

lemma F5_C2_C2_V1 (m M : ℕ) :
    F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 3))) =
      (C2_disc m M) ^ 2 * V1_disc m M := by
  unfold F5
  simp_rw [Fin.prod_univ_five]
  have houter := sum_fin5_eq_range M (fun x0 x1 x2 x3 x4 =>
    ∑ y : Fin 5 → Fin M,
      sgnQ x0 x1 * sgnQ x2 x3 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
        (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
          Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ)))
  have hinner : ∀ x0 x1 x2 x3 x4 : ℕ,
      (∑ y : Fin 5 → Fin M,
        sgnQ x0 x1 * sgnQ x2 x3 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
          (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
            Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ))) =
      ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        ∑ y3 ∈ Finset.range M, ∑ y4 ∈ Finset.range M,
          sgnQ x0 x1 * sgnQ x2 x3 * (sgnQ y0 y1 * sgnQ y2 y3) *
            (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4) :=
    fun x0 x1 x2 x3 x4 => sum_fin5_eq_range M (fun y0 y1 y2 y3 y4 =>
      sgnQ x0 x1 * sgnQ x2 x3 * (sgnQ y0 y1 * sgnQ y2 y3) *
        (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4))
  rw [houter]
  simp_rw [hinner]
  rw [sq, mul_assoc, C2_disc_eq, V1_disc_eq]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  conv_rhs => arg 2; ext y0; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x2 _
  conv_rhs => arg 2; ext y0; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x3 _
  conv_rhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext y0; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x4 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  apply Finset.sum_congr rfl; intro y3 _
  apply Finset.sum_congr rfl; intro y4 _
  rw [sgnQ_antisymm x1 x0, sgnQ_antisymm x3 x2]; ring

lemma F5_C2_P3 (m M : ℕ) :
    F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 3) (x 4) * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 3))) =
      -(C2_disc m M * P3_disc m M) := by
  unfold F5
  simp_rw [Fin.prod_univ_five]
  have houter := sum_fin5_eq_range M (fun x0 x1 x2 x3 x4 =>
    ∑ y : Fin 5 → Fin M,
      sgnQ x0 x1 * sgnQ x3 x4 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
        (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
          Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ)))
  have hinner : ∀ x0 x1 x2 x3 x4 : ℕ,
      (∑ y : Fin 5 → Fin M,
        sgnQ x0 x1 * sgnQ x3 x4 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
          (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
            Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ))) =
      ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        ∑ y3 ∈ Finset.range M, ∑ y4 ∈ Finset.range M,
          sgnQ x0 x1 * sgnQ x3 x4 * (sgnQ y0 y1 * sgnQ y2 y3) *
            (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4) :=
    fun x0 x1 x2 x3 x4 => sum_fin5_eq_range M (fun y0 y1 y2 y3 y4 =>
      sgnQ x0 x1 * sgnQ x3 x4 * (sgnQ y0 y1 * sgnQ y2 y3) *
        (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4))
  rw [houter]
  simp_rw [hinner]
  rw [C2_disc_eq, P3_disc_eq]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  conv_rhs => arg 2; ext y0; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x2 _
  conv_rhs => arg 2; ext y0; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x3 _
  conv_rhs => arg 2; ext y0; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x4 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  apply Finset.sum_congr rfl; intro y3 _
  apply Finset.sum_congr rfl; intro y4 _
  rw [sgnQ_antisymm x1 x0]; ring

lemma F5_C4_V1 (m M : ℕ) :
    F5 m M (fun x y => sgnQ (x 1) (x 2) * sgnQ (x 3) (x 0) * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 3))) =
      C4_disc m M * V1_disc m M := by
  unfold F5
  simp_rw [Fin.prod_univ_five]
  have houter := sum_fin5_eq_range M (fun x0 x1 x2 x3 x4 =>
    ∑ y : Fin 5 → Fin M,
      sgnQ x1 x2 * sgnQ x3 x0 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
        (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
          Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ)))
  have hinner : ∀ x0 x1 x2 x3 x4 : ℕ,
      (∑ y : Fin 5 → Fin M,
        sgnQ x1 x2 * sgnQ x3 x0 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
          (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
            Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ))) =
      ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        ∑ y3 ∈ Finset.range M, ∑ y4 ∈ Finset.range M,
          sgnQ x1 x2 * sgnQ x3 x0 * (sgnQ y0 y1 * sgnQ y2 y3) *
            (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4) :=
    fun x0 x1 x2 x3 x4 => sum_fin5_eq_range M (fun y0 y1 y2 y3 y4 =>
      sgnQ x1 x2 * sgnQ x3 x0 * (sgnQ y0 y1 * sgnQ y2 y3) *
        (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4))
  rw [houter]
  simp_rw [hinner]
  rw [C4_disc_eq, V1_disc_eq]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro x3 _
  conv_rhs => arg 2; ext y0; arg 2; ext y1; arg 2; ext y2; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext y0; arg 2; ext y1; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext y0; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x4 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  apply Finset.sum_congr rfl; intro y3 _
  apply Finset.sum_congr rfl; intro y4 _; ring

lemma F5_P5 (m M : ℕ) :
    F5 m M (fun x y => sgnQ (x 1) (x 2) * sgnQ (x 3) (x 4) * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 3))) =
      P5_disc m M := by
  unfold F5
  simp_rw [Fin.prod_univ_five]
  have houter := sum_fin5_eq_range M (fun x0 x1 x2 x3 x4 =>
    ∑ y : Fin 5 → Fin M,
      sgnQ x1 x2 * sgnQ x3 x4 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
        (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
          Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ)))
  have hinner : ∀ x0 x1 x2 x3 x4 : ℕ,
      (∑ y : Fin 5 → Fin M,
        sgnQ x1 x2 * sgnQ x3 x4 * (sgnQ (y 0 : ℕ) (y 1 : ℕ) * sgnQ (y 2 : ℕ) (y 3 : ℕ)) *
          (Kstep m x0 (y 0 : ℕ) * Kstep m x1 (y 1 : ℕ) * Kstep m x2 (y 2 : ℕ) *
            Kstep m x3 (y 3 : ℕ) * Kstep m x4 (y 4 : ℕ))) =
      ∑ y0 ∈ Finset.range M, ∑ y1 ∈ Finset.range M, ∑ y2 ∈ Finset.range M,
        ∑ y3 ∈ Finset.range M, ∑ y4 ∈ Finset.range M,
          sgnQ x1 x2 * sgnQ x3 x4 * (sgnQ y0 y1 * sgnQ y2 y3) *
            (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4) :=
    fun x0 x1 x2 x3 x4 => sum_fin5_eq_range M (fun y0 y1 y2 y3 y4 =>
      sgnQ x1 x2 * sgnQ x3 x4 * (sgnQ y0 y1 * sgnQ y2 y3) *
        (Kstep m x0 y0 * Kstep m x1 y1 * Kstep m x2 y2 * Kstep m x3 y3 * Kstep m x4 y4))
  rw [houter]
  simp_rw [hinner]
  rw [P5_disc_eq]
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro x3 _
  apply Finset.sum_congr rfl; intro x4 _
  apply Finset.sum_congr rfl; intro y0 _
  apply Finset.sum_congr rfl; intro y1 _
  apply Finset.sum_congr rfl; intro y2 _
  apply Finset.sum_congr rfl; intro y3 _
  apply Finset.sum_congr rfl; intro y4 _; ring

noncomputable def perm5 (a b c d e : Fin 5) (h : Function.Bijective ![a, b, c, d, e]) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective ![a, b, c, d, e] h

lemma F5_Pf5_term (m M : ℕ) (π : Equiv.Perm (Fin 5)) :
    F5 m M (fun x y => (Equiv.Perm.sign π : ℚ) * (sgnQ (x (π 0)) (x (π 1)) * sgnQ (x (π 2)) (x (π 3))) * Pf5 y) =
      F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * Pf5 y) := by
  have h := F5_reperm m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * Pf5 y) π
  rw [← h]; unfold F5
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  simp only [Function.comp_apply, Pf5_comp_perm]
  ring

lemma F5_Pf5_eq (m M : ℕ) :
    F5 m M (fun x y => Pf5 x * Pf5 y) =
      15 * F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * Pf5 y) := by
  have hterm : ∀ (s : ℚ) (a b c d : Fin 5) (π : Equiv.Perm (Fin 5)),
      (∀ x : Fin 5 → ℕ, s * (sgnQ (x a) (x b) * sgnQ (x c) (x d)) =
        (Equiv.Perm.sign π : ℚ) * (sgnQ (x (π 0)) (x (π 1)) * sgnQ (x (π 2)) (x (π 3)))) →
      F5 m M (fun x y => s * (sgnQ (x a) (x b) * sgnQ (x c) (x d)) * Pf5 y) =
        F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * Pf5 y) := by
    intro s a b c d π hπ
    have hfn : (fun x y : Fin 5 → ℕ => s * (sgnQ (x a) (x b) * sgnQ (x c) (x d)) * Pf5 y) =
        (fun x y => (Equiv.Perm.sign π : ℚ) * (sgnQ (x (π 0)) (x (π 1)) * sgnQ (x (π 2)) (x (π 3))) * Pf5 y) := by
      funext x y; rw [hπ x]
    rw [hfn, F5_Pf5_term]
  have t0 := hterm 1 1 2 3 4 (perm5 1 2 3 4 0 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 1 2 3 4 0 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have t1 := hterm (-1) 1 3 2 4 (perm5 1 3 2 4 0 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 1 3 2 4 0 (by decide)) : ℚ) = -1 := by decide
    rw [hs]; simp [perm5])
  have t2 := hterm 1 1 4 2 3 (perm5 1 4 2 3 0 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 1 4 2 3 0 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have t3 := hterm (-1) 0 2 3 4 (perm5 0 2 3 4 1 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 2 3 4 1 (by decide)) : ℚ) = -1 := by decide
    rw [hs]; simp [perm5])
  have t4 := hterm 1 0 3 2 4 (perm5 0 3 2 4 1 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 3 2 4 1 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have t5 := hterm (-1) 0 4 2 3 (perm5 0 4 2 3 1 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 4 2 3 1 (by decide)) : ℚ) = -1 := by decide
    rw [hs]; simp [perm5])
  have t6 := hterm 1 0 1 3 4 (perm5 0 1 3 4 2 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 1 3 4 2 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have t7 := hterm (-1) 0 3 1 4 (perm5 0 3 1 4 2 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 3 1 4 2 (by decide)) : ℚ) = -1 := by decide
    rw [hs]; simp [perm5])
  have t8 := hterm 1 0 4 1 3 (perm5 0 4 1 3 2 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 4 1 3 2 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have t9 := hterm (-1) 0 1 2 4 (perm5 0 1 2 4 3 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 1 2 4 3 (by decide)) : ℚ) = -1 := by decide
    rw [hs]; simp [perm5])
  have t10 := hterm 1 0 2 1 4 (perm5 0 2 1 4 3 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 2 1 4 3 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have t11 := hterm (-1) 0 4 1 2 (perm5 0 4 1 2 3 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 4 1 2 3 (by decide)) : ℚ) = -1 := by decide
    rw [hs]; simp [perm5])
  have t12 := hterm 1 0 1 2 3 (perm5 0 1 2 3 4 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 1 2 3 4 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have t13 := hterm (-1) 0 2 1 3 (perm5 0 2 1 3 4 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 2 1 3 4 (by decide)) : ℚ) = -1 := by decide
    rw [hs]; simp [perm5])
  have t14 := hterm 1 0 3 1 2 (perm5 0 3 1 2 4 (by decide)) (fun x => by
    have hs : (Equiv.Perm.sign (perm5 0 3 1 2 4 (by decide)) : ℚ) = 1 := by decide
    rw [hs]; simp [perm5])
  have hsplit : (fun x y : Fin 5 → ℕ => Pf5 x * Pf5 y) =
      (fun x y =>
        ((((((((((((((1 * (sgnQ (x 1) (x 2) * sgnQ (x 3) (x 4)) * Pf5 y +
          (-1) * (sgnQ (x 1) (x 3) * sgnQ (x 2) (x 4)) * Pf5 y) +
          1 * (sgnQ (x 1) (x 4) * sgnQ (x 2) (x 3)) * Pf5 y) +
          (-1) * (sgnQ (x 0) (x 2) * sgnQ (x 3) (x 4)) * Pf5 y) +
          1 * (sgnQ (x 0) (x 3) * sgnQ (x 2) (x 4)) * Pf5 y) +
          (-1) * (sgnQ (x 0) (x 4) * sgnQ (x 2) (x 3)) * Pf5 y) +
          1 * (sgnQ (x 0) (x 1) * sgnQ (x 3) (x 4)) * Pf5 y) +
          (-1) * (sgnQ (x 0) (x 3) * sgnQ (x 1) (x 4)) * Pf5 y) +
          1 * (sgnQ (x 0) (x 4) * sgnQ (x 1) (x 3)) * Pf5 y) +
          (-1) * (sgnQ (x 0) (x 1) * sgnQ (x 2) (x 4)) * Pf5 y) +
          1 * (sgnQ (x 0) (x 2) * sgnQ (x 1) (x 4)) * Pf5 y) +
          (-1) * (sgnQ (x 0) (x 4) * sgnQ (x 1) (x 2)) * Pf5 y) +
          1 * (sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3)) * Pf5 y) +
          (-1) * (sgnQ (x 0) (x 2) * sgnQ (x 1) (x 3)) * Pf5 y) +
          1 * (sgnQ (x 0) (x 3) * sgnQ (x 1) (x 2)) * Pf5 y)) := by
    funext x y; unfold Pf5; ring
  rw [hsplit]
  repeat rw [F5_add]
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]
  ring

lemma WeakMap_five_eq (m M : ℕ) :
    ((WeakMap 5 (m + 2) M).card : ℚ) =
      (1 / 8 : ℚ) * (C2_disc m M) ^ 2 * V1_disc m M
      - (1 / 2 : ℚ) * C2_disc m M * P3_disc m M
      - (1 / 4 : ℚ) * C4_disc m M * V1_disc m M
      + P5_disc m M := by
  have hmain := WeakMap_eq_sum_sgnH 5 m M
  have hfac : ((5 : ℕ).factorial : ℚ) = 120 := by norm_num
  rw [hfac] at hmain
  have hF5 : (∑ x : Fin 5 → Fin M, ∑ y : Fin 5 → Fin M,
      sgnH 5 (fun i => (x i : ℕ)) * sgnH 5 (fun i => (y i : ℕ)) * ∏ i : Fin 5, Kstep m (x i : ℕ) (y i : ℕ)) =
      F5 m M (fun x y => Pf5 x * Pf5 y) := by
    unfold F5
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [sgnH_five, sgnH_five]
  have h_eval : ∀ (g : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℚ) (val : ℚ) (π : Equiv.Perm (Fin 5))
      (s : ℚ) (a b c d : Fin 5),
      F5 m M g = val →
      (∀ x y : Fin 5 → ℕ, sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (s * (sgnQ (y a) (y b) * sgnQ (y c) (y d))) =
        g (x ∘ π) (y ∘ π)) →
      F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (s * (sgnQ (y a) (y b) * sgnQ (y c) (y d)))) = val := by
    intro g val π s a b c d hg hpt
    rw [← hg, ← F5_reperm m M g π]
    congr 1; funext x y; exact hpt x y
  have h_eval_neg : ∀ (g : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℚ) (val : ℚ) (π : Equiv.Perm (Fin 5))
      (s : ℚ) (a b c d : Fin 5),
      F5 m M g = val →
      (∀ x y : Fin 5 → ℕ, sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (s * (sgnQ (y a) (y b) * sgnQ (y c) (y d))) =
        -(g (x ∘ π) (y ∘ π))) →
      F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (s * (sgnQ (y a) (y b) * sgnQ (y c) (y d)))) = -val := by
    intro g val π s a b c d hg hpt
    rw [← hg, ← F5_reperm m M g π]
    unfold F5; simp_rw [← Finset.sum_neg_distrib, ← neg_mul]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [hpt (fun i => (x i : ℕ)) (fun i => (y i : ℕ))]
  have u0 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 1) (y 2) * sgnQ (y 3) (y 4)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 3 2 1 0 (by decide)) 1 1 2 3 4 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 3) (x 2), sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (y 4) (y 3), sgnQ_antisymm (y 2) (y 1)]; ring)
  have u1 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 1) (y 3) * sgnQ (y 2) (y 4)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 2 3 1 0 (by decide)) (-1) 1 3 2 4 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (y 4) (y 2), sgnQ_antisymm (y 3) (y 1)]; ring)
  have u2 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 1) (y 4) * sgnQ (y 2) (y 3)))) = -(C2_disc m M * P3_disc m M) :=
    h_eval _ _ (perm5 2 3 4 1 0 (by decide)) 1 1 4 2 3 (F5_C2_P3 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (y 4) (y 1)]; ring)
  have u3 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 2) * sgnQ (y 3) (y 4)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 3 2 0 1 (by decide)) (-1) 0 2 3 4 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 3) (x 2), sgnQ_antisymm (y 4) (y 3), sgnQ_antisymm (y 2) (y 0)]; ring)
  have u4 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 3) * sgnQ (y 2) (y 4)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 2 3 0 1 (by decide)) 1 0 3 2 4 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (y 4) (y 2), sgnQ_antisymm (y 3) (y 0)]; ring)
  have u5 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 4) * sgnQ (y 2) (y 3)))) = -(C2_disc m M * P3_disc m M) :=
    h_eval _ _ (perm5 2 3 4 0 1 (by decide)) (-1) 0 4 2 3 (F5_C2_P3 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (y 4) (y 0)]; ring)
  have u6 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 1) * sgnQ (y 3) (y 4)))) = -(C2_disc m M * P3_disc m M) :=
    h_eval _ _ (perm5 0 1 4 3 2 (by decide)) 1 0 1 3 4 (F5_C2_P3 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 3) (x 2), sgnQ_antisymm (y 4) (y 3)]; ring)
  have u7 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 3) * sgnQ (y 1) (y 4)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 1 0 3 2 (by decide)) (-1) 0 3 1 4 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (x 3) (x 2), sgnQ_antisymm (y 4) (y 1)]; ring)
  have u8 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 4) * sgnQ (y 1) (y 3)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 0 1 3 2 (by decide)) 1 0 4 1 3 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 3) (x 2), sgnQ_antisymm (y 4) (y 0)]; ring)
  have u9 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 4)))) = -(C2_disc m M * P3_disc m M) :=
    h_eval _ _ (perm5 0 1 4 2 3 (by decide)) (-1) 0 1 2 4 (F5_C2_P3 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (y 4) (y 2)]; ring)
  have u10 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 2) * sgnQ (y 1) (y 4)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 1 0 2 3 (by decide)) 1 0 2 1 4 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (y 4) (y 1)]; ring)
  have u11 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 4) * sgnQ (y 1) (y 2)))) = P5_disc m M :=
    h_eval _ _ (perm5 4 0 1 2 3 (by decide)) (-1) 0 4 1 2 (F5_P5 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (y 4) (y 0)]; ring)
  have u12 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 3)))) = (C2_disc m M) ^ 2 * V1_disc m M :=
    h_eval _ _ (perm5 0 1 2 3 4 (by decide)) 1 0 1 2 3 (F5_C2_C2_V1 m M) (fun x y => by
      simp [perm5])
  have u13 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 2) * sgnQ (y 1) (y 3)))) = -(C4_disc m M * V1_disc m M) :=
    h_eval_neg _ _ (perm5 0 2 3 1 4 (by decide)) (-1) 0 2 1 3 (F5_C4_V1 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (y 3) (y 1)]; ring)
  have u14 : F5 m M (fun x y => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 3) * sgnQ (y 1) (y 2)))) = -(C4_disc m M * V1_disc m M) :=
    h_eval_neg _ _ (perm5 0 3 2 1 4 (by decide)) 1 0 3 1 2 (F5_C4_V1 m M) (fun x y => by
      simp [perm5]
      rw [sgnQ_antisymm (x 3) (x 2), sgnQ_antisymm (x 1) (x 0), sgnQ_antisymm (y 2) (y 1)]; ring)
  have hsplit : (fun x y : Fin 5 → ℕ => sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * Pf5 y) =
      (fun x y =>
        ((((((((((((((sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 1) (y 2) * sgnQ (y 3) (y 4))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 1) (y 3) * sgnQ (y 2) (y 4)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 1) (y 4) * sgnQ (y 2) (y 3)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 2) * sgnQ (y 3) (y 4)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 3) * sgnQ (y 2) (y 4)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 4) * sgnQ (y 2) (y 3)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 1) * sgnQ (y 3) (y 4)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 3) * sgnQ (y 1) (y 4)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 4) * sgnQ (y 1) (y 3)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 4)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 2) * sgnQ (y 1) (y 4)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 4) * sgnQ (y 1) (y 2)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 1) * sgnQ (y 2) (y 3)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * ((-1) * (sgnQ (y 0) (y 2) * sgnQ (y 1) (y 3)))) +
          sgnQ (x 0) (x 1) * sgnQ (x 2) (x 3) * (1 * (sgnQ (y 0) (y 3) * sgnQ (y 1) (y 2))))) := by
    funext x y; unfold Pf5; ring
  rw [hF5, F5_Pf5_eq, hsplit] at hmain
  repeat rw [F5_add] at hmain
  rw [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14] at hmain
  linarith

/-! ### Leading-coefficient extraction for aH 3 (m + 2) and aH 5 (m + 2) -/

lemma aH_three_formula (m : ℕ) :
    ((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 2) : ℚ) / ((3 * (m + 2)).factorial : ℚ)) =
      (1 / (2 * (2 * (m : ℚ) + 3)) - 1) + 4 * U3 m 2 0 2 := by
  have h1 := HasLead_WeakMap 3 (m + 2) (by omega)
  have hC2 := HasLead_C2_disc m
  have hV1 := HasLead_V1_disc m
  have hP3 := HasLead_P3_disc m
  have hC2V1 := HasLead_const_mul (3 * m + 6) (-(1 / 2 : ℚ)) _ _
    (by
      have hm := HasLead_mul (2 * m + 4) (m + 2) _ _ _ _ hC2 hV1
      have hd : 2 * m + 4 + (m + 2) = 3 * m + 6 := by omega
      rwa [hd] at hm)
  have h2 := HasLead_add (3 * m + 6) _ _ _ _ hC2V1 hP3
  have hd3 : 3 * (m + 2) = 3 * m + 6 := by omega
  rw [hd3] at h1
  have h2' := HasLead_congr (3 * m + 6) _ (fun M => ((WeakMap 3 (m + 2) M).card : ℚ)) _
    (fun M _ => by rw [WeakMap_three_eq m M]; ring) h2
  have heq := HasLead_unique (3 * m + 6) _ _ _ h1 h2'
  rw [← hd3] at heq
  rw [heq]
  unfold U3 J1
  have hf : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h23 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  have hm0 : m + 0 = m := Nat.add_zero m
  rw [hm0]
  field_simp [hf, h23]; all_goals ring

lemma aH_three_formula_succ (m : ℕ) :
    ((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 3) : ℚ) / ((3 * (m + 3)).factorial : ℚ)) =
      (1 / (2 * (2 * (m : ℚ) + 5)) - 1) / ((m : ℚ) + 3) ^ 3 + 4 * U3 m 3 1 3 := by
  have h := aH_three_formula (m + 1)
  have hfac : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m + 2).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : ((m : ℚ) + 3) ≠ 0 := by positivity
  have h25 : (2 * (m : ℚ) + 5) ≠ 0 := by positivity
  have hU : U3 (m + 1) 2 0 2 = ((m : ℚ) + 3) ^ 3 * U3 m 3 1 3 := by
    unfold U3
    have ha : m + 1 + 2 = m + 3 := by omega
    have hb : m + 1 + 0 = m + 1 := by omega
    rw [ha, hb, hfac]; ring
  rw [show m + 1 + 2 = m + 3 by omega] at h
  rw [hfac, hU] at h
  push_cast at h
  have h' : ((m : ℚ) + 3) ^ 3 * (((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 3) : ℚ) / ((3 * (m + 3)).factorial : ℚ))) =
      ((m : ℚ) + 3) ^ 3 * ((1 / (2 * (2 * (m : ℚ) + 5)) - 1) / ((m : ℚ) + 3) ^ 3 + 4 * U3 m 3 1 3) := by
    calc ((m : ℚ) + 3) ^ 3 * (((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 3) : ℚ) / ((3 * (m + 3)).factorial : ℚ)))
        = (((m : ℚ) + 3) * ((m + 2).factorial : ℚ)) ^ 3 * ((aH 3 (m + 3) : ℚ) / ((3 * (m + 3)).factorial : ℚ)) := by ring
      _ = (1 / (2 * (2 * ((m : ℚ) + 1) + 3)) - 1) + 4 * (((m : ℚ) + 3) ^ 3 * U3 m 3 1 3) := h
      _ = ((m : ℚ) + 3) ^ 3 * ((1 / (2 * (2 * (m : ℚ) + 5)) - 1) / ((m : ℚ) + 3) ^ 3 + 4 * U3 m 3 1 3) := by
          field_simp [hne, h25]; all_goals ring
  exact mul_left_cancel₀ (pow_ne_zero 3 hne) h'

lemma aH_five_formula (m : ℕ) :
    ((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 2) : ℚ) / ((5 * (m + 2)).factorial : ℚ)) =
      (1 / 8 : ℚ) * (-1 / (2 * (m : ℚ) + 3)) ^ 2
      - (1 / 2 : ℚ) * (-1 / (2 * (m : ℚ) + 3)) * (-1 + 4 * U3 m 2 0 2)
      - (1 / 4 : ℚ) * (-2 * (2 * U3 m 2 0 2 - (1 / 2 : ℚ))
          - 4 * (U3 m 1 2 1 - 2 * U4 m 1 2 0 2)
          - 8 * U4 m 1 2 1 1
          + (4 / ((m : ℚ) + 2)) * (U4 m 2 1 0 1 + U4 m 1 2 1 0))
      + (4 * U3 m 2 0 2 - 16 * U4 m 2 0 1 2 + 16 * U5 m 2 1 0 1 2) := by
  have h1 := HasLead_WeakMap 5 (m + 2) (by omega)
  have hC2 := HasLead_C2_disc m
  have hV1 := HasLead_V1_disc m
  have hP3 := HasLead_P3_disc m
  have hC4 := HasLead_C4_disc m
  have hP5 := HasLead_P5_disc m
  have hT1 := HasLead_const_mul (5 * m + 10) (1 / 8 : ℚ) _ _
    (by
      have hm1 := HasLead_mul (2 * m + 4) (2 * m + 4) _ _ _ _ hC2 hC2
      have hm2 := HasLead_mul (2 * m + 4 + (2 * m + 4)) (m + 2) _ _ _ _ hm1 hV1
      have hd : 2 * m + 4 + (2 * m + 4) + (m + 2) = 5 * m + 10 := by omega
      rw [hd] at hm2
      exact HasLead_congr (5 * m + 10) _ (fun M => (C2_disc m M) ^ 2 * V1_disc m M) _ (fun M _ => by ring) hm2)
  have hT2 := HasLead_const_mul (5 * m + 10) (1 / 2 : ℚ) _ _
    (by
      have hm := HasLead_mul (2 * m + 4) (3 * m + 6) _ _ _ _ hC2 hP3
      have hd : 2 * m + 4 + (3 * m + 6) = 5 * m + 10 := by omega
      rwa [hd] at hm)
  have hT3 := HasLead_const_mul (5 * m + 10) (1 / 4 : ℚ) _ _
    (by
      have hm := HasLead_mul (4 * m + 8) (m + 2) _ _ _ _ hC4 hV1
      have hd : 4 * m + 8 + (m + 2) = 5 * m + 10 := by omega
      rwa [hd] at hm)
  have h2 := HasLead_add (5 * m + 10) _ _ _ _ (HasLead_sub (5 * m + 10) _ _ _ _ (HasLead_sub (5 * m + 10) _ _ _ _ hT1 hT2) hT3) hP5
  have hd5 : 5 * (m + 2) = 5 * m + 10 := by omega
  rw [hd5] at h1
  have h2' := HasLead_congr (5 * m + 10) _ (fun M => ((WeakMap 5 (m + 2) M).card : ℚ)) _
    (fun M _ => by rw [WeakMap_five_eq m M]; ring) h2
  have heq := HasLead_unique (5 * m + 10) _ _ _ h1 h2'
  rw [← hd5] at heq
  rw [heq]
  unfold U3 U4 U5 J1
  have hf : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h23 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hm0 : m + 0 = m := Nat.add_zero m
  rw [hm0]
  field_simp [hf, h23, hm2]; all_goals ring

lemma aH_five_formula_succ (m : ℕ) :
    ((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 3) : ℚ) / ((5 * (m + 3)).factorial : ℚ)) =
      (1 / 8 : ℚ) * (-(1 / ((m : ℚ) + 3)) ^ 2 / (2 * (m : ℚ) + 5)) ^ 2 * (1 / ((m : ℚ) + 3))
      - (1 / 2 : ℚ) * (-(1 / ((m : ℚ) + 3)) ^ 2 / (2 * (m : ℚ) + 5)) * (-(1 / ((m : ℚ) + 3)) ^ 3 + 4 * U3 m 3 1 3)
      - (1 / 4 : ℚ) * (1 / ((m : ℚ) + 3)) *
          (-2 * (2 * (1 / ((m : ℚ) + 3)) * U3 m 3 1 3 - (1 / 2 : ℚ) * (1 / ((m : ℚ) + 3)) ^ 4)
            - 4 * ((1 / ((m : ℚ) + 3)) * U3 m 2 3 2 - 2 * U4 m 2 3 1 3)
            - 8 * U4 m 2 3 2 2
            + (4 / ((m : ℚ) + 3)) * (U4 m 3 2 1 2 + U4 m 2 3 2 1))
      + (4 * (1 / ((m : ℚ) + 3)) ^ 2 * U3 m 3 1 3 - 16 * (1 / ((m : ℚ) + 3)) * U4 m 3 1 2 3 + 16 * U5 m 3 2 1 2 3) := by
  have h := aH_five_formula (m + 1)
  have hfac : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m + 2).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne : ((m : ℚ) + 3) ≠ 0 := by positivity
  have h25 : (2 * (m : ℚ) + 5) ≠ 0 := by positivity
  have hU3 : ∀ a b c, U3 (m + 1) a b c = ((m : ℚ) + 3) ^ 3 * U3 m (a + 1) (b + 1) (c + 1) := by
    intro a b c; unfold U3
    rw [show m + 1 + 2 = m + 3 by omega, hfac,
      show m + 1 + a = m + (a + 1) by omega,
      show m + 1 + b = m + (b + 1) by omega,
      show m + 1 + c = m + (c + 1) by omega]; ring
  have hU4 : ∀ a b c d, U4 (m + 1) a b c d = ((m : ℚ) + 3) ^ 4 * U4 m (a + 1) (b + 1) (c + 1) (d + 1) := by
    intro a b c d; unfold U4
    rw [show m + 1 + 2 = m + 3 by omega, hfac,
      show m + 1 + a = m + (a + 1) by omega,
      show m + 1 + b = m + (b + 1) by omega,
      show m + 1 + c = m + (c + 1) by omega,
      show m + 1 + d = m + (d + 1) by omega]; ring
  have hU5 : ∀ a b c d e, U5 (m + 1) a b c d e = ((m : ℚ) + 3) ^ 5 * U5 m (a + 1) (b + 1) (c + 1) (d + 1) (e + 1) := by
    intro a b c d e; unfold U5
    rw [show m + 1 + 2 = m + 3 by omega, hfac,
      show m + 1 + a = m + (a + 1) by omega,
      show m + 1 + b = m + (b + 1) by omega,
      show m + 1 + c = m + (c + 1) by omega,
      show m + 1 + d = m + (d + 1) by omega,
      show m + 1 + e = m + (e + 1) by omega]; ring
  rw [show m + 1 + 2 = m + 3 by omega] at h
  rw [hfac] at h
  simp_rw [hU3, hU4, hU5] at h
  simp only [Nat.reduceAdd] at h
  push_cast at h
  have h' : ((m : ℚ) + 3) ^ 5 * (((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 3) : ℚ) / ((5 * (m + 3)).factorial : ℚ))) =
      ((m : ℚ) + 3) ^ 5 * (
        (1 / 8 : ℚ) * (-(1 / ((m : ℚ) + 3)) ^ 2 / (2 * (m : ℚ) + 5)) ^ 2 * (1 / ((m : ℚ) + 3))
        - (1 / 2 : ℚ) * (-(1 / ((m : ℚ) + 3)) ^ 2 / (2 * (m : ℚ) + 5)) * (-(1 / ((m : ℚ) + 3)) ^ 3 + 4 * U3 m 3 1 3)
        - (1 / 4 : ℚ) * (1 / ((m : ℚ) + 3)) *
            (-2 * (2 * (1 / ((m : ℚ) + 3)) * U3 m 3 1 3 - (1 / 2 : ℚ) * (1 / ((m : ℚ) + 3)) ^ 4)
              - 4 * ((1 / ((m : ℚ) + 3)) * U3 m 2 3 2 - 2 * U4 m 2 3 1 3)
              - 8 * U4 m 2 3 2 2
              + (4 / ((m : ℚ) + 3)) * (U4 m 3 2 1 2 + U4 m 2 3 2 1))
        + (4 * (1 / ((m : ℚ) + 3)) ^ 2 * U3 m 3 1 3 - 16 * (1 / ((m : ℚ) + 3)) * U4 m 3 1 2 3 + 16 * U5 m 3 2 1 2 3)) := by
    calc ((m : ℚ) + 3) ^ 5 * (((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 3) : ℚ) / ((5 * (m + 3)).factorial : ℚ)))
        = (((m : ℚ) + 3) * ((m + 2).factorial : ℚ)) ^ 5 * ((aH 5 (m + 3) : ℚ) / ((5 * (m + 3)).factorial : ℚ)) := by ring
      _ = _ := h
      _ = _ := by field_simp [hne, h25]; ring
  exact mul_left_cancel₀ (pow_ne_zero 5 hne) h'

/-! ### Base cases n = 1, 2 for aH H n -/

lemma aH_one_eq_one (H : ℕ) : aH H 1 = 1 := by
  classical
  unfold aH
  let e0 : Fin H × Fin 1 ≃ Fin (H * 1) :=
    { toFun := fun p => ⟨p.1.1, by omega⟩
      invFun := fun k => (⟨k.1, by omega⟩, ⟨0, by omega⟩)
      left_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => by ext <;> [rfl; omega]
      right_inv := fun ⟨k, hk⟩ => by ext; rfl }
  have hmem : e0 ∈ Finset.univ.filter (fun M : Fin H × Fin 1 ≃ Fin (H * 1) => ValidH H 1 (fun p => (M p : ℕ))) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i i' j j'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, hj⟩; omega
    · rintro ⟨hi, _⟩; simp [e0]; omega
    · rintro ⟨_, hj⟩; omega
    · rintro ⟨_, hj⟩; omega
  have huniq : ∀ M : Fin H × Fin 1 ≃ Fin (H * 1), ValidH H 1 (fun p => (M p : ℕ)) → M = e0 := by
    intro M hM
    have hmono : StrictMono (fun i : Fin H => M (i, ⟨0, by omega⟩)) := by
      intro a b hab
      have : ∀ d : ℕ, ∀ x y : Fin H, (y : ℕ) = (x : ℕ) + d + 1 → M (x, ⟨0, by omega⟩) < M (y, ⟨0, by omega⟩) := by
        intro d
        induction d with
        | zero =>
          intro x y hxy
          exact (hM x y ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 ⟨by omega, rfl⟩
        | succ d ih =>
          intro x y hxy
          let z : Fin H := ⟨x.1 + d + 1, by omega⟩
          exact lt_trans (ih x z rfl) ((hM z y ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 ⟨by omega, rfl⟩)
      exact this (b.1 - a.1 - 1) a b (by omega)
    have hval : ∀ i : Fin H, (M (i, ⟨0, by omega⟩) : ℕ) = i.1 := by
      have hge : ∀ i : Fin H, i.1 ≤ (M (i, ⟨0, by omega⟩) : ℕ) := by
        intro ⟨i, hi⟩
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have hlt := hmono (show (⟨i, by omega⟩ : Fin H) < ⟨i + 1, hi⟩ by simp)
          have h1 := ih (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)
      have hle : ∀ i : Fin H, (M (i, ⟨0, by omega⟩) : ℕ) ≤ i.1 := by
        intro ⟨i, hi⟩
        have : ∀ k : ℕ, k ≤ H - 1 - i → (M (⟨H - 1 - k, by omega⟩, ⟨0, by omega⟩) : ℕ) ≤ H - 1 - k := by
          intro k
          induction k with
          | zero => intro _; have := (M (⟨H - 1, by omega⟩, ⟨0, by omega⟩)).2; omega
          | succ k ih =>
            intro hk
            have hlt := hmono (show (⟨H - 1 - (k + 1), by omega⟩ : Fin H) < ⟨H - 1 - k, by omega⟩ by simp; omega)
            dsimp only at hlt
            have h1 := ih (by omega)
            omega
        have := this (H - 1 - i) le_rfl
        have heq : H - 1 - (H - 1 - i) = i := by omega
        simpa [heq] using this
      intro i; exact le_antisymm (hle i) (hge i)
    ext ⟨i, j⟩
    have hj : j = ⟨0, by omega⟩ := by ext; omega
    subst hj
    exact hval i
  rw [Finset.card_eq_one]
  refine ⟨e0, ?_⟩
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨huniq M, fun h => h ▸ (Finset.mem_filter.mp hmem).2⟩

lemma aH_two_eq_one (H : ℕ) : aH H 2 = 1 := by
  classical
  unfold aH
  let e0 : Fin H × Fin 2 ≃ Fin (H * 2) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
      left_inv := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => by ext <;> [dsimp; dsimp] <;> omega
      right_inv := fun ⟨k, hk⟩ => by ext; dsimp; omega }
  have hmem : e0 ∈ Finset.univ.filter (fun M : Fin H × Fin 2 ≃ Fin (H * 2) => ValidH H 2 (fun p => (M p : ℕ))) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i i' j j'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> simp [e0] <;> omega
  have huniq : ∀ M : Fin H × Fin 2 ≃ Fin (H * 2), ValidH H 2 (fun p => (M p : ℕ)) → M = e0 := by
    intro M hM
    let f : Fin (H * 2) → Fin (H * 2) := fun k => M (e0.symm k)
    have hstep : ∀ k : ℕ, (hk : k + 1 < H * 2) → f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := by
      intro k hk
      dsimp only [f, e0, Equiv.coe_fn_symm_mk]
      by_cases he : k % 2 = 0
      · have hdiv : (k + 1) / 2 = k / 2 := by omega
        have hmod : (k + 1) % 2 = k % 2 + 1 := by omega
        exact (hM ⟨k / 2, by omega⟩ ⟨(k + 1) / 2, by omega⟩ ⟨k % 2, by omega⟩ ⟨(k + 1) % 2, by omega⟩).1 ⟨by ext; dsimp; omega, by dsimp; omega⟩
      · have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hmod1 : k % 2 = 1 := by omega
        have hmod2 : (k + 1) % 2 = 0 := by omega
        exact (hM ⟨k / 2, by omega⟩ ⟨(k + 1) / 2, by omega⟩ ⟨(k + 1) % 2, by omega⟩ ⟨k % 2, by omega⟩).2.2.2 ⟨by dsimp; omega, by dsimp; omega⟩
    have hmono : StrictMono f := by
      intro a b hab
      have : ∀ d : ℕ, ∀ x y : Fin (H * 2), (y : ℕ) = (x : ℕ) + d + 1 → f x < f y := by
        intro d
        induction d with
        | zero =>
          intro x y hxy
          have hy : y = ⟨x.1 + 1, by omega⟩ := by ext; omega
          rw [hy]
          exact hstep x.1 (by omega)
        | succ d ih =>
          intro x y hxy
          let z : Fin (H * 2) := ⟨x.1 + d + 1, by omega⟩
          have hy : y = ⟨z.1 + 1, by dsimp [z]; omega⟩ := by ext; dsimp [z]; omega
          rw [hy]
          exact lt_trans (ih x z rfl) (hstep z.1 (by dsimp [z]; omega))
      exact this (b.1 - a.1 - 1) a b (by omega)
    have hval : ∀ k : Fin (H * 2), (f k : ℕ) = k.1 := by
      have hge : ∀ k : Fin (H * 2), k.1 ≤ (f k : ℕ) := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt := hmono (show (⟨k, by omega⟩ : Fin (H * 2)) < ⟨k + 1, hk⟩ by simp)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
      have hle : ∀ k : Fin (H * 2), (f k : ℕ) ≤ k.1 := by
        intro ⟨k, hk⟩
        have : ∀ t : ℕ, t ≤ H * 2 - 1 - k → (f ⟨H * 2 - 1 - t, by omega⟩ : ℕ) ≤ H * 2 - 1 - t := by
          intro t
          induction t with
          | zero => intro _; have := (f ⟨H * 2 - 1, by omega⟩).2; omega
          | succ t ih =>
            intro ht
            have hlt := hmono (show (⟨H * 2 - 1 - (t + 1), by omega⟩ : Fin (H * 2)) < ⟨H * 2 - 1 - t, by omega⟩ by simp; omega)
            have h1 := ih (by omega)
            omega
        have := this (H * 2 - 1 - k) le_rfl
        have heq : H * 2 - 1 - (H * 2 - 1 - k) = k := by omega
        simpa [heq] using this
      intro k; exact le_antisymm (hle k) (hge k)
    ext p
    have hp := hval (e0 p)
    simp only [f, Equiv.symm_apply_apply] at hp
    exact hp
  rw [Finset.card_eq_one]
  refine ⟨e0, ?_⟩
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨huniq M, fun h => h ▸ (Finset.mem_filter.mp hmem).2⟩

/-! ### Sequences X, T, a5 and verification of H1, H2 for all n ≥ 1 -/

noncomputable def Xseq (n : ℕ) : ℚ := ((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5

noncomputable def Tseq (n : ℕ) : ℚ :=
  ((5 * n).factorial : ℚ) / (((3 * n).factorial : ℚ) * (n.factorial : ℚ) ^ 2) * (aH 3 n : ℚ)

noncomputable def a5seq (n : ℕ) : ℚ := (aH 5 n : ℚ)

lemma Xseq_rec (n : ℕ) : ((n : ℚ) + 1) ^ 4 * Xseq (n + 1) - kP (n : ℚ) * Xseq n = 0 := by
  unfold Xseq kP
  have h5 : ((5 * (n + 1)).factorial : ℚ) =
      (5 * (n : ℚ) + 5) * (5 * (n : ℚ) + 4) * (5 * (n : ℚ) + 3) * (5 * (n : ℚ) + 2) * (5 * (n : ℚ) + 1) *
        ((5 * n).factorial : ℚ) := by
    rw [show 5 * (n + 1) = 5 * n + 5 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have h1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h5, h1]
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hf, hn1]; ring

lemma H1_one :
    kE (1 : ℚ) * Tseq 2 - kF (1 : ℚ) * Xseq 1 + kG (1 : ℚ) * Tseq 1 = 0 := by
  unfold kE kF kG Tseq Xseq
  rw [aH_one_eq_one 3, aH_two_eq_one 3]
  norm_num [Nat.factorial]

lemma H1_ge2 (m : ℕ) :
    kE ((m + 2 : ℕ) : ℚ) * Tseq (m + 3) - kF ((m + 2 : ℕ) : ℚ) * Xseq (m + 2) + kG ((m + 2 : ℕ) : ℚ) * Tseq (m + 2) = 0 := by
  have hU := H1_from_U m _ _ (aH_three_formula m) (aH_three_formula_succ m)
  dsimp only at hU
  have h5fac : ((5 * (m + 3)).factorial : ℚ) =
      (5 * ((m : ℚ) + 2) + 5) * (5 * ((m : ℚ) + 2) + 4) * (5 * ((m : ℚ) + 2) + 3) *
        (5 * ((m : ℚ) + 2) + 2) * (5 * ((m : ℚ) + 2) + 1) * ((5 * (m + 2)).factorial : ℚ) := by
    rw [show 5 * (m + 3) = 5 * (m + 2) + 5 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have h1fac : ((m + 3).factorial : ℚ) = ((m : ℚ) + 3) * ((m + 2).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf1 : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((3 * (m + 2)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3s : ((3 * (m + 3)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have hm3 : ((m : ℚ) + 3) ≠ 0 := by linarith
  push_cast
  have hmul :
      kE ((m : ℚ) + 2) * Tseq (m + 3) - kF ((m : ℚ) + 2) * Xseq (m + 2) + kG ((m : ℚ) + 2) * Tseq (m + 2) =
      (5 * (5 * ((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) + 2) * (5 * ((m : ℚ) + 2) + 3) *
        (5 * ((m : ℚ) + 2) + 4) * ((5 * (m + 2)).factorial : ℚ) / ((m + 2).factorial : ℚ) ^ 5) *
      (6 * (((m : ℚ) + 2) + 1) ^ 3 * (2 * ((m : ℚ) + 2) - 1) * (2 * ((m : ℚ) + 2) + 1) *
        (3 * ((m : ℚ) + 2) + 1) * (3 * ((m : ℚ) + 2) + 2) *
          (((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 3) : ℚ) / ((3 * (m + 3)).factorial : ℚ))) +
        2 * (((m : ℚ) + 2) + 1) ^ 2 * (2 * ((m : ℚ) + 2) - 1) * (2 * ((m : ℚ) + 2) + 1) *
          (((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 2) : ℚ) / ((3 * (m + 2)).factorial : ℚ))) -
        (7 * ((m : ℚ) + 2) + 1)) := by
    unfold kE kF kG Tseq Xseq
    rw [h5fac, h1fac]
    field_simp [hf1, hf3, hf3s, hm3]
    ring
  rw [hmul, hU, mul_zero]

lemma H1_all (n : ℕ) (hn : 1 ≤ n) :
    kE (n : ℚ) * Tseq (n + 1) - kF (n : ℚ) * Xseq n + kG (n : ℚ) * Tseq n = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact H1_one
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact H1_ge2 m

lemma H2_one :
    kD (1 : ℚ) * (a5seq 2 - a5seq 1) - kA (1 : ℚ) * Xseq 1 - kB (1 : ℚ) * Tseq 1 = 0 := by
  unfold kD kA kB a5seq Xseq Tseq
  rw [aH_one_eq_one 3, aH_one_eq_one 5, aH_two_eq_one 5]
  norm_num [Nat.factorial]

lemma H2_ge2 (m : ℕ) :
    kD ((m + 2 : ℕ) : ℚ) * (a5seq (m + 3) - a5seq (m + 2)) - kA ((m + 2 : ℕ) : ℚ) * Xseq (m + 2) - kB ((m + 2 : ℕ) : ℚ) * Tseq (m + 2) = 0 := by
  have hU := H2_from_U m _ _ _ (aH_three_formula m) (aH_five_formula m) (aH_five_formula_succ m)
  dsimp only at hU
  have hU' :
      kD ((m : ℚ) + 2) *
        (5 * (((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) + 2) *
          (5 * ((m : ℚ) + 2) + 3) * (5 * ((m : ℚ) + 2) + 4) *
          (((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 3) : ℚ) / ((5 * (m + 3)).factorial : ℚ))) -
          (((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 2) : ℚ) / ((5 * (m + 2)).factorial : ℚ))))
      - kA ((m : ℚ) + 2)
      - kB ((m : ℚ) + 2) *
        (((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 2) : ℚ) / ((3 * (m + 2)).factorial : ℚ))) = 0 := by
    unfold kD kA kB
    exact hU
  have h5fac : ((5 * (m + 3)).factorial : ℚ) =
      (5 * ((m : ℚ) + 2) + 5) * (5 * ((m : ℚ) + 2) + 4) * (5 * ((m : ℚ) + 2) + 3) *
        (5 * ((m : ℚ) + 2) + 2) * (5 * ((m : ℚ) + 2) + 1) * ((5 * (m + 2)).factorial : ℚ) := by
    rw [show 5 * (m + 3) = 5 * (m + 2) + 5 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hf1 : ((m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((3 * (m + 2)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : ((5 * (m + 2)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have h51 : (5 * ((m : ℚ) + 2) + 1) ≠ 0 := by linarith
  have h52 : (5 * ((m : ℚ) + 2) + 2) ≠ 0 := by linarith
  have h53 : (5 * ((m : ℚ) + 2) + 3) ≠ 0 := by linarith
  have h54 : (5 * ((m : ℚ) + 2) + 4) ≠ 0 := by linarith
  have h55 : (5 * ((m : ℚ) + 2) + 5) ≠ 0 := by linarith
  push_cast
  have hmul :
      kD ((m : ℚ) + 2) * (a5seq (m + 3) - a5seq (m + 2)) - kA ((m : ℚ) + 2) * Xseq (m + 2) - kB ((m : ℚ) + 2) * Tseq (m + 2) =
      (((5 * (m + 2)).factorial : ℚ) / ((m + 2).factorial : ℚ) ^ 5) *
      (kD ((m : ℚ) + 2) *
        (5 * (((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) + 1) * (5 * ((m : ℚ) + 2) + 2) *
          (5 * ((m : ℚ) + 2) + 3) * (5 * ((m : ℚ) + 2) + 4) *
          (((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 3) : ℚ) / ((5 * (m + 3)).factorial : ℚ))) -
          (((m + 2).factorial : ℚ) ^ 5 * ((aH 5 (m + 2) : ℚ) / ((5 * (m + 2)).factorial : ℚ))))
        - kA ((m : ℚ) + 2)
        - kB ((m : ℚ) + 2) *
          (((m + 2).factorial : ℚ) ^ 3 * ((aH 3 (m + 2) : ℚ) / ((3 * (m + 2)).factorial : ℚ)))) := by
    unfold a5seq Xseq Tseq
    rw [h5fac]
    field_simp [hf1, hf3, hf5, h51, h52, h53, h54, h55]
    all_goals ring
  rw [hmul, hU', mul_zero]

lemma H2_all (n : ℕ) (hn : 1 ≤ n) :
    kD (n : ℚ) * (a5seq (n + 1) - a5seq n) - kA (n : ℚ) * Xseq n - kB (n : ℚ) * Tseq n = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact H2_one
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact H2_ge2 m

lemma aH_five_eq_a (n : ℕ) : aH 5 n = OMA.S_oeis_a181199.a n := by
  classical
  unfold aH OMA.S_oeis_a181199.a
  congr 1

theorem main_proof : type_of% @OMA.S_oeis_a181199.main := by
  intro n hn
  have hX2 : ((n : ℚ) + 2) ^ 4 * Xseq (n + 2) - kP ((n : ℚ) + 1) * Xseq (n + 1) = 0 := by
    have h := Xseq_rec (n + 1)
    push_cast at h
    rw [show (n : ℚ) + 1 + 1 = (n : ℚ) + 2 by ring] at h
    exact h
  have hH1_1 : kE ((n : ℚ) + 1) * Tseq (n + 2) - kF ((n : ℚ) + 1) * Xseq (n + 1) + kG ((n : ℚ) + 1) * Tseq (n + 1) = 0 := by
    have h := H1_all (n + 1) (by omega)
    push_cast at h
    exact h
  have hH2_1 : kD ((n : ℚ) + 1) * (a5seq (n + 2) - a5seq (n + 1)) - kA ((n : ℚ) + 1) * Xseq (n + 1) - kB ((n : ℚ) + 1) * Tseq (n + 1) = 0 := by
    have h := H2_all (n + 1) (by omega)
    push_cast at h
    exact h
  have hH2_2 : kD ((n : ℚ) + 2) * (a5seq (n + 3) - a5seq (n + 2)) - kA ((n : ℚ) + 2) * Xseq (n + 2) - kB ((n : ℚ) + 2) * Tseq (n + 2) = 0 := by
    have h := H2_all (n + 2) (by omega)
    push_cast at h
    exact h
  have hq := Koutschan_of_H1_H2 n Xseq Tseq a5seq
    (Xseq_rec n) hX2 (H1_all n hn) hH1_1 (H2_all n hn) hH2_1 hH2_2
  unfold kc3 kc2 kc1 kc0 a5seq at hq
  simp_rw [aH_five_eq_a] at hq
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_zero]
  exact hq

theorem h2_proved : OMA.R_oeis_a181199_R1.H2 := by
  classical
  intro n hn
  have h := H2_all n hn
  unfold kD kA kB a5seq Xseq Tseq at h
  simp_rw [aH_five_eq_a] at h
  have hT : (aH 3 n : ℚ) =
      (((Finset.univ.filter (fun M : Fin 3 × Fin n ≃ Fin (3 * n) =>
        ∀ i i' : Fin 3, ∀ j j' : Fin n,
          ((i = i' ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
          (((i' : ℕ) = (i : ℕ) + 1 ∧ j = j') → M (i, j) < M (i', j')) ∧
          (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
          (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j') < M (i', j)))).card : ℕ) : ℚ) := by
    unfold aH ValidH
    congr 2
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  rw [hT] at h
  exact h

end OMA181199

theorem OMA.solution : OMA.R_oeis_a181199_R1.H2 :=
  OMA181199.h2_proved
