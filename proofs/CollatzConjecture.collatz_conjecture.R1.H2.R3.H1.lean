import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

-- Problem: CollatzConjecture.collatz_conjecture.R1.H2.R3.H1
-- Effective lower bound for N * log 2 - K * log 3 >= 1 / (2^100 * K^20)
-- via Salikhov (a = 2) real integral family, explicit Almkvist-Zeilberger 3rd-order recurrence,
-- polynomial partial fractions, and elementary Chebyshev bound lcm(1..m) <= 4^m.

namespace SalikhovLog23

noncomputable section

open Polynomial Finset

/-! ### Part 1: Elementary Chebyshev bound `lcm(1..m) ≤ 4^m` -/

def L (m : ℕ) : ℕ := (Finset.Icc 1 m).lcm id

lemma L_pos (m : ℕ) : 0 < L m := by
  apply Nat.pos_of_ne_zero
  unfold L
  rw [Finset.lcm_ne_zero_iff]
  intro x hx
  simp only [Finset.mem_Icc] at hx
  exact Nat.ne_of_gt hx.1

lemma dvd_L {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) : d ∣ L m :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd1, hdm⟩)

lemma choose_two_mul_le_four_pow (k : ℕ) : Nat.choose (2 * k) k ≤ 4 ^ k := by
  have h1 : Nat.choose (2 * k) k ≤ ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h1
  calc Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := h1
    _ = (2 ^ 2) ^ k := by rw [pow_mul]
    _ = 4 ^ k := by norm_num

lemma choose_two_mul_add_one_le_four_pow (k : ℕ) : Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
    congr 1; omega
  have hsum : Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) ≤
      ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i := by
    have hmem1 : k ∈ Finset.range (2 * k + 2) := Finset.mem_range.mpr (by omega)
    have hmem2 : k + 1 ∈ Finset.range (2 * k + 2) := Finset.mem_range.mpr (by omega)
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => Nat.choose (2 * k + 1) i) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega)] at hle
    exact hle
  rw [Nat.sum_range_choose, hsym] at hsum
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

-- Prime power divisibility of binomial coefficients via Legendre's formula
lemma prime_dvd_choose_of_lt_le {p a m k : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hkm : k ≤ m) (h1 : k < p ^ a) (h2 : m - k < p ^ a) (h3 : p ^ a ≤ m) :
    p ∣ Nat.choose m k := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : Nat.choose m k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hkm)
  -- Use padicValNat_choose or multiplicity_factorial
  have hfac : k.factorial * (m - k).factorial * Nat.choose m k = m.factorial := by
    rw [show k.factorial * (m - k).factorial * Nat.choose m k =
        Nat.choose m k * k.factorial * (m - k).factorial by ring,
      Nat.choose_mul_factorial_mul_factorial hkm]
  have hval := congrArg (padicValNat p) hfac
  rw [padicValNat.mul (mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (m - k))) hne,
      padicValNat.mul (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (m - k))] at hval
  -- Pick b := Nat.log p m + 1
  set b := Nat.log p m + 1
  have hbm : Nat.log p m < b := Nat.lt_succ_self _
  have hbk : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right hkm) hbm
  have hbmk : Nat.log p (m - k) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le m k)) hbm
  have hab : a < b := lt_of_le_of_lt (Nat.le_log_of_pow_le hp.one_lt h3) hbm
  rw [padicValNat_factorial hbm,
      padicValNat_factorial hbk,
      padicValNat_factorial hbmk] at hval
  -- Compare term by term in Ico 1 b; term at j = a gives >= 1 while all other terms give >= 0
  have hterm_ge : ∀ j ∈ Finset.Ico 1 b, k / p ^ j + (m - k) / p ^ j ≤ m / p ^ j := by
    intro j _
    calc k / p ^ j + (m - k) / p ^ j
        ≤ (k + (m - k)) / p ^ j := Nat.div_add_div_le_add_div
      _ = m / p ^ j := by rw [Nat.add_sub_of_le hkm]
  have hstrict : k / p ^ a + (m - k) / p ^ a + 1 ≤ m / p ^ a := by
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
    have : 1 ≤ m / p ^ a := Nat.div_pos h3 (pow_pos hp.pos a)
    omega
  have hsum_strict :
      ∑ j ∈ Finset.Ico 1 b, (k / p ^ j + (m - k) / p ^ j) + 1 ≤
      ∑ j ∈ Finset.Ico 1 b, (m / p ^ j) := by
    have ha_mem : a ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨ha, hab⟩
    rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ (fun j => m / p ^ j) ha_mem]
    have herase : ∑ j ∈ (Finset.Ico 1 b).erase a, (k / p ^ j + (m - k) / p ^ j) ≤
        ∑ j ∈ (Finset.Ico 1 b).erase a, (m / p ^ j) :=
      Finset.sum_le_sum (fun j hj => hterm_ge j (Finset.mem_of_mem_erase hj))
    omega
  rw [Finset.sum_add_distrib] at hsum_strict
  have hpos_v : 1 ≤ padicValNat p (Nat.choose m k) := by omega
  have hdvd1 : p ^ 1 ∣ Nat.choose m k := (padicValNat_dvd_iff_le hne).mpr hpos_v
  simpa using hdvd1

lemma prime_pow_dvd_L_mul_choose {m k p a : ℕ} (hp : p.Prime)
    (hkm : k ≤ m) (hmk : m - k ≤ k) (hpa : p ^ a ≤ m) :
    p ^ a ∣ L k * Nat.choose m k := by
  by_cases hle : p ^ a ≤ k
  · exact dvd_mul_of_dvd_left (dvd_L (pow_pos hp.pos a) hle) _
  · push Not at hle
    have ha : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at hle hpa
      omega
    have hprev : p ^ (a - 1) ≤ k := by
      have hp2 : 2 ≤ p := hp.two_le
      have hmul : 2 * p ^ (a - 1) ≤ p ^ a := by
        calc 2 * p ^ (a - 1) ≤ p * p ^ (a - 1) := Nat.mul_le_mul_right _ hp2
          _ = p ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
      omega
    have hd1 : p ^ (a - 1) ∣ L k := dvd_L (pow_pos hp.pos (a - 1)) hprev
    have hd2 : p ∣ Nat.choose m k :=
      prime_dvd_choose_of_lt_le hp ha hkm hle (lt_of_le_of_lt hmk hle) hpa
    have hmul_dvd : p ^ (a - 1) * p ∣ L k * Nat.choose m k := mul_dvd_mul hd1 hd2
    rwa [← pow_succ, Nat.sub_add_cancel ha] at hmul_dvd

lemma L_dvd_L_mul_choose {m k : ℕ} (hkm : k ≤ m) (hmk : m - k ≤ k) :
    L m ∣ L k * Nat.choose m k := by
  unfold L
  apply Finset.lcm_dvd
  intro d hd
  simp only [Finset.mem_Icc] at hd
  have hd0 : d ≠ 0 := by omega
  have htarget0 : L k * Nat.choose m k ≠ 0 :=
    mul_ne_zero (Nat.ne_of_gt (L_pos k)) (Nat.ne_of_gt (Nat.choose_pos hkm))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpad
  have hpa_le : p ^ a ≤ m := le_trans (Nat.le_of_dvd (by omega : 0 < d) hpad) hd.2
  exact prime_pow_dvd_L_mul_choose hp hkm hmk hpa_le

lemma L_le_four_pow : ∀ m : ℕ, L m ≤ 4 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [L]
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      by_cases heven : Even (n + 3)
      · obtain ⟨k, hk⟩ := heven
        have hk2 : n + 3 = 2 * k := by omega
        have hk_lt : k < n + 3 := by omega
        have hdvd := L_dvd_L_mul_choose (m := 2 * k) (k := k) (by omega) (by omega)
        have hpos : 0 < L k * Nat.choose (2 * k) k :=
          mul_pos (L_pos k) (Nat.choose_pos (by omega))
        rw [hk2]
        calc L (2 * k) ≤ L k * Nat.choose (2 * k) k := Nat.le_of_dvd hpos hdvd
          _ ≤ 4 ^ k * 4 ^ k := Nat.mul_le_mul (ih k hk_lt) (choose_two_mul_le_four_pow k)
          _ = 4 ^ (2 * k) := by rw [← pow_add, two_mul]
      · have hodd : Odd (n + 3) := Nat.not_even_iff_odd.mp heven
        obtain ⟨k, hk⟩ := hodd
        have hk1_lt : k + 1 < n + 3 := by omega
        have hdvd := L_dvd_L_mul_choose (m := 2 * k + 1) (k := k + 1) (by omega) (by omega)
        have hpos : 0 < L (k + 1) * Nat.choose (2 * k + 1) (k + 1) :=
          mul_pos (L_pos (k + 1)) (Nat.choose_pos (by omega))
        have hch : Nat.choose (2 * k + 1) (k + 1) ≤ 4 ^ k := by
          have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
            rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
            congr 1; omega
          rw [hsym]
          exact choose_two_mul_add_one_le_four_pow k
        rw [hk]
        calc L (2 * k + 1) ≤ L (k + 1) * Nat.choose (2 * k + 1) (k + 1) := Nat.le_of_dvd hpos hdvd
          _ ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul (ih (k + 1) hk1_lt) hch
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega

/-! ### Part 2: Salikhov (a = 2) polynomials, partial fractions, and divisibility -/

def wFn (τ : ℝ) : ℝ := τ * (τ + 1)

def QwPoly : Polynomial ℤ := (1 + 4 * X) * (12 + 49 * X) * (6 + 25 * X)

def PPoly : Polynomial ℤ :=
  (1 + 2 * X) ^ 2 * (12 + 49 * X + 49 * X ^ 2) * (6 + 25 * X + 25 * X ^ 2)

def P3Poly : Polynomial ℤ :=
  (1 + 6 * X) ^ 2 * (4 + 49 * X + 147 * X ^ 2) * (2 + 25 * X + 75 * X ^ 2)

def P4Poly : Polynomial ℤ :=
  (1 + 8 * X) ^ 2 * (3 + 49 * X + 196 * X ^ 2) * (3 + 50 * X + 200 * X ^ 2)

lemma PPoly_eq_QwPoly_comp : PPoly = QwPoly.comp (X * (X + 1)) := by
  simp only [PPoly, QwPoly, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.ofNat_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  ring

lemma PPoly_symm : PPoly.comp (-1 - X) = PPoly := by
  simp only [PPoly, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.ofNat_comp, Polynomial.one_comp, Polynomial.X_comp]
  ring

lemma PPoly_comp_three : PPoly.comp (3 * X) = 9 * P3Poly := by
  simp only [PPoly, P3Poly, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.ofNat_comp, Polynomial.one_comp, Polynomial.X_comp]
  ring

lemma PPoly_comp_four : PPoly.comp (4 * X) = 8 * P4Poly := by
  simp only [PPoly, P4Poly, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.ofNat_comp, Polynomial.one_comp, Polynomial.X_comp]
  ring

-- Polar coefficients c_j(n) for 1 <= j <= 2n + 1
def cCoeff (n j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (2 * n + 2 - j),
    (-1 : ℤ) ^ r * (Nat.choose (2 * n + r) r : ℤ) * (PPoly ^ n).coeff (2 * n + 1 - j - r)

-- Polynomial part in w: QquotW n = sum_{m < n} [w^(2n+1+m)](QwPoly^n) * X^m
def QquotW (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range n, Polynomial.C ((QwPoly ^ n).coeff (2 * n + 1 + m)) * X ^ m

def QquotTau (n : ℕ) : Polynomial ℤ :=
  (QquotW n).comp (X * (X + 1))

lemma coeff_comp_C_mul_X (p : Polynomial ℤ) (c : ℤ) (m : ℕ) :
    (p.comp (Polynomial.C c * X)).coeff m = c ^ m * p.coeff m := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp [mul_comm]
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
  · have hzero : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hlt := Finset.mem_range.mp hb
    rw [if_neg (by omega)]

lemma pow_three_dvd_PPoly_coeff (n m : ℕ) (hm : m ≤ 2 * n) :
    (3 : ℤ) ^ (2 * n - m) ∣ (PPoly ^ n).coeff m := by
  have hcomp : (PPoly ^ n).comp (Polynomial.C (3 : ℤ) * X) = (9 : Polynomial ℤ) ^ n * P3Poly ^ n := by
    rw [show Polynomial.C (3 : ℤ) * X = 3 * X by simp, Polynomial.pow_comp, PPoly_comp_three, mul_pow]
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff m) hcomp
  rw [coeff_comp_C_mul_X] at hc
  simp only [show (9 : Polynomial ℤ) = Polynomial.C (9 : ℤ) by rfl, ← Polynomial.C_pow,
    Polynomial.coeff_C_mul] at hc
  have h9 : (9 : ℤ) ^ n = (3 : ℤ) ^ (2 * n) := by
    rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul]
  rw [h9] at hc
  have hsplit : (3 : ℤ) ^ (2 * n) = (3 : ℤ) ^ m * (3 : ℤ) ^ (2 * n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hsplit, mul_assoc] at hc
  have h3ne : (3 : ℤ) ^ m ≠ 0 := by positivity
  have heq : (PPoly ^ n).coeff m = (3 : ℤ) ^ (2 * n - m) * (P3Poly ^ n).coeff m :=
    mul_left_cancel₀ h3ne (by linarith)
  exact ⟨(P3Poly ^ n).coeff m, heq⟩

lemma pow_three_dvd_cCoeff (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n + 1) :
    (3 : ℤ) ^ (j - 1) ∣ cCoeff n j := by
  unfold cCoeff
  apply Finset.dvd_sum
  intro r hr
  have hr_lt : r < 2 * n + 2 - j := Finset.mem_range.mp hr
  have hm : 2 * n + 1 - j - r ≤ 2 * n := by omega
  have hle : j - 1 ≤ 2 * n - (2 * n + 1 - j - r) := by omega
  have hdvd1 := pow_three_dvd_PPoly_coeff n (2 * n + 1 - j - r) hm
  have hdvd2 : (3 : ℤ) ^ (j - 1) ∣ (3 : ℤ) ^ (2 * n - (2 * n + 1 - j - r)) :=
    pow_dvd_pow 3 hle
  exact dvd_mul_of_dvd_right (dvd_trans hdvd2 hdvd1) _

lemma pow_four_dvd_two_pow_mul_PPoly_coeff (n m : ℕ) (hm : m ≤ 2 * n) :
    (4 : ℤ) ^ (2 * n - m) ∣ (2 : ℤ) ^ n * (PPoly ^ n).coeff m := by
  have hcomp : (PPoly ^ n).comp (Polynomial.C (4 : ℤ) * X) = (8 : Polynomial ℤ) ^ n * P4Poly ^ n := by
    rw [show Polynomial.C (4 : ℤ) * X = 4 * X by simp, Polynomial.pow_comp, PPoly_comp_four, mul_pow]
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff m) hcomp
  rw [coeff_comp_C_mul_X] at hc
  simp only [show (8 : Polynomial ℤ) = Polynomial.C (8 : ℤ) by rfl, ← Polynomial.C_pow,
    Polynomial.coeff_C_mul] at hc
  have hmul : (4 : ℤ) ^ m * ((2 : ℤ) ^ n * (PPoly ^ n).coeff m) =
      (2 : ℤ) ^ n * ((4 : ℤ) ^ m * (PPoly ^ n).coeff m) := by ring
  rw [hc] at hmul
  have h16 : (2 : ℤ) ^ n * (8 : ℤ) ^ n = (4 : ℤ) ^ (2 * n) := by
    rw [show (8 : ℤ) = 2 ^ 3 by norm_num, show (4 : ℤ) = 2 ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; omega
  have hsplit : (4 : ℤ) ^ (2 * n) = (4 : ℤ) ^ m * (4 : ℤ) ^ (2 * n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have h4ne : (4 : ℤ) ^ m ≠ 0 := by positivity
  have heq : (2 : ℤ) ^ n * (PPoly ^ n).coeff m =
      (4 : ℤ) ^ (2 * n - m) * (P4Poly ^ n).coeff m := by
    apply mul_left_cancel₀ h4ne
    calc (4 : ℤ) ^ m * ((2 : ℤ) ^ n * (PPoly ^ n).coeff m)
        = (2 : ℤ) ^ n * ((8 : ℤ) ^ n * (P4Poly ^ n).coeff m) := hmul
      _ = ((2 : ℤ) ^ n * (8 : ℤ) ^ n) * (P4Poly ^ n).coeff m := by ring
      _ = (4 : ℤ) ^ (2 * n) * (P4Poly ^ n).coeff m := by rw [h16]
      _ = (4 : ℤ) ^ m * ((4 : ℤ) ^ (2 * n - m) * (P4Poly ^ n).coeff m) := by rw [hsplit]; ring
  exact ⟨(P4Poly ^ n).coeff m, heq⟩

lemma pow_four_dvd_two_pow_mul_cCoeff (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n + 1) :
    (4 : ℤ) ^ (j - 1) ∣ (2 : ℤ) ^ n * cCoeff n j := by
  unfold cCoeff
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro r hr
  have hr_lt : r < 2 * n + 2 - j := Finset.mem_range.mp hr
  have hm : 2 * n + 1 - j - r ≤ 2 * n := by omega
  have hle : j - 1 ≤ 2 * n - (2 * n + 1 - j - r) := by omega
  have hdvd1 := pow_four_dvd_two_pow_mul_PPoly_coeff n (2 * n + 1 - j - r) hm
  have hdvd2 : (4 : ℤ) ^ (j - 1) ∣ (4 : ℤ) ^ (2 * n - (2 * n + 1 - j - r)) :=
    pow_dvd_pow 4 hle
  have hrew : (2 : ℤ) ^ n * ((-1 : ℤ) ^ r * (Nat.choose (2 * n + r) r : ℤ) *
      (PPoly ^ n).coeff (2 * n + 1 - j - r)) =
      ((-1 : ℤ) ^ r * (Nat.choose (2 * n + r) r : ℤ)) *
      ((2 : ℤ) ^ n * (PPoly ^ n).coeff (2 * n + 1 - j - r)) := by ring
  rw [hrew]
  exact dvd_mul_of_dvd_right (dvd_trans hdvd2 hdvd1) _

/-! ### Part 3: Polynomial partial fraction identity and exact integral evaluation -/

-- Truncated inverse of (1 + X)^M mod X^(s+1)
def invOneAddX (M s : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (s + 1), Polynomial.C ((-1 : ℤ) ^ r * (Nat.choose (M - 1 + r) r : ℤ)) * X ^ r

lemma coeff_invOneAddX (M s k : ℕ) :
    (invOneAddX M s).coeff k =
      if k ≤ s then (-1 : ℤ) ^ k * (Nat.choose (M - 1 + k) k : ℤ) else 0 := by
  unfold invOneAddX
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < s + 1 := Finset.mem_range.mp hb
    have hne : k ≠ b := by omega
    simp [hne]

lemma one_add_X_mul_invOneAddX_coeff (M s k : ℕ) (hM : 1 ≤ M) (hk : k ≤ s) :
    ((1 + X : Polynomial ℤ) * invOneAddX (M + 1) s).coeff k = (invOneAddX M s).coeff k := by
  rw [add_mul, one_mul, Polynomial.coeff_add]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    simp [coeff_invOneAddX]
  | succ k' =>
    rw [Polynomial.coeff_X_mul, coeff_invOneAddX, coeff_invOneAddX, coeff_invOneAddX]
    rw [if_pos hk, if_pos (by omega : k' ≤ s), if_pos hk]
    have hM1 : M + 1 - 1 + (k' + 1) = (M - 1 + k' + 1) + 1 := by omega
    have hM2 : M + 1 - 1 + k' = M - 1 + k' + 1 := by omega
    have hM3 : M - 1 + (k' + 1) = M - 1 + k' + 1 := by omega
    rw [hM1, hM2, hM3, Nat.choose_succ_succ]
    push_cast
    ring

lemma pow_one_add_X_mul_invOneAddX_coeff (M s k : ℕ) (hM : 1 ≤ M) (hk : k ≤ s) :
    ((1 + X : Polynomial ℤ) ^ M * invOneAddX M s).coeff k = if k = 0 then 1 else 0 := by
  induction M generalizing k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one, add_mul, one_mul, Polynomial.coeff_add]
      cases k with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero]
        simp [coeff_invOneAddX]
      | succ k' =>
        rw [Polynomial.coeff_X_mul, coeff_invOneAddX, coeff_invOneAddX, if_pos hk, if_pos (by omega : k' ≤ s)]
        simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
          Nat.succ_ne_zero, ↓reduceIte]
        ring
    | succ m' =>
      have hrew : (1 + X : Polynomial ℤ) ^ (m' + 2) * invOneAddX (m' + 2) s =
          (1 + X : Polynomial ℤ) ^ (m' + 1) * ((1 + X : Polynomial ℤ) * invOneAddX (m' + 2) s) := by
        rw [pow_succ, mul_assoc]
      rw [hrew, Polynomial.coeff_mul, ← ih k (by omega) hk, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hx2 : x.2 ≤ s := by
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        omega
      rw [one_add_X_mul_invOneAddX_coeff (m' + 1) s x.2 (by omega) hx2]

def SPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.Icc 1 (2 * n + 1), Polynomial.C (cCoeff n j) * X ^ (2 * n + 1 - j)

lemma SPoly_coeff (n k : ℕ) (hk : k ≤ 2 * n) :
    (SPoly n).coeff k = cCoeff n (2 * n + 1 - k) := by
  unfold SPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (2 * n + 1 - k)]
  · have hsub : 2 * n + 1 - (2 * n + 1 - k) = k := by omega
    simp [hsub]
  · intro b hb hne
    simp only [Finset.mem_Icc] at hb
    have hneq : k ≠ 2 * n + 1 - b := by omega
    simp [hneq]
  · intro hnot
    exfalso
    apply hnot
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma SPoly_eq_mod (n k : ℕ) (hk : k ≤ 2 * n) :
    (SPoly n).coeff k = (PPoly ^ n * invOneAddX (2 * n + 1) (2 * n)).coeff k := by
  rw [SPoly_coeff n k hk, cCoeff, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : 2 * n + 2 - (2 * n + 1 - k) = k + 1 := by omega
  rw [hsub]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro r hr
  have hr_le : r ≤ k := by
    have := Finset.mem_range.mp hr
    omega
  dsimp only
  rw [coeff_invOneAddX, if_pos (by omega : k - r ≤ 2 * n)]
  have h1 : 2 * n + 1 - (2 * n + 1 - k) - (k + 1 - 1 - r) = r := by omega
  have h2 : k + 1 - 1 - r = k - r := by omega
  have h4 : 2 * n + 1 - 1 + (k - r) = 2 * n + (k - r) := by omega
  rw [h1, h2, h4]
  ring

lemma X_pow_dvd_PPoly_sub_SPoly (n : ℕ) :
    X ^ (2 * n + 1) ∣ PPoly ^ n - (X + 1) ^ (2 * n + 1) * SPoly n := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub]
  have hk_le : k ≤ 2 * n := by omega
  have h1 : ((X + 1) ^ (2 * n + 1) * SPoly n).coeff k =
      ((1 + X) ^ (2 * n + 1) * (PPoly ^ n * invOneAddX (2 * n + 1) (2 * n))).coeff k := by
    rw [show (X + 1 : Polynomial ℤ) = 1 + X by ring, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx2 : x.2 ≤ 2 * n := by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      omega
    rw [SPoly_eq_mod n x.2 hx2]
  rw [h1]
  have hassoc : (1 + X : Polynomial ℤ) ^ (2 * n + 1) * (PPoly ^ n * invOneAddX (2 * n + 1) (2 * n)) =
      PPoly ^ n * ((1 + X : Polynomial ℤ) ^ (2 * n + 1) * invOneAddX (2 * n + 1) (2 * n)) := by
    ring
  rw [hassoc, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (k, 0)]
  · rw [pow_one_add_X_mul_invOneAddX_coeff (2 * n + 1) (2 * n) 0 (by omega) (Nat.zero_le _)]
    simp
  · intro x hx hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx2_ne : x.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · omega
      · exact h0
    rw [pow_one_add_X_mul_invOneAddX_coeff (2 * n + 1) (2 * n) x.2 (by omega) (by omega),
      if_neg hx2_ne, mul_zero]
  · intro hnot
    exfalso
    apply hnot
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero k)

def Rpolar (n : ℕ) : Polynomial ℤ :=
  (X + 1) ^ (2 * n + 1) * SPoly n - X ^ (2 * n + 1) * (SPoly n).comp (-1 - X)

lemma Rpolar_eq_sum (n : ℕ) :
    Rpolar n = ∑ j ∈ Finset.Icc 1 (2 * n + 1),
      Polynomial.C (cCoeff n j) *
        ((X + 1) ^ (2 * n + 1) * X ^ (2 * n + 1 - j) +
         (-1 : Polynomial ℤ) ^ j * X ^ (2 * n + 1) * (X + 1) ^ (2 * n + 1 - j)) := by
  unfold Rpolar SPoly
  rw [Polynomial.sum_comp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Icc] at hj
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hpow : (-1 - X : Polynomial ℤ) ^ (2 * n + 1 - j) =
      (-1 : Polynomial ℤ) ^ (2 * n + 1 - j) * (X + 1) ^ (2 * n + 1 - j) := by
    rw [show (-1 - X : Polynomial ℤ) = (-1) * (X + 1) by ring, mul_pow]
  rw [hpow]
  have hsign : -((-1 : Polynomial ℤ) ^ (2 * n + 1 - j)) = (-1 : Polynomial ℤ) ^ j := by
    have hodd : (-1 : Polynomial ℤ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hmul : (-1 : Polynomial ℤ) ^ (2 * n + 1 - j) * (-1 : Polynomial ℤ) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hj.2, hodd]
    have hsq : (-1 : Polynomial ℤ) ^ j * (-1 : Polynomial ℤ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc -((-1 : Polynomial ℤ) ^ (2 * n + 1 - j))
        = -((-1 : Polynomial ℤ) ^ (2 * n + 1 - j)) * ((-1 : Polynomial ℤ) ^ j * (-1 : Polynomial ℤ) ^ j) := by rw [hsq, mul_one]
      _ = -(((-1 : Polynomial ℤ) ^ (2 * n + 1 - j) * (-1 : Polynomial ℤ) ^ j)) * (-1 : Polynomial ℤ) ^ j := by ring
      _ = -(-1) * (-1 : Polynomial ℤ) ^ j := by rw [hmul]
      _ = (-1 : Polynomial ℤ) ^ j := by ring
  calc (X + 1) ^ (2 * n + 1) * (Polynomial.C (cCoeff n j) * X ^ (2 * n + 1 - j)) -
      X ^ (2 * n + 1) * (Polynomial.C (cCoeff n j) * ((-1) ^ (2 * n + 1 - j) * (X + 1) ^ (2 * n + 1 - j)))
      = Polynomial.C (cCoeff n j) * ((X + 1) ^ (2 * n + 1) * X ^ (2 * n + 1 - j) +
        (-((-1 : Polynomial ℤ) ^ (2 * n + 1 - j))) * X ^ (2 * n + 1) * (X + 1) ^ (2 * n + 1 - j)) := by ring
    _ = Polynomial.C (cCoeff n j) * ((X + 1) ^ (2 * n + 1) * X ^ (2 * n + 1 - j) +
        (-1) ^ j * X ^ (2 * n + 1) * (X + 1) ^ (2 * n + 1 - j)) := by rw [hsign]

lemma Rpolar_symm (n : ℕ) : (Rpolar n).comp (-1 - X) = Rpolar n := by
  unfold Rpolar
  have hinv : (-1 - X : Polynomial ℤ).comp (-1 - X) = X := by
    simp only [Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.one_comp, Polynomial.X_comp]
    ring
  rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
    Polynomial.comp_assoc, hinv, Polynomial.comp_X]
  have h1 : (-1 - X + 1 : Polynomial ℤ) ^ (2 * n + 1) = -(X ^ (2 * n + 1)) := by
    rw [show (-1 - X + 1 : Polynomial ℤ) = (-1) * X by ring, mul_pow, pow_succ, pow_mul]
    norm_num
  have h2 : (-1 - X : Polynomial ℤ) ^ (2 * n + 1) = -((X + 1) ^ (2 * n + 1)) := by
    rw [show (-1 - X : Polynomial ℤ) = (-1) * (X + 1) by ring, mul_pow, pow_succ, pow_mul]
    norm_num
  rw [h1, h2]
  ring

lemma natDegree_SPoly_le (n : ℕ) : (SPoly n).natDegree ≤ 2 * n := by
  unfold SPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  simp only [Finset.mem_Icc] at hj
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

lemma natDegree_Rpolar_le (n : ℕ) : (Rpolar n).natDegree ≤ 4 * n + 1 := by
  unfold Rpolar
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : ((X + 1 : Polynomial ℤ) ^ (2 * n + 1)).natDegree ≤ 2 * n + 1 := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have : (X + 1 : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
      nlinarith
    have h2 := natDegree_SPoly_le n
    omega
  · refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : ((X : Polynomial ℤ) ^ (2 * n + 1)).natDegree ≤ 2 * n + 1 := by
      rw [Polynomial.natDegree_X_pow]
    have h2 : ((SPoly n).comp (-1 - X)).natDegree ≤ 2 * n := by
      refine le_trans Polynomial.natDegree_comp_le ?_
      have hlin : (-1 - X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
      have hs := natDegree_SPoly_le n
      nlinarith
    omega

lemma PPoly_partial_fraction_poly (n : ℕ) :
    PPoly ^ n = QquotTau n * (X * (X + 1)) ^ (2 * n + 1) + Rpolar n := by
  -- Step 1: X^(2n+1) divides PPoly^n - Rpolar n
  have hdvdX : X ^ (2 * n + 1) ∣ PPoly ^ n - Rpolar n := by
    have h1 := X_pow_dvd_PPoly_sub_SPoly n
    have hrew : PPoly ^ n - Rpolar n =
        (PPoly ^ n - (X + 1) ^ (2 * n + 1) * SPoly n) + X ^ (2 * n + 1) * (SPoly n).comp (-1 - X) := by
      unfold Rpolar; ring
    rw [hrew]
    exact dvd_add h1 (dvd_mul_right _ _)
  -- Step 2: (X + 1)^(2n+1) divides PPoly^n - Rpolar n by symmetry X |-> -1 - X
  have hdvdX1 : (X + 1) ^ (2 * n + 1) ∣ PPoly ^ n - Rpolar n := by
    obtain ⟨q, hq⟩ := hdvdX
    have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (-1 - X)) hq
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp] at hcomp
    rw [PPoly_symm, Rpolar_symm] at hcomp
    have hneg : (-1 - X : Polynomial ℤ) ^ (2 * n + 1) = -((X + 1) ^ (2 * n + 1)) := by
      rw [show (-1 - X : Polynomial ℤ) = (-1) * (X + 1) by ring, mul_pow, pow_succ, pow_mul]
      norm_num
    rw [hneg] at hcomp
    exact ⟨-(q.comp (-1 - X)), by rw [hcomp]; ring⟩
  -- Step 3: Coprime => (X*(X+1))^(2n+1) divides PPoly^n - Rpolar n
  have hcop : IsCoprime (X : Polynomial ℤ) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop_pow : IsCoprime ((X : Polynomial ℤ) ^ (2 * n + 1)) ((X + 1) ^ (2 * n + 1)) :=
    hcop.pow
  have hdvd_both : (X * (X + 1)) ^ (2 * n + 1) ∣ PPoly ^ n - Rpolar n := by
    rw [mul_pow]
    exact hcop_pow.mul_dvd hdvdX hdvdX1
  -- Step 4: Express PPoly^n = QquotTau n * (X*(X+1))^(2n+1) + rem with deg(rem) <= 4n
  set remW : Polynomial ℤ := ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C ((QwPoly ^ n).coeff k) * X ^ k
  have hQw_deg : (QwPoly ^ n).natDegree ≤ 3 * n := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have : QwPoly.natDegree ≤ 3 := by unfold QwPoly; compute_degree!
    nlinarith
  have hQw_split : QwPoly ^ n = QquotW n * X ^ (2 * n + 1) + remW := by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
    simp only [QquotW, remW, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < 2 * n + 1
    · rw [if_neg (by omega : ¬ 2 * n + 1 ≤ k), zero_add, Finset.sum_eq_single k]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
    · push Not at hk
      rw [if_pos hk]
      have hrem0 : ∑ x ∈ Finset.range (2 * n + 1), (if k = x then (QwPoly ^ n).coeff x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have := Finset.mem_range.mp hx
        rw [if_neg (by omega)]
      rw [hrem0, add_zero]
      by_cases hk2 : k - (2 * n + 1) < n
      · rw [Finset.sum_eq_single (k - (2 * n + 1))]
        · have : 2 * n + 1 + (k - (2 * n + 1)) = k := by omega
          simp [this]
        · intro b _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk2))
      · have hzero : (QwPoly ^ n).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have := Finset.mem_range.mp hb
        rw [if_neg (by omega)]
  have hP_split : PPoly ^ n = QquotTau n * (X * (X + 1)) ^ (2 * n + 1) + remW.comp (X * (X + 1)) := by
    rw [PPoly_eq_QwPoly_comp, ← Polynomial.pow_comp, hQw_split]
    simp only [QquotTau, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hdvd_diff : (X * (X + 1)) ^ (2 * n + 1) ∣ remW.comp (X * (X + 1)) - Rpolar n := by
    have hrew : remW.comp (X * (X + 1)) - Rpolar n =
        (PPoly ^ n - Rpolar n) - QquotTau n * (X * (X + 1)) ^ (2 * n + 1) := by
      rw [hP_split]; ring
    rw [hrew]
    exact dvd_sub hdvd_both (dvd_mul_left _ _)
  have hrem_deg : (remW.comp (X * (X + 1))).natDegree ≤ 4 * n := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hrw : remW.natDegree ≤ 2 * n := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k hk
      have := Finset.mem_range.mp hk
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
    have hw : (X * (X + 1) : Polynomial ℤ).natDegree ≤ 2 := by compute_degree!
    nlinarith
  have hdiff_deg : (remW.comp (X * (X + 1)) - Rpolar n).natDegree ≤ 4 * n + 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) (natDegree_Rpolar_le n))
  have hmonic : ((X * (X + 1) : Polynomial ℤ) ^ (2 * n + 1)).Monic := by
    apply Polynomial.Monic.pow
    have : (X * (X + 1) : Polynomial ℤ) = X ^ 2 + X := by ring
    rw [this]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hdeg_div : ((X * (X + 1) : Polynomial ℤ) ^ (2 * n + 1)).natDegree = 4 * n + 2 := by
    have : (X * (X + 1) : Polynomial ℤ) = X ^ 2 + X := by ring
    rw [this, Polynomial.Monic.natDegree_pow (Polynomial.monic_X_pow_add (by compute_degree!))]
    have h2 : (X ^ 2 + X : Polynomial ℤ).natDegree = 2 := by compute_degree!
    rw [h2]; ring
  have hdiff_zero : remW.comp (X * (X + 1)) - Rpolar n = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_diff hne
    omega
  have heq_rem : remW.comp (X * (X + 1)) = Rpolar n := sub_eq_zero.mp hdiff_zero
  rw [hP_split, heq_rem]

/-! ### Part 4.1a: Quotient polynomials `Qint1`, `Qint2`, degree bounds, and division uniqueness -/

def num1Poly (n : ℕ) : Polynomial ℤ :=
  14 * (X ^ 2 * (X ^ 2 - 1) * (25 * X ^ 2 - 49)) ^ n

def den1Poly (n : ℕ) : Polynomial ℤ :=
  (X ^ 2 - 49) ^ (2 * n + 1)

def Qint1 (n : ℕ) : Polynomial ℤ :=
  (num1Poly n) /ₘ (den1Poly n)

def num2Poly (n : ℕ) : Polynomial ℤ :=
  10 * (X ^ 2 * (X ^ 2 - 1) * (49 * X ^ 2 - 25)) ^ n

def den2Poly (n : ℕ) : Polynomial ℤ :=
  (X ^ 2 - 25) ^ (2 * n + 1)

def Qint2 (n : ℕ) : Polynomial ℤ :=
  (num2Poly n) /ₘ (den2Poly n)

lemma den1Poly_monic (n : ℕ) : (den1Poly n).Monic := by
  unfold den1Poly
  apply Polynomial.Monic.pow
  rw [show (49 : Polynomial ℤ) = Polynomial.C 49 by simp]
  exact Polynomial.monic_X_pow_sub_C 49 (by norm_num)

lemma den2Poly_monic (n : ℕ) : (den2Poly n).Monic := by
  unfold den2Poly
  apply Polynomial.Monic.pow
  rw [show (25 : Polynomial ℤ) = Polynomial.C 25 by simp]
  exact Polynomial.monic_X_pow_sub_C 25 (by norm_num)

lemma den1Poly_natDegree (n : ℕ) : (den1Poly n).natDegree = 4 * n + 2 := by
  unfold den1Poly
  have hm : (X ^ 2 - 49 : Polynomial ℤ).Monic := by
    rw [show (49 : Polynomial ℤ) = Polynomial.C 49 by simp]
    exact Polynomial.monic_X_pow_sub_C 49 (by norm_num)
  rw [hm.natDegree_pow]
  have h2 : (X ^ 2 - 49 : Polynomial ℤ).natDegree = 2 := by compute_degree!
  rw [h2]; ring

lemma den2Poly_natDegree (n : ℕ) : (den2Poly n).natDegree = 4 * n + 2 := by
  unfold den2Poly
  have hm : (X ^ 2 - 25 : Polynomial ℤ).Monic := by
    rw [show (25 : Polynomial ℤ) = Polynomial.C 25 by simp]
    exact Polynomial.monic_X_pow_sub_C 25 (by norm_num)
  rw [hm.natDegree_pow]
  have h2 : (X ^ 2 - 25 : Polynomial ℤ).natDegree = 2 := by compute_degree!
  rw [h2]; ring

lemma Qint_coeff_eq_zero_of_ge {num den : Polynomial ℤ} {n k : ℕ}
    (hden : den.Monic) (hden_deg : den.natDegree = 4 * n + 2)
    (hnum_deg : num.natDegree ≤ 6 * n) (hk : 2 * n ≤ k) :
    (num /ₘ den).coeff k = 0 := by
  by_cases hq0 : num /ₘ den = 0
  · simp [hq0]
  · have hmul_deg : (den * (num /ₘ den)).natDegree = 4 * n + 2 + (num /ₘ den).natDegree := by
      rw [hden.natDegree_mul' hq0, hden_deg]
    have hsplit : den * (num /ₘ den) = num - num %ₘ den := by
      have h := Polynomial.modByMonic_add_div num den
      linear_combination h
    have hrem_deg : (num %ₘ den).natDegree ≤ 4 * n + 1 := by
      have hlt : (num %ₘ den).degree < den.degree := Polynomial.degree_modByMonic_lt num hden
      rw [Polynomial.degree_eq_natDegree hden.ne_zero, hden_deg] at hlt
      by_cases hr0 : num %ₘ den = 0
      · simp [hr0]
      · rw [Polynomial.degree_eq_natDegree hr0] at hlt
        exact_mod_cast Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
    have hsub_deg : (num - num %ₘ den).natDegree ≤ max (6 * n) (4 * n + 1) :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le_max hnum_deg hrem_deg)
    rw [← hsplit, hmul_deg] at hsub_deg
    have hlt_k : (num /ₘ den).natDegree < k := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_k

lemma Qint1_coeff_eq_zero_of_ge (n k : ℕ) (hk : 2 * n ≤ k) : (Qint1 n).coeff k = 0 := by
  apply Qint_coeff_eq_zero_of_ge (den1Poly_monic n) (den1Poly_natDegree n) _ hk
  unfold num1Poly
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h14 : (14 : Polynomial ℤ).natDegree = 0 := by compute_degree!
  have hbase : (X ^ 2 * (X ^ 2 - 1) * (25 * X ^ 2 - 49) : Polynomial ℤ).natDegree ≤ 6 := by
    compute_degree!
  have hpow : ((X ^ 2 * (X ^ 2 - 1) * (25 * X ^ 2 - 49) : Polynomial ℤ) ^ n).natDegree ≤ 6 * n :=
    le_trans Polynomial.natDegree_pow_le (by nlinarith)
  omega

lemma Qint2_coeff_eq_zero_of_ge (n k : ℕ) (hk : 2 * n ≤ k) : (Qint2 n).coeff k = 0 := by
  apply Qint_coeff_eq_zero_of_ge (den2Poly_monic n) (den2Poly_natDegree n) _ hk
  unfold num2Poly
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h10 : (10 : Polynomial ℤ).natDegree = 0 := by compute_degree!
  have hbase : (X ^ 2 * (X ^ 2 - 1) * (49 * X ^ 2 - 25) : Polynomial ℤ).natDegree ≤ 6 := by
    compute_degree!
  have hpow : ((X ^ 2 * (X ^ 2 - 1) * (49 * X ^ 2 - 25) : Polynomial ℤ) ^ n).natDegree ≤ 6 * n :=
    le_trans Polynomial.natDegree_pow_le (by nlinarith)
  omega

lemma poly_div_unique_rat {d q₁ q₂ r₁ r₂ : Polynomial ℚ} (hd : d.Monic)
    (heq : d * q₁ + r₁ = d * q₂ + r₂)
    (hr₁ : r₁.degree < d.degree) (hr₂ : r₂.degree < d.degree) : q₁ = q₂ := by
  by_contra hne
  have hsub_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff : d * (q₁ - q₂) = r₂ - r₁ := by linear_combination heq
  have hdeg_lhs : d.degree ≤ (d * (q₁ - q₂)).degree := by
    rw [Polynomial.degree_eq_natDegree hd.ne_zero,
      Polynomial.degree_eq_natDegree (mul_ne_zero hd.ne_zero hsub_ne),
      hd.natDegree_mul' hsub_ne]
    exact_mod_cast Nat.le_add_right d.natDegree (q₁ - q₂).natDegree
  have hdeg_rhs : (r₂ - r₁).degree < d.degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hr₂ hr₁)
  rw [hdiff] at hdeg_lhs
  exact not_lt_of_ge hdeg_lhs hdeg_rhs

/-! ### Part 4.1b: Change-of-variable identity relating `QquotTau` to `Qint1` and `Qint2` -/

lemma QquotTau_eval_eq_Qint_general {n : ℕ} {a : ℚ} (ha : a ≠ 0)
    {num den : Polynomial ℤ} {baseQ : Polynomial ℚ}
    (hden : den.Monic) (hden_deg : den.natDegree = 4 * n + 2)
    (hP_base : (PPoly.map (algebraMap ℤ ℚ)).comp (Polynomial.C (1 / (2 * a)) * X - Polynomial.C (1 / 2)) =
      Polynomial.C (1 / (4 * a ^ 2) ^ 2) * baseQ)
    (hW_base : (Polynomial.C (1 / (2 * a)) * X - Polynomial.C (1 / 2)) *
        ((Polynomial.C (1 / (2 * a)) * X - Polynomial.C (1 / 2)) + 1) =
      Polynomial.C (1 / (4 * a ^ 2)) * (X ^ 2 - Polynomial.C (a ^ 2)))
    (hnum_eq : num.map (algebraMap ℤ ℚ) = Polynomial.C (2 * a) * baseQ ^ n)
    (hden_eq : den.map (algebraMap ℤ ℚ) = (X ^ 2 - Polynomial.C (a ^ 2)) ^ (2 * n + 1))
    (τ : ℝ) :
    Polynomial.aeval τ (QquotTau n) =
      (2 * (a : ℝ)) * Polynomial.aeval ((a : ℝ) * (1 + 2 * τ)) (num /ₘ den) := by
  set lin : Polynomial ℚ := Polynomial.C (1 / (2 * a)) * X - Polynomial.C (1 / 2)
  set f : ℤ →+* ℚ := algebraMap ℤ ℚ
  have ha4 : (4 * a ^ 2 : ℚ) ≠ 0 := by positivity
  -- Map PPoly_partial_fraction_poly to Polynomial ℚ and compose with lin
  have hpf := congrArg (fun p : Polynomial ℤ => (p.map f).comp lin) (PPoly_partial_fraction_poly n)
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_one, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.X_comp, Polynomial.one_comp] at hpf
  rw [hP_base, hW_base] at hpf
  -- Multiply both sides by C (2 * a * (4 * a ^ 2) ^ (2 * n))
  have hpf2 := congrArg (fun p : Polynomial ℚ => Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) * p) hpf
  have hlhs : Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) * (Polynomial.C (1 / (4 * a ^ 2) ^ 2) * baseQ) ^ n =
      num.map f := by
    rw [mul_pow (Polynomial.C (1 / (4 * a ^ 2) ^ 2)), ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, hnum_eq]
    congr 2
    rw [mul_assoc, pow_mul, ← mul_pow]
    have h1 : (4 * a ^ 2) ^ 2 * (1 / (4 * a ^ 2) ^ 2) = 1 := by field_simp
    rw [h1, one_pow, mul_one]
  have hrhs1 : Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) *
      (((QquotTau n).map f).comp lin * (Polynomial.C (1 / (4 * a ^ 2)) * (X ^ 2 - Polynomial.C (a ^ 2))) ^ (2 * n + 1)) =
      den.map f * (Polynomial.C (1 / (2 * a)) * ((QquotTau n).map f).comp lin) := by
    rw [mul_pow (Polynomial.C (1 / (4 * a ^ 2))), ← Polynomial.C_pow, ← hden_eq]
    have hsc : Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) * Polynomial.C ((1 / (4 * a ^ 2)) ^ (2 * n + 1)) =
        Polynomial.C (1 / (2 * a)) := by
      rw [← Polynomial.C_mul]
      congr 1
      rw [pow_succ (1 / (4 * a ^ 2)), mul_assoc, ← mul_assoc ((4 * a ^ 2) ^ (2 * n)), ← mul_pow]
      have h1 : (4 * a ^ 2) * (1 / (4 * a ^ 2)) = 1 := by field_simp
      rw [h1, one_pow, one_mul]
      field_simp
      ring
    calc Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) *
          (((QquotTau n).map f).comp lin * (Polynomial.C ((1 / (4 * a ^ 2)) ^ (2 * n + 1)) * den.map f))
        = den.map f * ((Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) * Polynomial.C ((1 / (4 * a ^ 2)) ^ (2 * n + 1))) *
            ((QquotTau n).map f).comp lin) := by ring
      _ = den.map f * (Polynomial.C (1 / (2 * a)) * ((QquotTau n).map f).comp lin) := by rw [hsc]
  rw [hlhs, mul_add, hrhs1] at hpf2
  -- Compare with mapped divByMonic identity
  have hdiv := congrArg (Polynomial.map f) (Polynomial.modByMonic_add_div num den)
  simp only [Polynomial.map_add, Polynomial.map_mul] at hdiv
  have hcomb : den.map f * (Polynomial.C (1 / (2 * a)) * ((QquotTau n).map f).comp lin) +
      Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) * ((Rpolar n).map f).comp lin =
      den.map f * (num /ₘ den).map f + (num %ₘ den).map f := by
    rw [← hpf2, ← hdiv]; ring
  have hdenQ_monic : (den.map f).Monic := hden.map f
  have hdenQ_deg : (den.map f).degree = (4 * n + 2 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hdenQ_monic.ne_zero, hden.natDegree_map f, hden_deg]
  have hr1_deg : (Polynomial.C (2 * a * (4 * a ^ 2) ^ (2 * n)) * ((Rpolar n).map f).comp lin).degree <
      (den.map f).degree := by
    rw [hdenQ_deg, Polynomial.degree_C_mul (by positivity : 2 * a * (4 * a ^ 2) ^ (2 * n) ≠ 0)]
    by_cases h0 : ((Rpolar n).map f).comp lin = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      have hlin_deg : lin.natDegree ≤ 1 := by
        unfold lin
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
      have hcomp_deg : (((Rpolar n).map f).comp lin).natDegree ≤ 4 * n + 1 := by
        refine le_trans Polynomial.natDegree_comp_le ?_
        have hmap_deg : ((Rpolar n).map f).natDegree ≤ 4 * n + 1 :=
          le_trans Polynomial.natDegree_map_le (natDegree_Rpolar_le n)
        nlinarith
      exact_mod_cast (by omega : (((Rpolar n).map f).comp lin).natDegree < 4 * n + 2)
  have hr2_deg : ((num %ₘ den).map f).degree < (den.map f).degree := by
    rw [hdenQ_deg]
    have hlt : (num %ₘ den).degree < den.degree := Polynomial.degree_modByMonic_lt num hden
    rw [Polynomial.degree_eq_natDegree hden.ne_zero, hden_deg] at hlt
    exact lt_of_le_of_lt Polynomial.degree_map_le hlt
  have hq_eq : Polynomial.C (1 / (2 * a)) * ((QquotTau n).map f).comp lin = (num /ₘ den).map f :=
    poly_div_unique_rat hdenQ_monic hcomb hr1_deg hr2_deg
  -- Evaluate both sides at x = (a : ℝ) * (1 + 2 * τ)
  have heval := congrArg (Polynomial.aeval ((a : ℝ) * (1 + 2 * τ))) hq_eq
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_comp,
    Polynomial.aeval_map_algebraMap, Polynomial.aeval_map_algebraMap] at heval
  have hlin_val : Polynomial.aeval ((a : ℝ) * (1 + 2 * τ)) lin = τ := by
    simp only [lin, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    field_simp
    ring
  rw [hlin_val] at heval
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat] at heval
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hmul := congrArg (fun z : ℝ => 2 * (a : ℝ) * z) heval
  field_simp at hmul ⊢
  linarith

lemma QquotTau_eval_eq_Qint1 (n : ℕ) (τ : ℝ) :
    Polynomial.aeval τ (QquotTau n) = 14 * Polynomial.aeval (7 * (1 + 2 * τ)) (Qint1 n) := by
  have h := QquotTau_eval_eq_Qint_general (n := n) (a := 7) (by norm_num)
    (num := num1Poly n) (den := den1Poly n)
    (baseQ := X ^ 2 * (X ^ 2 - 1) * (25 * X ^ 2 - 49))
    (den1Poly_monic n) (den1Poly_natDegree n)
    (by
      apply Polynomial.funext
      intro x
      simp only [PPoly, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_ofNat, Polynomial.eval₂_one,
        Polynomial.eval₂_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      ring)
    (by
      apply Polynomial.funext
      intro x
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      ring)
    (by
      simp only [num1Poly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X]
      simp only [Polynomial.C_mul, Polynomial.C_ofNat]
      ring)
    (by
      simp only [den1Poly, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_X]
      simp only [Polynomial.C_pow, Polynomial.C_ofNat]
      norm_num)
    τ
  unfold Qint1
  norm_num at h
  linarith

lemma QquotTau_eval_eq_Qint2 (n : ℕ) (τ : ℝ) :
    Polynomial.aeval τ (QquotTau n) = 10 * Polynomial.aeval (5 * (1 + 2 * τ)) (Qint2 n) := by
  have h := QquotTau_eval_eq_Qint_general (n := n) (a := 5) (by norm_num)
    (num := num2Poly n) (den := den2Poly n)
    (baseQ := X ^ 2 * (X ^ 2 - 1) * (49 * X ^ 2 - 25))
    (den2Poly_monic n) (den2Poly_natDegree n)
    (by
      apply Polynomial.funext
      intro x
      simp only [PPoly, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_ofNat, Polynomial.eval₂_one,
        Polynomial.eval₂_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      ring)
    (by
      apply Polynomial.funext
      intro x
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      ring)
    (by
      simp only [num2Poly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X]
      simp only [Polynomial.C_mul, Polynomial.C_ofNat]
      ring)
    (by
      simp only [den2Poly, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_X]
      simp only [Polynomial.C_pow, Polynomial.C_ofNat]
      norm_num)
    τ
  unfold Qint2
  norm_num at h
  linarith

/-! ### Part 4.2a: Rational approximants `A1Q`, `A2Q`, denominator `D`, integrality, and real partial fractions -/

def QwFn (w : ℝ) : ℝ := (1 + 4 * w) * (12 + 49 * w) * (6 + 25 * w)

def FFn (n : ℕ) (τ : ℝ) : ℝ := (QwFn (wFn τ)) ^ n / (wFn τ) ^ (2 * n + 1)

def BInt (n : ℕ) : ℤ := cCoeff n 1

def A1Q (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (2 * n), ((Qint1 n).coeff k : ℚ) / (k + 1 : ℚ)) +
  ∑ j ∈ Finset.Icc 2 (2 * n + 1),
    ((-1 : ℚ) ^ j * (cCoeff n j : ℚ) * (7 : ℚ) ^ (j - 1) / (j - 1 : ℚ)) *
      (1 / (3 : ℚ) ^ (j - 1) - 1 / (4 : ℚ) ^ (j - 1))

def A2Q (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (2 * n), ((Qint2 n).coeff k : ℚ) / (k + 1 : ℚ)) +
  ∑ j ∈ Finset.Icc 2 (2 * n + 1),
    ((-1 : ℚ) ^ j * (cCoeff n j : ℚ) * (5 : ℚ) ^ (j - 1) / (j - 1 : ℚ)) *
      (1 / (2 : ℚ) ^ (j - 1) - 1 / (3 : ℚ) ^ (j - 1))

def D (n : ℕ) : ℕ := 2 ^ n * L (2 * n)

lemma D_pos (n : ℕ) : 0 < D n := mul_pos (by positivity) (L_pos (2 * n))

lemma D_le (n : ℕ) : D n ≤ 32 ^ n := by
  unfold D
  calc 2 ^ n * L (2 * n) ≤ 2 ^ n * 4 ^ (2 * n) := Nat.mul_le_mul_left _ (L_le_four_pow (2 * n))
    _ = 2 ^ n * (4 ^ 2) ^ n := by rw [pow_mul]
    _ = (2 * 4 ^ 2) ^ n := by rw [← mul_pow]
    _ = 32 ^ n := by norm_num

lemma rat_is_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = (z : ℚ) := by
  classical
  refine ⟨∑ i ∈ s, if h : i ∈ s then Classical.choose (hf i h) else 0, ?_⟩
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos hi]
  exact Classical.choose_spec (hf i hi)

lemma rat_div_of_int_dvd {a b : ℤ} (hb : b ≠ 0) (h : b ∣ a) :
    ∃ z : ℤ, (a : ℚ) / (b : ℚ) = (z : ℚ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k, ?_⟩
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp

lemma rat_div_of_nat_dvd {a b : ℕ} (hb : b ≠ 0) (h : b ∣ a) :
    ∃ z : ℤ, (a : ℚ) / (b : ℚ) = (z : ℚ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(k : ℤ), ?_⟩
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp

lemma D_mul_A1Q_int (n : ℕ) : ∃ z : ℤ, (D n : ℚ) * A1Q n = (z : ℚ) := by
  unfold D A1Q
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∃ z : ℤ, ∑ k ∈ Finset.range (2 * n),
      (2 : ℚ) ^ n * (L (2 * n) : ℚ) * (((Qint1 n).coeff k : ℚ) / (k + 1 : ℚ)) = (z : ℚ) := by
    apply rat_is_int_sum
    intro k hk
    have hk_lt : k < 2 * n := Finset.mem_range.mp hk
    obtain ⟨q, hq⟩ := rat_div_of_nat_dvd (by omega : k + 1 ≠ 0) (dvd_L (by omega) (by omega : k + 1 ≤ 2 * n))
    refine ⟨(2 : ℤ) ^ n * (Qint1 n).coeff k * q, ?_⟩
    push_cast at hq ⊢
    rw [← hq]
    ring
  have h2 : ∃ z : ℤ, ∑ j ∈ Finset.Icc 2 (2 * n + 1),
      (2 : ℚ) ^ n * (L (2 * n) : ℚ) *
        (((-1 : ℚ) ^ j * (cCoeff n j : ℚ) * (7 : ℚ) ^ (j - 1) / (j - 1 : ℚ)) *
          (1 / (3 : ℚ) ^ (j - 1) - 1 / (4 : ℚ) ^ (j - 1))) = (z : ℚ) := by
    apply rat_is_int_sum
    intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨ql, hql⟩ := rat_div_of_nat_dvd (by omega : j - 1 ≠ 0)
      (dvd_L (by omega) (by omega : j - 1 ≤ 2 * n))
    obtain ⟨q3, hq3⟩ := rat_div_of_int_dvd (by positivity : (3 : ℤ) ^ (j - 1) ≠ 0)
      (pow_three_dvd_cCoeff n j (by omega) hj.2)
    obtain ⟨q4, hq4⟩ := rat_div_of_int_dvd (by positivity : (4 : ℤ) ^ (j - 1) ≠ 0)
      (pow_four_dvd_two_pow_mul_cCoeff n j (by omega) hj.2)
    refine ⟨(-1 : ℤ) ^ j * (7 : ℤ) ^ (j - 1) * ql * ((2 : ℤ) ^ n * q3 - q4), ?_⟩
    have hj_cast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := Nat.cast_sub (by omega)
    rw [hj_cast] at hql
    push_cast at hq3 hq4 ⊢
    rw [← hql, ← hq3, ← hq4]
    ring
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  exact ⟨z1 + z2, by push_cast; rw [hz1, hz2]⟩

lemma D_mul_A2Q_int (n : ℕ) : ∃ z : ℤ, (D n : ℚ) * A2Q n = (z : ℚ) := by
  unfold D A2Q
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∃ z : ℤ, ∑ k ∈ Finset.range (2 * n),
      (2 : ℚ) ^ n * (L (2 * n) : ℚ) * (((Qint2 n).coeff k : ℚ) / (k + 1 : ℚ)) = (z : ℚ) := by
    apply rat_is_int_sum
    intro k hk
    have hk_lt : k < 2 * n := Finset.mem_range.mp hk
    obtain ⟨q, hq⟩ := rat_div_of_nat_dvd (by omega : k + 1 ≠ 0) (dvd_L (by omega) (by omega : k + 1 ≤ 2 * n))
    refine ⟨(2 : ℤ) ^ n * (Qint2 n).coeff k * q, ?_⟩
    push_cast at hq ⊢
    rw [← hq]
    ring
  have h2 : ∃ z : ℤ, ∑ j ∈ Finset.Icc 2 (2 * n + 1),
      (2 : ℚ) ^ n * (L (2 * n) : ℚ) *
        (((-1 : ℚ) ^ j * (cCoeff n j : ℚ) * (5 : ℚ) ^ (j - 1) / (j - 1 : ℚ)) *
          (1 / (2 : ℚ) ^ (j - 1) - 1 / (3 : ℚ) ^ (j - 1))) = (z : ℚ) := by
    apply rat_is_int_sum
    intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨ql, hql⟩ := rat_div_of_nat_dvd (by omega : j - 1 ≠ 0)
      (dvd_L (by omega) (by omega : j - 1 ≤ 2 * n))
    have hdvd2 : (2 : ℤ) ^ (j - 1) ∣ (2 : ℤ) ^ n * cCoeff n j :=
      dvd_trans (pow_dvd_pow_of_dvd (by decide : (2 : ℤ) ∣ 4) (j - 1))
        (pow_four_dvd_two_pow_mul_cCoeff n j (by omega) hj.2)
    obtain ⟨q2, hq2⟩ := rat_div_of_int_dvd (by positivity : (2 : ℤ) ^ (j - 1) ≠ 0) hdvd2
    obtain ⟨q3, hq3⟩ := rat_div_of_int_dvd (by positivity : (3 : ℤ) ^ (j - 1) ≠ 0)
      (pow_three_dvd_cCoeff n j (by omega) hj.2)
    refine ⟨(-1 : ℤ) ^ j * (5 : ℤ) ^ (j - 1) * ql * (q2 - (2 : ℤ) ^ n * q3), ?_⟩
    have hj_cast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := Nat.cast_sub (by omega)
    rw [hj_cast] at hql
    push_cast at hq2 hq3 ⊢
    rw [← hql, ← hq2, ← hq3]
    ring
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  exact ⟨z1 + z2, by push_cast; rw [hz1, hz2]⟩

lemma aeval_PPoly (τ : ℝ) : Polynomial.aeval τ PPoly = QwFn (wFn τ) := by
  simp only [PPoly, QwFn, wFn, map_mul, map_pow, map_add, map_ofNat, map_one, Polynomial.aeval_X]
  ring

lemma FFn_partial_fraction (n : ℕ) {τ : ℝ} (hτ : τ ≠ 0) (hτ1 : τ + 1 ≠ 0) :
    FFn n τ = Polynomial.aeval τ (QquotTau n) +
      (BInt n : ℝ) * (1 / τ - 1 / (τ + 1)) +
      ∑ j ∈ Finset.Icc 2 (2 * n + 1),
        (cCoeff n j : ℝ) * (1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j) := by
  have hw : wFn τ ≠ 0 := mul_ne_zero hτ hτ1
  have hwpow : (wFn τ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hw
  have hpf := congrArg (Polynomial.aeval τ) (PPoly_partial_fraction_poly n)
  rw [map_pow, aeval_PPoly, map_add, map_mul, map_pow, map_mul, map_add,
    Polynomial.aeval_X, map_one] at hpf
  have hRp := congrArg (Polynomial.aeval τ) (Rpolar_eq_sum n)
  rw [map_sum] at hRp
  have hdiv : FFn n τ = Polynomial.aeval τ (QquotTau n) +
      (Polynomial.aeval τ (Rpolar n)) / (wFn τ) ^ (2 * n + 1) := by
    unfold FFn
    rw [hpf, show τ * (τ + 1) = wFn τ by rfl, add_div, mul_div_cancel_right₀ _ hwpow]
  rw [hdiv, hRp, Finset.sum_div]
  have hsplit_set : Finset.Icc 1 (2 * n + 1) = insert 1 (Finset.Icc 2 (2 * n + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_set, Finset.sum_insert (by simp), ← add_assoc]
  have hterm : ∀ j ∈ Finset.Icc 1 (2 * n + 1),
      Polynomial.aeval τ (Polynomial.C (cCoeff n j) *
        ((X + 1) ^ (2 * n + 1) * X ^ (2 * n + 1 - j) +
         (-1 : Polynomial ℤ) ^ j * X ^ (2 * n + 1) * (X + 1) ^ (2 * n + 1 - j))) /
        (wFn τ) ^ (2 * n + 1) =
      (cCoeff n j : ℝ) * (1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [map_mul, map_add, map_pow, map_neg, map_one,
      Polynomial.aeval_X, map_intCast, eq_intCast]
    have hτpow : τ ^ (2 * n + 1) = τ ^ (2 * n + 1 - j) * τ ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj.2]
    have hτ1pow : (τ + 1) ^ (2 * n + 1) = (τ + 1) ^ (2 * n + 1 - j) * (τ + 1) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj.2]
    have h1 : wFn τ ^ (2 * n + 1) = τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1) := by
      unfold wFn; rw [mul_pow]
    rw [h1]
    have hτp : τ ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hτ
    have hτ1p : (τ + 1) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hτ1
    have hτj : τ ^ j ≠ 0 := pow_ne_zero _ hτ
    have hτ1j : (τ + 1) ^ j ≠ 0 := pow_ne_zero _ hτ1
    rw [div_eq_iff (mul_ne_zero hτp hτ1p)]
    have hcancel1 : (1 / τ ^ j) * (τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1)) =
        (τ + 1) ^ (2 * n + 1) * τ ^ (2 * n + 1 - j) := by
      rw [hτpow]; field_simp
    have hcancel2 : ((-1 : ℝ) ^ j / (τ + 1) ^ j) * (τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1)) =
        (-1 : ℝ) ^ j * τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1 - j) := by
      rw [hτ1pow]; field_simp
    calc (cCoeff n j : ℝ) * ((τ + 1) ^ (2 * n + 1) * τ ^ (2 * n + 1 - j) +
          (-1 : ℝ) ^ j * τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1 - j))
        = (cCoeff n j : ℝ) * ((1 / τ ^ j) * (τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1)) +
          ((-1 : ℝ) ^ j / (τ + 1) ^ j) * (τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1))) := by
          rw [hcancel1, hcancel2]
      _ = (cCoeff n j : ℝ) * (1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j) *
          (τ ^ (2 * n + 1) * (τ + 1) ^ (2 * n + 1)) := by ring
  have h1 := hterm 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
  rw [h1]
  have hB : (cCoeff n 1 : ℝ) * (1 / τ ^ 1 + (-1 : ℝ) ^ 1 / (τ + 1) ^ 1) =
      (BInt n : ℝ) * (1 / τ - 1 / (τ + 1)) := by
    unfold BInt; ring
  rw [hB]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Icc] at hj
  exact hterm j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)

/-! ### Part 4.2b-i: Integrals `E1`, `E2` and derivative / continuity helpers -/

def E1 (n : ℕ) : ℝ := ∫ τ in (-1 / 2 : ℝ)..(-3 / 7 : ℝ), FFn n τ

def E2 (n : ℕ) : ℝ := ∫ τ in (-1 / 2 : ℝ)..(-2 / 5 : ℝ), FFn n τ

lemma continuousOn_FFn_uIcc (n : ℕ) {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b < 0) :
    ContinuousOn (FFn n) (Set.uIcc (-1 / 2 : ℝ) b) := by
  unfold FFn QwFn wFn
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro τ hτ
    rw [Set.uIcc_of_le hb1] at hτ
    have hτ_neg : τ < 0 := lt_of_le_of_lt hτ.2 hb2
    have hτ1_pos : 0 < τ + 1 := by linarith [hτ.1]
    exact pow_ne_zero _ (mul_ne_zero (ne_of_lt hτ_neg) (ne_of_gt hτ1_pos))

lemma hasDerivAt_log_term {τ : ℝ} (hτ : τ < 0) (hτ1 : 0 < τ + 1) :
    HasDerivAt (fun t : ℝ => Real.log (-t) - Real.log (t + 1)) (1 / τ - 1 / (τ + 1)) τ := by
  have h1 : HasDerivAt (fun t : ℝ => Real.log (-t)) (1 / τ) τ := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) τ := (hasDerivAt_id τ).neg
    have hlog := hneg.log (by linarith : -τ ≠ 0)
    convert hlog using 1
    field_simp
  have h2 : HasDerivAt (fun t : ℝ => Real.log (t + 1)) (1 / (τ + 1)) τ := by
    have hadd : HasDerivAt (fun t : ℝ => t + 1) 1 τ := (hasDerivAt_id τ).add_const 1
    have hlog := hadd.log (by linarith : τ + 1 ≠ 0)
    simpa [div_eq_mul_inv] using hlog
  exact h1.sub h2

lemma hasDerivAt_inv_pow_aux {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (-1 / (m : ℝ)) * (1 / t ^ m)) (1 / x ^ (m + 1)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * x ^ (m - 1)) x := by
    simpa using hasDerivAt_pow m x
  have hinv : HasDerivAt (fun t : ℝ => (t ^ m)⁻¹)
      (-((m : ℝ) * x ^ (m - 1)) / (x ^ m) ^ 2) x :=
    hpow.inv (pow_ne_zero m hx)
  have hmul := hinv.const_mul (-1 / (m : ℝ))
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hxm : x ^ m = x ^ (m - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hEq : (fun t : ℝ => (-1 / (m : ℝ)) * (1 / t ^ m)) =
      (fun t : ℝ => (-1 / (m : ℝ)) * (t ^ m)⁻¹) := by
    ext t; simp [one_div]
  rw [hEq]
  have hd : (-1 / (m : ℝ)) * (-((m : ℝ) * x ^ (m - 1)) / (x ^ m) ^ 2) = 1 / x ^ (m + 1) := by
    rw [pow_succ x m, hxm]
    field_simp
  rwa [hd] at hmul

lemma hasDerivAt_pole_term {j : ℕ} (hj : 2 ≤ j) {τ : ℝ} (hτ : τ ≠ 0) (hτ1 : τ + 1 ≠ 0) :
    HasDerivAt
      (fun t : ℝ => (-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1) + (-1 : ℝ) ^ j / (t + 1) ^ (j - 1)))
      (1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j) τ := by
  have hm : 1 ≤ j - 1 := by omega
  have hj_eq : j - 1 + 1 = j := by omega
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ j)
  have h1 := hasDerivAt_inv_pow_aux hm hτ
  rw [hj_eq, hj_cast] at h1
  have h2_base := (hasDerivAt_inv_pow_aux hm hτ1).comp τ ((hasDerivAt_id τ).add_const 1)
  rw [hj_eq, hj_cast, mul_one] at h2_base
  have h2 := h2_base.const_mul ((-1 : ℝ) ^ j)
  have hsum := h1.add h2
  have hfun : (fun t : ℝ => (-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1) + (-1 : ℝ) ^ j / (t + 1) ^ (j - 1))) =
      (fun t : ℝ => (-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1)) +
        (-1 : ℝ) ^ j * ((-1 / ((j : ℝ) - 1)) * (1 / (t + 1) ^ (j - 1)))) := by
    ext t; ring
  rw [hfun]
  have hd : 1 / τ ^ j + (-1 : ℝ) ^ j * (1 / (τ + 1) ^ j) =
      1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j := by ring
  rwa [hd] at hsum

lemma hasDerivAt_poly_term (n : ℕ) (p : Polynomial ℤ)
    (hp : ∀ k, 2 * n ≤ k → p.coeff k = 0) (a τ : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range (2 * n),
        ((p.coeff k : ℝ) / ((k : ℝ) + 1)) * (a * (1 + 2 * t)) ^ (k + 1))
      ((2 * a) * Polynomial.aeval (a * (1 + 2 * τ)) p) τ := by
  have hlin : HasDerivAt (fun t : ℝ => a * (1 + 2 * t)) (2 * a) τ := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 τ := by
      simpa using ((hasDerivAt_id τ).const_mul 2).const_add 1
    simpa [mul_comm] using h1.const_mul a
  have hterm : ∀ k ∈ Finset.range (2 * n),
      HasDerivAt (fun t : ℝ => ((p.coeff k : ℝ) / ((k : ℝ) + 1)) * (a * (1 + 2 * t)) ^ (k + 1))
        ((2 * a) * ((p.coeff k : ℝ) * (a * (1 + 2 * τ)) ^ k)) τ := by
    intro k _
    have hpow := (hlin.pow (k + 1)).const_mul ((p.coeff k : ℝ) / ((k : ℝ) + 1))
    have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hd : ((p.coeff k : ℝ) / ((k : ℝ) + 1)) * (((k + 1 : ℕ) : ℝ) * (a * (1 + 2 * τ)) ^ k * (2 * a)) =
        (2 * a) * ((p.coeff k : ℝ) * (a * (1 + 2 * τ)) ^ k) := by
      push_cast
      field_simp
    simp only [Nat.add_sub_cancel] at hpow
    rwa [hd] at hpow
  have hsum := HasDerivAt.fun_sum hterm
  have heval : Polynomial.aeval (a * (1 + 2 * τ)) p =
      ∑ k ∈ Finset.range (2 * n), (p.coeff k : ℝ) * (a * (1 + 2 * τ)) ^ k := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    simp only [map_mul, map_pow, Polynomial.aeval_X, map_intCast, eq_intCast]
    by_cases hle : p.natDegree + 1 ≤ 2 * n
    · rw [Finset.sum_subset (Finset.range_mono hle)]
      intro k hk hnot
      simp only [Finset.mem_range] at hk hnot
      have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
    · symm
      rw [Finset.sum_subset (Finset.range_mono (by omega : 2 * n ≤ p.natDegree + 1))]
      intro k hk hnot
      simp only [Finset.mem_range] at hk hnot
      have h0 : p.coeff k = 0 := hp k (by omega)
      simp [h0]
  rw [heval, Finset.mul_sum]
  exact hsum

/-! ### Part 4.2b-ii: Exact evaluation of `E1` and `E2` via FTC -/

lemma neg_one_pow_pred_add (j : ℕ) (hj : 1 ≤ j) :
    (-1 : ℝ) ^ (j - 1) + (-1 : ℝ) ^ j = 0 := by
  cases j with
  | zero => omega
  | succ m => simp [pow_succ]

lemma neg_neg_one_pow_pred (j : ℕ) (hj : 1 ≤ j) :
    -((-1 : ℝ) ^ (j - 1)) = (-1 : ℝ) ^ j := by
  linarith [neg_one_pow_pred_add j hj]

lemma integral_FFn_eq_general (n : ℕ) {a b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b < 0)
    (hab : a * (1 + 2 * b) = 1) (p : Polynomial ℤ)
    (hp : ∀ k, 2 * n ≤ k → p.coeff k = 0)
    (hQ : ∀ τ, Polynomial.aeval τ (QquotTau n) = (2 * a) * Polynomial.aeval (a * (1 + 2 * τ)) p) :
    ∫ τ in (-1 / 2 : ℝ)..b, FFn n τ =
      (∑ k ∈ Finset.range (2 * n), (p.coeff k : ℝ) / ((k : ℝ) + 1)) +
      (BInt n : ℝ) * Real.log (-b / (b + 1)) +
      ∑ j ∈ Finset.Icc 2 (2 * n + 1),
        (cCoeff n j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / b ^ (j - 1) + (-1 : ℝ) ^ j / (b + 1) ^ (j - 1))) := by
  let Anti : ℝ → ℝ := fun t =>
    (∑ k ∈ Finset.range (2 * n), ((p.coeff k : ℝ) / ((k : ℝ) + 1)) * (a * (1 + 2 * t)) ^ (k + 1)) +
    (BInt n : ℝ) * (Real.log (-t) - Real.log (t + 1)) +
    ∑ j ∈ Finset.Icc 2 (2 * n + 1),
      (cCoeff n j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1) + (-1 : ℝ) ^ j / (t + 1) ^ (j - 1)))
  have hderiv : ∀ τ ∈ Set.uIcc (-1 / 2 : ℝ) b, HasDerivAt Anti (FFn n τ) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hb1] at hτ
    have hτ_neg : τ < 0 := lt_of_le_of_lt hτ.2 hb2
    have hτ1_pos : 0 < τ + 1 := by linarith [hτ.1]
    have h1 := hasDerivAt_poly_term n p hp a τ
    rw [← hQ τ] at h1
    have h2 := (hasDerivAt_log_term hτ_neg hτ1_pos).const_mul (BInt n : ℝ)
    have h3 : HasDerivAt
        (fun t : ℝ => ∑ j ∈ Finset.Icc 2 (2 * n + 1),
          (cCoeff n j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1) + (-1 : ℝ) ^ j / (t + 1) ^ (j - 1))))
        (∑ j ∈ Finset.Icc 2 (2 * n + 1),
          (cCoeff n j : ℝ) * (1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j)) τ := by
      apply HasDerivAt.fun_sum
      intro j hj
      simp only [Finset.mem_Icc] at hj
      exact (hasDerivAt_pole_term hj.1 (ne_of_lt hτ_neg) (ne_of_gt hτ1_pos)).const_mul (cCoeff n j : ℝ)
    have htot := (h1.add h2).add h3
    rw [← FFn_partial_fraction n (ne_of_lt hτ_neg) (ne_of_gt hτ1_pos)] at htot
    exact htot
  have hint : IntervalIntegrable (FFn n) MeasureTheory.volume (-1 / 2 : ℝ) b :=
    (continuousOn_FFn_uIcc n hb1 hb2).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlow : Anti (-1 / 2) = 0 := by
    dsimp only [Anti]
    have hpoly0 : ∑ k ∈ Finset.range (2 * n),
        ((p.coeff k : ℝ) / ((k : ℝ) + 1)) * (a * (1 + 2 * (-1 / 2 : ℝ))) ^ (k + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hz : a * (1 + 2 * (-1 / 2 : ℝ)) = 0 := by ring
      rw [hz, zero_pow (Nat.succ_ne_zero k), mul_zero]
    have hlog0 : (BInt n : ℝ) * (Real.log (-(-1 / 2 : ℝ)) - Real.log (-1 / 2 + 1)) = 0 := by
      norm_num
    have hpole0 : ∑ j ∈ Finset.Icc 2 (2 * n + 1),
        (cCoeff n j : ℝ) * ((-1 / ((j : ℝ) - 1)) *
          (1 / (-1 / 2 : ℝ) ^ (j - 1) + (-1 : ℝ) ^ j / (-1 / 2 + 1 : ℝ) ^ (j - 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hneg : (-1 / 2 : ℝ) ^ (j - 1) = (-1 : ℝ) ^ (j - 1) * (1 / 2 : ℝ) ^ (j - 1) := by
        rw [← mul_pow]; ring_nf
      have hpos : (-1 / 2 + 1 : ℝ) ^ (j - 1) = (1 / 2 : ℝ) ^ (j - 1) := by norm_num
      have hinv_neg : 1 / ((-1 : ℝ) ^ (j - 1) * (1 / 2 : ℝ) ^ (j - 1)) =
          (-1 : ℝ) ^ (j - 1) / (1 / 2 : ℝ) ^ (j - 1) := by
        have hsq : (-1 : ℝ) ^ (j - 1) * (-1 : ℝ) ^ (j - 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hne1 : (-1 : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hne2 : (1 / 2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
        field_simp
        rw [sq, hsq]
      rw [hneg, hpos, hinv_neg, ← add_div, neg_one_pow_pred_add j (by omega), zero_div, mul_zero, mul_zero]
    rw [hpoly0, hlog0, hpole0]; ring
  rw [hlow, sub_zero]
  dsimp only [Anti]
  have hlogb : Real.log (-b) - Real.log (b + 1) = Real.log (-b / (b + 1)) :=
    (Real.log_div (by linarith) (by linarith)).symm
  rw [hlogb]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  rw [hab, one_pow, mul_one]

lemma E1_eq (n : ℕ) : E1 n = (A1Q n : ℝ) + (BInt n : ℝ) * Real.log (3 / 4) := by
  unfold E1
  rw [integral_FFn_eq_general n (a := 7) (b := -3 / 7) (by norm_num) (by norm_num) (by norm_num)
    (Qint1 n) (Qint1_coeff_eq_zero_of_ge n) (fun τ => by linarith [QquotTau_eval_eq_Qint1 n τ])]
  have hlog : -(-3 / 7 : ℝ) / (-3 / 7 + 1) = 3 / 4 := by norm_num
  rw [hlog]
  unfold A1Q
  push_cast
  have hpole : ∑ j ∈ Finset.Icc 2 (2 * n + 1),
      (cCoeff n j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / (-3 / 7 : ℝ) ^ (j - 1) + (-1 : ℝ) ^ j / (-3 / 7 + 1 : ℝ) ^ (j - 1))) =
      ∑ j ∈ Finset.Icc 2 (2 * n + 1),
        ((-1 : ℝ) ^ j * (cCoeff n j : ℝ) * (7 : ℝ) ^ (j - 1) / ((j : ℝ) - 1)) *
          (1 / (3 : ℝ) ^ (j - 1) - 1 / (4 : ℝ) ^ (j - 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have h1 : 1 / (-3 / 7 : ℝ) ^ (j - 1) = (-1 : ℝ) ^ (j - 1) * ((7 : ℝ) ^ (j - 1) / (3 : ℝ) ^ (j - 1)) := by
      rw [show (-3 / 7 : ℝ) = (-1 : ℝ) * (3 / 7 : ℝ) by norm_num, mul_pow, div_pow]
      have hsq : (-1 : ℝ) ^ (j - 1) * (-1 : ℝ) ^ (j - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hne1 : (-1 : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h3 : (3 : ℝ) ^ (j - 1) ≠ 0 := by positivity
      have h7 : (7 : ℝ) ^ (j - 1) ≠ 0 := by positivity
      field_simp
      rw [sq, hsq]
    have h2 : (-3 / 7 + 1 : ℝ) ^ (j - 1) = (4 : ℝ) ^ (j - 1) / (7 : ℝ) ^ (j - 1) := by
      rw [show (-3 / 7 + 1 : ℝ) = 4 / 7 by norm_num, div_pow]
    rw [h1, h2]
    have hsign : (-1 : ℝ) ^ (j - 1) = -((-1 : ℝ) ^ j) := by
      linarith [neg_neg_one_pow_pred j (by omega)]
    have h4 : (4 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    have h7 : (7 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    have hj0 : ((j : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      linarith
    rw [hsign]
    field_simp
    ring
  rw [hpole]
  ring

lemma E2_eq (n : ℕ) : E2 n = (A2Q n : ℝ) + (BInt n : ℝ) * Real.log (2 / 3) := by
  unfold E2
  rw [integral_FFn_eq_general n (a := 5) (b := -2 / 5) (by norm_num) (by norm_num) (by norm_num)
    (Qint2 n) (Qint2_coeff_eq_zero_of_ge n) (fun τ => by linarith [QquotTau_eval_eq_Qint2 n τ])]
  have hlog : -(-2 / 5 : ℝ) / (-2 / 5 + 1) = 2 / 3 := by norm_num
  rw [hlog]
  unfold A2Q
  push_cast
  have hpole : ∑ j ∈ Finset.Icc 2 (2 * n + 1),
      (cCoeff n j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / (-2 / 5 : ℝ) ^ (j - 1) + (-1 : ℝ) ^ j / (-2 / 5 + 1 : ℝ) ^ (j - 1))) =
      ∑ j ∈ Finset.Icc 2 (2 * n + 1),
        ((-1 : ℝ) ^ j * (cCoeff n j : ℝ) * (5 : ℝ) ^ (j - 1) / ((j : ℝ) - 1)) *
          (1 / (2 : ℝ) ^ (j - 1) - 1 / (3 : ℝ) ^ (j - 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have h1 : 1 / (-2 / 5 : ℝ) ^ (j - 1) = (-1 : ℝ) ^ (j - 1) * ((5 : ℝ) ^ (j - 1) / (2 : ℝ) ^ (j - 1)) := by
      rw [show (-2 / 5 : ℝ) = (-1 : ℝ) * (2 / 5 : ℝ) by norm_num, mul_pow, div_pow]
      have hsq : (-1 : ℝ) ^ (j - 1) * (-1 : ℝ) ^ (j - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hne1 : (-1 : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
      have h5 : (5 : ℝ) ^ (j - 1) ≠ 0 := by positivity
      field_simp
      rw [sq, hsq]
    have h2 : (-2 / 5 + 1 : ℝ) ^ (j - 1) = (3 : ℝ) ^ (j - 1) / (5 : ℝ) ^ (j - 1) := by
      rw [show (-2 / 5 + 1 : ℝ) = 3 / 5 by norm_num, div_pow]
    rw [h1, h2]
    have hsign : (-1 : ℝ) ^ (j - 1) = -((-1 : ℝ) ^ j) := by
      linarith [neg_neg_one_pow_pred j (by omega)]
    have h3 : (3 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    have h5 : (5 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    have h2' : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    have hj0 : ((j : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      linarith
    rw [hsign]
    field_simp
    ring
  rw [hpole]
  ring

/-! ### Part 4.3a-i: Almkvist-Zeilberger recurrence polynomials and symbolic identity -/

def c0 (n : ℕ) : ℝ :=
  5274 + 23653 * (n : ℝ) + 37814 * (n : ℝ) ^ 2 + 27569 * (n : ℝ) ^ 3 +
    9310 * (n : ℝ) ^ 4 + 1176 * (n : ℝ) ^ 5

def c1 (n : ℕ) : ℝ :=
  -161586 - 100675 * (n : ℝ) + 146447 * (n : ℝ) ^ 2 + 168746 * (n : ℝ) ^ 3 +
    59388 * (n : ℝ) ^ 4 + 7056 * (n : ℝ) ^ 5

def c2 (n : ℕ) : ℝ :=
  -749465280 - 2806058754 * (n : ℝ) - 3743005469 * (n : ℝ) ^ 2 -
    2318238187 * (n : ℝ) ^ 3 - 679650090 * (n : ℝ) ^ 4 - 76222440 * (n : ℝ) ^ 5

def c3 (n : ℕ) : ℝ :=
  113040 + 414036 * (n : ℝ) + 534268 * (n : ℝ) ^ 2 + 317376 * (n : ℝ) ^ 3 +
    88592 * (n : ℝ) ^ 4 + 9408 * (n : ℝ) ^ 5

lemma c0_pos (n : ℕ) : 0 < c0 n := by unfold c0; positivity

lemma c3_pos (n : ℕ) : 0 < c3 n := by unfold c3; positivity

def AFn (w : ℝ) : ℝ := 1 + 4 * w

def BFn (w : ℝ) : ℝ := (12 + 49 * w) * (6 + 25 * w)

def BDerivFn (w : ℝ) : ℝ := 594 + 2450 * w

def u0 (n : ℕ) : ℝ :=
  97666560 + 325171584 * (n : ℝ) + 353217024 * (n : ℝ) ^ 2 +
    156473856 * (n : ℝ) ^ 3 + 24385536 * (n : ℝ) ^ 4

def u1 (n : ℕ) : ℝ :=
  3071613312 + 10194416352 * (n : ℝ) + 11014260768 * (n : ℝ) ^ 2 +
    4842307008 * (n : ℝ) ^ 3 + 746807040 * (n : ℝ) ^ 4

def u2 (n : ℕ) : ℝ :=
  29992473072 + 99582015672 * (n : ℝ) + 107665366032 * (n : ℝ) ^ 2 +
    47382959232 * (n : ℝ) ^ 3 + 7318708992 * (n : ℝ) ^ 4

def u3 (n : ℕ) : ℝ :=
  110643184548 + 369295579422 * (n : ℝ) + 402861170754 * (n : ℝ) ^ 2 +
    179558948268 * (n : ℝ) ^ 3 + 28222045488 * (n : ℝ) ^ 4

def u4 (n : ℕ) : ℝ :=
  38974985796 + 146597074470 * (n : ℝ) + 190346802870 * (n : ℝ) ^ 2 +
    103786125408 * (n : ℝ) ^ 3 + 20329747200 * (n : ℝ) ^ 4

def u5 (n : ℕ) : ℝ :=
  -652604265600 - 2111423778800 * (n : ℝ) - 2180327451400 * (n : ℝ) ^ 2 -
    895285360200 * (n : ℝ) ^ 3 - 124519701600 * (n : ℝ) ^ 4

def u6 (n : ℕ) : ℝ :=
  -1085636160000 - 3542147280000 * (n : ℝ) - 3714250960000 * (n : ℝ) ^ 2 -
    1562378720000 * (n : ℝ) ^ 3 - 225886080000 * (n : ℝ) ^ 4

def UnFn (n : ℕ) (w : ℝ) : ℝ :=
  u0 n + u1 n * w + u2 n * w ^ 2 + u3 n * w ^ 3 + u4 n * w ^ 4 + u5 n * w ^ 5 + u6 n * w ^ 6

def UnDerivFn (n : ℕ) (w : ℝ) : ℝ :=
  u1 n + 2 * u2 n * w + 3 * u3 n * w ^ 2 + 4 * u4 n * w ^ 3 + 5 * u5 n * w ^ 4 + 6 * u6 n * w ^ 5

def GFn (n : ℕ) (τ : ℝ) : ℝ :=
  (1 + 2 * τ) * UnFn n (wFn τ) * (AFn (wFn τ)) ^ n * (BFn (wFn τ)) ^ (n + 1) /
    (wFn τ) ^ (2 * n + 6)

lemma az_poly_identity (n : ℕ) (w : ℝ) :
    c0 n * w ^ 6 + c1 n * w ^ 4 * QwFn w + c2 n * w ^ 2 * (QwFn w) ^ 2 + c3 n * (QwFn w) ^ 3 +
      ((2 + 4 * (n : ℝ)) * w * BFn w * UnFn n w +
       (w * UnDerivFn n w - (2 * (n : ℝ) + 6) * UnFn n w) * QwFn w +
       ((n : ℝ) + 1) * w * AFn w * BDerivFn w * UnFn n w) = 0 := by
  unfold c0 c1 c2 c3 QwFn AFn BFn BDerivFn UnFn UnDerivFn u0 u1 u2 u3 u4 u5 u6
  ring

/-! ### Part 4.3a-ii: Derivative of `GFn` and FTC recurrences for `E1`, `E2` -/

lemma hasDerivAt_wFn (τ : ℝ) : HasDerivAt wFn (1 + 2 * τ) τ := by
  have h : HasDerivAt (fun t : ℝ => t * (t + 1)) (1 * (τ + 1) + τ * 1) τ :=
    (hasDerivAt_id τ).mul ((hasDerivAt_id τ).add_const 1)
  have hd : 1 * (τ + 1) + τ * 1 = 1 + 2 * τ := by ring
  rw [hd] at h
  exact h

lemma hasDerivAt_AFn (w : ℝ) : HasDerivAt AFn 4 w := by
  have h : HasDerivAt (fun x : ℝ => 1 + 4 * x) (4 * 1) w :=
    ((hasDerivAt_id w).const_mul 4).const_add 1
  rw [mul_one] at h
  exact h

lemma hasDerivAt_BFn (w : ℝ) : HasDerivAt BFn (BDerivFn w) w := by
  have h1 : HasDerivAt (fun x : ℝ => 12 + 49 * x) 49 w := by
    simpa using ((hasDerivAt_id w).const_mul 49).const_add 12
  have h2 : HasDerivAt (fun x : ℝ => 6 + 25 * x) 25 w := by
    simpa using ((hasDerivAt_id w).const_mul 25).const_add 6
  have h := h1.mul h2
  have hd : 49 * (6 + 25 * w) + (12 + 49 * w) * 25 = BDerivFn w := by unfold BDerivFn; ring
  rw [hd] at h
  exact h

lemma hasDerivAt_UnFn (n : ℕ) (w : ℝ) : HasDerivAt (UnFn n) (UnDerivFn n w) w := by
  unfold UnFn
  have h0 : HasDerivAt (fun _ : ℝ => u0 n) 0 w := hasDerivAt_const w (u0 n)
  have h1 : HasDerivAt (fun x : ℝ => u1 n * x) (u1 n * 1) w := (hasDerivAt_id w).const_mul (u1 n)
  have h2 : HasDerivAt (fun x : ℝ => u2 n * x ^ 2) (u2 n * (↑(2 : ℕ) * w ^ (2 - 1))) w :=
    (hasDerivAt_pow 2 w).const_mul (u2 n)
  have h3 : HasDerivAt (fun x : ℝ => u3 n * x ^ 3) (u3 n * (↑(3 : ℕ) * w ^ (3 - 1))) w :=
    (hasDerivAt_pow 3 w).const_mul (u3 n)
  have h4 : HasDerivAt (fun x : ℝ => u4 n * x ^ 4) (u4 n * (↑(4 : ℕ) * w ^ (4 - 1))) w :=
    (hasDerivAt_pow 4 w).const_mul (u4 n)
  have h5 : HasDerivAt (fun x : ℝ => u5 n * x ^ 5) (u5 n * (↑(5 : ℕ) * w ^ (5 - 1))) w :=
    (hasDerivAt_pow 5 w).const_mul (u5 n)
  have h6 : HasDerivAt (fun x : ℝ => u6 n * x ^ 6) (u6 n * (↑(6 : ℕ) * w ^ (6 - 1))) w :=
    (hasDerivAt_pow 6 w).const_mul (u6 n)
  have h := (((((h0.add h1).add h2).add h3).add h4).add h5).add h6
  have hd : 0 + u1 n * 1 + u2 n * (↑(2 : ℕ) * w ^ (2 - 1)) + u3 n * (↑(3 : ℕ) * w ^ (3 - 1)) +
      u4 n * (↑(4 : ℕ) * w ^ (4 - 1)) + u5 n * (↑(5 : ℕ) * w ^ (5 - 1)) +
      u6 n * (↑(6 : ℕ) * w ^ (6 - 1)) = UnDerivFn n w := by
    unfold UnDerivFn; norm_num; ring
  rw [hd] at h
  exact h

lemma AFn_mul_deriv_pow (n : ℕ) (w : ℝ) :
    AFn w * ((n : ℝ) * (AFn w) ^ (n - 1) * 4) = 4 * (n : ℝ) * (AFn w) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

lemma hasDerivAt_GFn (n : ℕ) {τ : ℝ} (hw : wFn τ ≠ 0) :
    HasDerivAt (GFn n)
      (-(c0 n * FFn n τ + c1 n * FFn (n + 1) τ + c2 n * FFn (n + 2) τ + c3 n * FFn (n + 3) τ)) τ := by
  set w := wFn τ
  let gW : ℝ → ℝ := fun x => UnFn n x * (AFn x) ^ n * (BFn x) ^ (n + 1) / x ^ (2 * n + 6)
  have hU := hasDerivAt_UnFn n w
  have hA := (hasDerivAt_AFn w).pow n
  have hB := (hasDerivAt_BFn w).pow (n + 1)
  simp only [Nat.add_sub_cancel] at hB
  have hnum := (hU.mul hA).mul hB
  have hden := hasDerivAt_pow (2 * n + 6) w
  have hgW : HasDerivAt gW
      ((((UnDerivFn n w * (AFn w) ^ n + UnFn n w * ((n : ℝ) * (AFn w) ^ (n - 1) * 4)) * (BFn w) ^ (n + 1) +
        UnFn n w * (AFn w) ^ n * (((n + 1 : ℕ) : ℝ) * (BFn w) ^ n * BDerivFn w)) * w ^ (2 * n + 6) -
        UnFn n w * (AFn w) ^ n * (BFn w) ^ (n + 1) * (((2 * n + 6 : ℕ) : ℝ) * w ^ (2 * n + 5))) /
      (w ^ (2 * n + 6)) ^ 2) w := by
    have hgW0 := hnum.div hden (pow_ne_zero _ hw)
    have hfun : (UnFn n * AFn ^ n * BFn ^ (n + 1) / fun x => x ^ (2 * n + 6)) = gW := by
      ext x; simp [gW]
    rw [hfun] at hgW0
    simpa only [Pi.mul_apply, Pi.pow_apply, show 2 * n + 6 - 1 = 2 * n + 5 by omega] using hgW0
  have h12 : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).const_add 1
  have hG_prod := h12.mul (hgW.comp τ (hasDerivAt_wFn τ))
  have hG_eq : ((fun t : ℝ => 1 + 2 * t) * gW ∘ wFn) = GFn n := by
    ext t; unfold GFn; dsimp only [gW, Pi.mul_apply, Function.comp_apply]; ring
  rw [hG_eq] at hG_prod
  dsimp only [Function.comp_apply] at hG_prod
  have h12_sq : (1 + 2 * τ) * (1 + 2 * τ) = AFn w := by unfold AFn w wFn; ring
  have hQw : QwFn w = AFn w * BFn w := by unfold QwFn AFn BFn; ring
  have hQw_pow : (AFn w) ^ n * (BFn w) ^ n = (QwFn w) ^ n := by rw [← mul_pow, ← hQw]
  have hA_pow := AFn_mul_deriv_pow n w
  have hw26 : w ^ (2 * n + 6) = w ^ (2 * n + 5) * w := by rw [← pow_succ]
  have hw27 : w ^ (2 * n + 7) = w ^ (2 * n + 6) * w := by rw [← pow_succ]
  have hF0 : FFn n τ = (QwFn w) ^ n * w ^ 6 / w ^ (2 * n + 7) := by
    change (QwFn w) ^ n / w ^ (2 * n + 1) = _
    rw [show 2 * n + 7 = (2 * n + 1) + 6 by omega, pow_add w (2 * n + 1) 6]; field_simp
  have hF1 : FFn (n + 1) τ = (QwFn w) ^ n * (w ^ 4 * QwFn w) / w ^ (2 * n + 7) := by
    change (QwFn w) ^ (n + 1) / w ^ (2 * (n + 1) + 1) = _
    rw [pow_succ, show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      show 2 * n + 7 = (2 * n + 3) + 4 by omega, pow_add w (2 * n + 3) 4]; field_simp
  have hF2 : FFn (n + 2) τ = (QwFn w) ^ n * (w ^ 2 * (QwFn w) ^ 2) / w ^ (2 * n + 7) := by
    change (QwFn w) ^ (n + 2) / w ^ (2 * (n + 2) + 1) = _
    rw [pow_add, show 2 * (n + 2) + 1 = 2 * n + 5 by omega,
      show 2 * n + 7 = (2 * n + 5) + 2 by omega, pow_add w (2 * n + 5) 2]; field_simp
  have hF3 : FFn (n + 3) τ = (QwFn w) ^ n * (QwFn w) ^ 3 / w ^ (2 * n + 7) := by
    change (QwFn w) ^ (n + 3) / w ^ (2 * (n + 3) + 1) = _
    rw [pow_add, show 2 * (n + 3) + 1 = 2 * n + 7 by omega]
  have hderiv_eq :
      2 * gW w + (1 + 2 * τ) *
        ((((UnDerivFn n w * (AFn w) ^ n + UnFn n w * ((n : ℝ) * (AFn w) ^ (n - 1) * 4)) * (BFn w) ^ (n + 1) +
          UnFn n w * (AFn w) ^ n * (((n + 1 : ℕ) : ℝ) * (BFn w) ^ n * BDerivFn w)) * w ^ (2 * n + 6) -
          UnFn n w * (AFn w) ^ n * (BFn w) ^ (n + 1) * (((2 * n + 6 : ℕ) : ℝ) * w ^ (2 * n + 5))) /
        (w ^ (2 * n + 6)) ^ 2 * (1 + 2 * τ)) =
      -(c0 n * FFn n τ + c1 n * FFn (n + 1) τ + c2 n * FFn (n + 2) τ + c3 n * FFn (n + 3) τ) := by
    rw [hF0, hF1, hF2, hF3]
    dsimp only [gW]
    have hwp : w ^ (2 * n + 6) ≠ 0 := pow_ne_zero _ hw
    have hwp7 : w ^ (2 * n + 7) ≠ 0 := pow_ne_zero _ hw
    have h_az := az_poly_identity n w
    have hstep : 2 * (UnFn n w * (AFn w) ^ n * (BFn w) ^ (n + 1) / w ^ (2 * n + 6)) +
        (1 + 2 * τ) *
          ((((UnDerivFn n w * (AFn w) ^ n + UnFn n w * ((n : ℝ) * (AFn w) ^ (n - 1) * 4)) * (BFn w) ^ (n + 1) +
            UnFn n w * (AFn w) ^ n * (((n + 1 : ℕ) : ℝ) * (BFn w) ^ n * BDerivFn w)) * w ^ (2 * n + 6) -
            UnFn n w * (AFn w) ^ n * (BFn w) ^ (n + 1) * (((2 * n + 6 : ℕ) : ℝ) * w ^ (2 * n + 5))) /
          (w ^ (2 * n + 6)) ^ 2 * (1 + 2 * τ)) =
        (QwFn w) ^ n / w ^ (2 * n + 7) *
          ((2 + 4 * (n : ℝ)) * w * BFn w * UnFn n w +
           (w * UnDerivFn n w - (2 * (n : ℝ) + 6) * UnFn n w) * QwFn w +
           ((n : ℝ) + 1) * w * AFn w * BDerivFn w * UnFn n w) := by
      have hre : (1 + 2 * τ) * ((((UnDerivFn n w * (AFn w) ^ n + UnFn n w * ((n : ℝ) * (AFn w) ^ (n - 1) * 4)) *
            (BFn w) ^ (n + 1) + UnFn n w * (AFn w) ^ n * (((n + 1 : ℕ) : ℝ) * (BFn w) ^ n * BDerivFn w)) *
            w ^ (2 * n + 6) - UnFn n w * (AFn w) ^ n * (BFn w) ^ (n + 1) *
            (((2 * n + 6 : ℕ) : ℝ) * w ^ (2 * n + 5))) / (w ^ (2 * n + 6)) ^ 2 * (1 + 2 * τ)) =
          AFn w * (((UnDerivFn n w * (AFn w) ^ n + UnFn n w * ((n : ℝ) * (AFn w) ^ (n - 1) * 4)) *
            (BFn w) ^ (n + 1) + UnFn n w * (AFn w) ^ n * (((n + 1 : ℕ) : ℝ) * (BFn w) ^ n * BDerivFn w)) *
            w ^ (2 * n + 6) - UnFn n w * (AFn w) ^ n * (BFn w) ^ (n + 1) *
            (((2 * n + 6 : ℕ) : ℝ) * w ^ (2 * n + 5))) / (w ^ (2 * n + 6)) ^ 2 := by
        rw [← h12_sq]; ring
      rw [hre, pow_succ (BFn w) n, hw27, hw26, ← hQw_pow, hQw]
      push_cast
      field_simp
      linear_combination (BFn w) ^ n * BFn w * UnFn n w * w * hA_pow
    rw [hstep]
    field_simp
    linear_combination (QwFn w) ^ n * h_az
  rwa [hderiv_eq] at hG_prod

lemma GFn_neg_half (n : ℕ) : GFn n (-1 / 2) = 0 := by
  unfold GFn; norm_num

lemma GFn_neg_three_sevenths (n : ℕ) : GFn n (-3 / 7) = 0 := by
  unfold GFn BFn wFn; norm_num

lemma GFn_neg_two_fifths (n : ℕ) : GFn n (-2 / 5) = 0 := by
  unfold GFn BFn wFn; norm_num

lemma integral_FFn_recurrence (n : ℕ) {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b < 0)
    (hGb : GFn n b = 0) :
    c0 n * (∫ τ in (-1 / 2 : ℝ)..b, FFn n τ) +
    c1 n * (∫ τ in (-1 / 2 : ℝ)..b, FFn (n + 1) τ) +
    c2 n * (∫ τ in (-1 / 2 : ℝ)..b, FFn (n + 2) τ) +
    c3 n * (∫ τ in (-1 / 2 : ℝ)..b, FFn (n + 3) τ) = 0 := by
  have hint0 : IntervalIntegrable (FFn n) MeasureTheory.volume (-1 / 2 : ℝ) b :=
    (continuousOn_FFn_uIcc n hb1 hb2).intervalIntegrable
  have hint1 : IntervalIntegrable (FFn (n + 1)) MeasureTheory.volume (-1 / 2 : ℝ) b :=
    (continuousOn_FFn_uIcc (n + 1) hb1 hb2).intervalIntegrable
  have hint2 : IntervalIntegrable (FFn (n + 2)) MeasureTheory.volume (-1 / 2 : ℝ) b :=
    (continuousOn_FFn_uIcc (n + 2) hb1 hb2).intervalIntegrable
  have hint3 : IntervalIntegrable (FFn (n + 3)) MeasureTheory.volume (-1 / 2 : ℝ) b :=
    (continuousOn_FFn_uIcc (n + 3) hb1 hb2).intervalIntegrable
  have hderiv : ∀ τ ∈ Set.uIcc (-1 / 2 : ℝ) b,
      HasDerivAt (GFn n)
        (-(c0 n * FFn n τ + c1 n * FFn (n + 1) τ + c2 n * FFn (n + 2) τ + c3 n * FFn (n + 3) τ)) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hb1] at hτ
    have hw : wFn τ ≠ 0 :=
      mul_ne_zero (ne_of_lt (lt_of_le_of_lt hτ.2 hb2)) (ne_of_gt (by linarith [hτ.1]))
    exact hasDerivAt_GFn n hw
  have hint_all : IntervalIntegrable
      (fun τ => -(c0 n * FFn n τ + c1 n * FFn (n + 1) τ + c2 n * FFn (n + 2) τ + c3 n * FFn (n + 3) τ))
      MeasureTheory.volume (-1 / 2 : ℝ) b :=
    (((hint0.const_mul (c0 n)).add (hint1.const_mul (c1 n))).add (hint2.const_mul (c2 n))).add
      (hint3.const_mul (c3 n)) |>.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_all
  rw [hGb, GFn_neg_half n, sub_self, intervalIntegral.integral_neg] at hftc
  rw [intervalIntegral.integral_add
        (((hint0.const_mul (c0 n)).add (hint1.const_mul (c1 n))).add (hint2.const_mul (c2 n)))
        (hint3.const_mul (c3 n)),
      intervalIntegral.integral_add
        ((hint0.const_mul (c0 n)).add (hint1.const_mul (c1 n)))
        (hint2.const_mul (c2 n)),
      intervalIntegral.integral_add (hint0.const_mul (c0 n)) (hint1.const_mul (c1 n)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

lemma E1_recurrence (n : ℕ) :
    c0 n * E1 n + c1 n * E1 (n + 1) + c2 n * E1 (n + 2) + c3 n * E1 (n + 3) = 0 :=
  integral_FFn_recurrence n (by norm_num) (by norm_num) (GFn_neg_three_sevenths n)

lemma E2_recurrence (n : ℕ) :
    c0 n * E2 n + c1 n * E2 (n + 1) + c2 n * E2 (n + 2) + c3 n * E2 (n + 3) = 0 :=
  integral_FFn_recurrence n (by norm_num) (by norm_num) (GFn_neg_two_fifths n)

/-! ### Part 4.3b-i: Zero-residue polynomial lemma and rational antiderivative `HFPoly` -/

lemma zero_residue_poly : ∀ (M : ℕ) (H : Polynomial ℝ) (C : ℝ),
    Polynomial.derivative H * (X * (X + 1)) - Polynomial.C (M : ℝ) * H * (2 * X + 1) =
      Polynomial.C C * (X * (X + 1)) ^ M → C = 0 := by
  intro M
  induction M with
  | zero =>
    intro H C heq
    have h0 := congrArg (Polynomial.eval 0) heq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      Nat.cast_zero, pow_zero] at h0
    linarith
  | succ m ih =>
    intro H C heq
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h0 := congrArg (Polynomial.eval 0) heq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_ofNat] at h0
    have hH0 : H.eval 0 = 0 := by
      have hpow0 : (0 * (0 + 1) : ℝ) ^ (m + 1) = 0 := by rw [zero_mul, zero_pow (Nat.succ_ne_zero m)]
      rw [hpow0] at h0
      have hprod : ((m + 1 : ℕ) : ℝ) * H.eval 0 = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hm_ne
    have hneg1 := congrArg (Polynomial.eval (-1)) heq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_ofNat] at hneg1
    have hH1 : H.eval (-1) = 0 := by
      have hpow1 : ((-1 : ℝ) * (-1 + 1)) ^ (m + 1) = 0 := by
        rw [show (-1 : ℝ) * (-1 + 1) = 0 by ring, zero_pow (Nat.succ_ne_zero m)]
      rw [hpow1] at hneg1
      have hprod : ((m + 1 : ℕ) : ℝ) * H.eval (-1) = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hm_ne
    have hdvdX : (X : Polynomial ℝ) ∣ H := by
      have h := Polynomial.dvd_iff_isRoot.mpr hH0
      simpa using h
    have hdvdX1 : (X + 1 : Polynomial ℝ) ∣ H := by
      have h := Polynomial.dvd_iff_isRoot.mpr hH1
      simpa [sub_neg_eq_add] using h
    have hcop : IsCoprime (X : Polynomial ℝ) (X + 1) := ⟨-1, 1, by ring⟩
    obtain ⟨H₁, hH_eq⟩ := hcop.mul_dvd hdvdX hdvdX1
    have hH_deriv : Polynomial.derivative H =
        (2 * X + 1) * H₁ + X * (X + 1) * Polynomial.derivative H₁ := by
      rw [hH_eq, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_one]
      ring
    have hfact : (X * (X + 1) : Polynomial ℝ) *
        (Polynomial.derivative H₁ * (X * (X + 1)) - Polynomial.C (m : ℝ) * H₁ * (2 * X + 1)) =
        (X * (X + 1) : Polynomial ℝ) * (Polynomial.C C * (X * (X + 1)) ^ m) := by
      rw [hH_deriv, hH_eq, Nat.cast_succ, Polynomial.C_add, Polynomial.C_1, pow_succ] at heq
      linear_combination heq
    have hW_ne : (X * (X + 1) : Polynomial ℝ) ≠ 0 := by
      intro hz
      have := congrArg (Polynomial.eval 1) hz
      norm_num at this
    exact ih H₁ C (mul_left_cancel₀ hW_ne hfact)

lemma poly_eq_of_eval_eq_of_wFn_ne_zero {p q : Polynomial ℝ}
    (h : ∀ τ : ℝ, wFn τ ≠ 0 → p.eval τ = q.eval τ) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := (Finset.range ((p - q).natDegree + 1)).image (fun k : ℕ => (k + 1 : ℝ))
  have hScard : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have : (a : ℝ) = (b : ℝ) := by linarith
      exact_mod_cast this
  have hsub_roots : S.val ⊆ (p - q).roots := by
    intro x hx
    rw [Finset.mem_val] at hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub]
    have hw : wFn ((k + 1 : ℝ)) ≠ 0 := by unfold wFn; positivity
    exact sub_eq_zero.mpr (h _ hw)
  have hle : S.card ≤ (p - q).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub_roots)
  have hle_deg := Polynomial.card_roots' (p - q)
  omega

def QintPoly (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range ((QquotTau m).natDegree + 1),
    Polynomial.C (((QquotTau m).coeff k : ℝ) / ((k : ℝ) + 1)) * X ^ (k + 1)

def PoleAntideriv (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 2 (2 * m + 1),
    Polynomial.C (-(cCoeff m j : ℝ) / ((j : ℝ) - 1)) *
      (((X + 1) ^ (j - 1) + (-1 : Polynomial ℝ) ^ j * X ^ (j - 1)) *
       (X * (X + 1)) ^ (2 * m + 1 - j))

def HFPoly (m : ℕ) : Polynomial ℝ :=
  QintPoly m * (X * (X + 1)) ^ (2 * m) + PoleAntideriv m

lemma hasDerivAt_QintPoly (m : ℕ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => (QintPoly m).eval t) (Polynomial.aeval τ (QquotTau m)) τ := by
  have hfun : (fun t : ℝ => (QintPoly m).eval t) =
      fun t : ℝ => ∑ k ∈ Finset.range ((QquotTau m).natDegree + 1),
        (((QquotTau m).coeff k : ℝ) / ((k : ℝ) + 1)) * t ^ (k + 1) := by
    ext t
    unfold QintPoly
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hfun]
  have hterm : ∀ k ∈ Finset.range ((QquotTau m).natDegree + 1),
      HasDerivAt (fun t : ℝ => (((QquotTau m).coeff k : ℝ) / ((k : ℝ) + 1)) * t ^ (k + 1))
        (((QquotTau m).coeff k : ℝ) * τ ^ k) τ := by
    intro k _
    have hpow := (hasDerivAt_pow (k + 1) τ).const_mul (((QquotTau m).coeff k : ℝ) / ((k : ℝ) + 1))
    simp only [Nat.add_sub_cancel] at hpow
    have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hd : (((QquotTau m).coeff k : ℝ) / ((k : ℝ) + 1)) * (((k + 1 : ℕ) : ℝ) * τ ^ k) =
        ((QquotTau m).coeff k : ℝ) * τ ^ k := by
      push_cast; field_simp
    rwa [hd] at hpow
  have hsum := HasDerivAt.fun_sum hterm
  have heval : Polynomial.aeval τ (QquotTau m) =
      ∑ k ∈ Finset.range ((QquotTau m).natDegree + 1), ((QquotTau m).coeff k : ℝ) * τ ^ k := by
    conv_lhs => rw [(QquotTau m).as_sum_range_C_mul_X_pow]
    rw [map_sum]
    simp only [map_mul, map_pow, Polynomial.aeval_X, map_intCast, eq_intCast]
  rwa [← heval] at hsum

lemma HFPoly_div_eq (m : ℕ) {t : ℝ} (ht : t ≠ 0) (ht1 : t + 1 ≠ 0) :
    (HFPoly m).eval t / (wFn t) ^ (2 * m) =
      (QintPoly m).eval t +
      ∑ j ∈ Finset.Icc 2 (2 * m + 1),
        (cCoeff m j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1) + (-1 : ℝ) ^ j / (t + 1) ^ (j - 1))) := by
  have hw : wFn t ≠ 0 := mul_ne_zero ht ht1
  have hwp : (wFn t) ^ (2 * m) ≠ 0 := pow_ne_zero _ hw
  unfold HFPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [show t * (t + 1) = wFn t by rfl, add_div, mul_div_cancel_right₀ _ hwp]
  congr 1
  unfold PoleAntideriv
  rw [Polynomial.eval_finsetSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Icc] at hj
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one]
  rw [show t * (t + 1) = wFn t by rfl]
  have hsplit : 2 * m = (j - 1) + (2 * m + 1 - j) := by omega
  have hwp_split : (wFn t) ^ (2 * m) = t ^ (j - 1) * (t + 1) ^ (j - 1) * (wFn t) ^ (2 * m + 1 - j) := by
    conv_lhs => rw [hsplit, pow_add]
    unfold wFn; rw [mul_pow]
  rw [hwp_split]
  have ht_p : t ^ (j - 1) ≠ 0 := pow_ne_zero _ ht
  have ht1_p : (t + 1) ^ (j - 1) ≠ 0 := pow_ne_zero _ ht1
  have hw_p : (wFn t) ^ (2 * m + 1 - j) ≠ 0 := pow_ne_zero _ hw
  have hj0 : ((j : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    linarith
  field_simp

lemma hasDerivAt_HFPoly_div (m : ℕ) {τ : ℝ} (hw : wFn τ ≠ 0) :
    HasDerivAt (fun t : ℝ => (HFPoly m).eval t / (wFn t) ^ (2 * m))
      (FFn m τ - (BInt m : ℝ) * (1 / τ - 1 / (τ + 1))) τ := by
  have hτ : τ ≠ 0 := left_ne_zero_of_mul hw
  have hτ1 : τ + 1 ≠ 0 := right_ne_zero_of_mul hw
  let rhsFn : ℝ → ℝ := fun t =>
    (QintPoly m).eval t +
    ∑ j ∈ Finset.Icc 2 (2 * m + 1),
      (cCoeff m j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1) + (-1 : ℝ) ^ j / (t + 1) ^ (j - 1)))
  have hrhs : HasDerivAt rhsFn (FFn m τ - (BInt m : ℝ) * (1 / τ - 1 / (τ + 1))) τ := by
    have h1 := hasDerivAt_QintPoly m τ
    have h2 : HasDerivAt
        (fun t : ℝ => ∑ j ∈ Finset.Icc 2 (2 * m + 1),
          (cCoeff m j : ℝ) * ((-1 / ((j : ℝ) - 1)) * (1 / t ^ (j - 1) + (-1 : ℝ) ^ j / (t + 1) ^ (j - 1))))
        (∑ j ∈ Finset.Icc 2 (2 * m + 1),
          (cCoeff m j : ℝ) * (1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j)) τ := by
      apply HasDerivAt.fun_sum
      intro j hj
      simp only [Finset.mem_Icc] at hj
      exact (hasDerivAt_pole_term hj.1 hτ hτ1).const_mul (cCoeff m j : ℝ)
    have hsum := h1.add h2
    have hpf := FFn_partial_fraction m hτ hτ1
    have hd : Polynomial.aeval τ (QquotTau m) +
        ∑ j ∈ Finset.Icc 2 (2 * m + 1), (cCoeff m j : ℝ) * (1 / τ ^ j + (-1 : ℝ) ^ j / (τ + 1) ^ j) =
        FFn m τ - (BInt m : ℝ) * (1 / τ - 1 / (τ + 1)) := by linarith
    rwa [hd] at hsum
  have hev : (fun t : ℝ => (HFPoly m).eval t / (wFn t) ^ (2 * m)) =ᶠ[nhds τ] rhsFn := by
    have hcont : Continuous wFn := by unfold wFn; fun_prop
    have hopen : IsOpen {t : ℝ | wFn t ≠ 0} := isOpen_ne.preimage hcont
    filter_upwards [hopen.mem_nhds hw] with t ht
    exact HFPoly_div_eq m (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht)
  exact hrhs.congr_of_eventuallyEq hev

/-! ### Part 4.3b-ii: Three-term recurrences for `BInt`, `A1Q`, and `A2Q` -/

def UnPoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (u0 n) + Polynomial.C (u1 n) * X + Polynomial.C (u2 n) * X ^ 2 +
    Polynomial.C (u3 n) * X ^ 3 + Polynomial.C (u4 n) * X ^ 4 +
    Polynomial.C (u5 n) * X ^ 5 + Polynomial.C (u6 n) * X ^ 6

def HGPoly (n : ℕ) : Polynomial ℝ :=
  (1 + 2 * X) * (UnPoly n).comp (X * (X + 1)) *
    (1 + 4 * (X * (X + 1))) ^ n *
    ((12 + 49 * (X * (X + 1))) * (6 + 25 * (X * (X + 1)))) ^ (n + 1)

lemma HGPoly_div_eq (n : ℕ) (t : ℝ) :
    (HGPoly n).eval t / (wFn t) ^ (2 * n + 6) = GFn n t := by
  unfold HGPoly UnPoly GFn UnFn AFn BFn wFn
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]

def HComb (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (c0 n) * HFPoly n * (X * (X + 1)) ^ 6 +
  Polynomial.C (c1 n) * HFPoly (n + 1) * (X * (X + 1)) ^ 4 +
  Polynomial.C (c2 n) * HFPoly (n + 2) * (X * (X + 1)) ^ 2 +
  Polynomial.C (c3 n) * HFPoly (n + 3) +
  HGPoly n

lemma HComb_div_eq (n : ℕ) {t : ℝ} (hw : wFn t ≠ 0) :
    (HComb n).eval t / (wFn t) ^ (2 * n + 6) =
      c0 n * ((HFPoly n).eval t / (wFn t) ^ (2 * n)) +
      c1 n * ((HFPoly (n + 1)).eval t / (wFn t) ^ (2 * (n + 1))) +
      c2 n * ((HFPoly (n + 2)).eval t / (wFn t) ^ (2 * (n + 2))) +
      c3 n * ((HFPoly (n + 3)).eval t / (wFn t) ^ (2 * (n + 3))) +
      GFn n t := by
  unfold HComb
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rw [show t * (t + 1) = wFn t by rfl, add_div, add_div, add_div, add_div, HGPoly_div_eq]
  have h0 : (wFn t) ^ (2 * n + 6) = (wFn t) ^ (2 * n) * (wFn t) ^ 6 := pow_add _ _ _
  have h1 : (wFn t) ^ (2 * n + 6) = (wFn t) ^ (2 * (n + 1)) * (wFn t) ^ 4 := by
    rw [← pow_add]; congr 1
  have h2 : (wFn t) ^ (2 * n + 6) = (wFn t) ^ (2 * (n + 2)) * (wFn t) ^ 2 := by
    rw [← pow_add]; congr 1
  have h3 : 2 * n + 6 = 2 * (n + 3) := by omega
  have hw6 : (wFn t) ^ 6 ≠ 0 := pow_ne_zero _ hw
  have hw4 : (wFn t) ^ 4 ≠ 0 := pow_ne_zero _ hw
  have hw2 : (wFn t) ^ 2 ≠ 0 := pow_ne_zero _ hw
  have hwn0 : (wFn t) ^ (2 * n) ≠ 0 := pow_ne_zero _ hw
  have hwn1 : (wFn t) ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ hw
  have hwn2 : (wFn t) ^ (2 * (n + 2)) ≠ 0 := pow_ne_zero _ hw
  have hwn3 : (wFn t) ^ (2 * (n + 3)) ≠ 0 := pow_ne_zero _ hw
  congr 1
  congr 1
  · congr 1
    · congr 1
      · rw [h0]; field_simp
      · rw [h1]; field_simp
    · rw [h2]; field_simp
  · rw [h3]; field_simp

lemma B_recurrence (n : ℕ) :
    c0 n * (BInt n : ℝ) + c1 n * (BInt (n + 1) : ℝ) +
    c2 n * (BInt (n + 2) : ℝ) + c3 n * (BInt (n + 3) : ℝ) = 0 := by
  set Cval : ℝ :=
    c0 n * (BInt n : ℝ) + c1 n * (BInt (n + 1) : ℝ) +
    c2 n * (BInt (n + 2) : ℝ) + c3 n * (BInt (n + 3) : ℝ)
  have hpoint : ∀ τ : ℝ, wFn τ ≠ 0 →
      (Polynomial.derivative (HComb n) * (X * (X + 1)) -
        Polynomial.C ((2 * n + 6 : ℕ) : ℝ) * HComb n * (2 * X + 1)).eval τ =
      (Polynomial.C (-Cval) * (X * (X + 1)) ^ (2 * n + 6)).eval τ := by
    intro τ hw
    have hτ : τ ≠ 0 := left_ne_zero_of_mul hw
    have hτ1 : τ + 1 ≠ 0 := right_ne_zero_of_mul hw
    -- Derivative A: via partial fraction antiderivatives + hasDerivAt_GFn
    have hdA : HasDerivAt (fun t : ℝ => (HComb n).eval t / (wFn t) ^ (2 * n + 6))
        (-(Cval / wFn τ)) τ := by
      have h0 := (hasDerivAt_HFPoly_div n hw).const_mul (c0 n)
      have h1 := (hasDerivAt_HFPoly_div (n + 1) hw).const_mul (c1 n)
      have h2 := (hasDerivAt_HFPoly_div (n + 2) hw).const_mul (c2 n)
      have h3 := (hasDerivAt_HFPoly_div (n + 3) hw).const_mul (c3 n)
      have hG := hasDerivAt_GFn n hw
      have hsum := (((h0.add h1).add h2).add h3).add hG
      have hfrac : 1 / τ - 1 / (τ + 1) = 1 / wFn τ := by unfold wFn; field_simp; ring
      have hderiv_eq :
          c0 n * (FFn n τ - (BInt n : ℝ) * (1 / τ - 1 / (τ + 1))) +
          c1 n * (FFn (n + 1) τ - (BInt (n + 1) : ℝ) * (1 / τ - 1 / (τ + 1))) +
          c2 n * (FFn (n + 2) τ - (BInt (n + 2) : ℝ) * (1 / τ - 1 / (τ + 1))) +
          c3 n * (FFn (n + 3) τ - (BInt (n + 3) : ℝ) * (1 / τ - 1 / (τ + 1))) +
          -(c0 n * FFn n τ + c1 n * FFn (n + 1) τ + c2 n * FFn (n + 2) τ + c3 n * FFn (n + 3) τ) =
          -(Cval / wFn τ) := by
        rw [hfrac]; dsimp only [Cval]; ring
      rw [hderiv_eq] at hsum
      have hev : (fun t : ℝ => (HComb n).eval t / (wFn t) ^ (2 * n + 6)) =ᶠ[nhds τ]
          (fun t : ℝ =>
            c0 n * ((HFPoly n).eval t / (wFn t) ^ (2 * n)) +
            c1 n * ((HFPoly (n + 1)).eval t / (wFn t) ^ (2 * (n + 1))) +
            c2 n * ((HFPoly (n + 2)).eval t / (wFn t) ^ (2 * (n + 2))) +
            c3 n * ((HFPoly (n + 3)).eval t / (wFn t) ^ (2 * (n + 3))) +
            GFn n t) := by
        have hcont : Continuous wFn := by unfold wFn; fun_prop
        have hopen : IsOpen {t : ℝ | wFn t ≠ 0} := isOpen_ne.preimage hcont
        filter_upwards [hopen.mem_nhds hw] with t ht
        exact HComb_div_eq n ht
      exact hsum.congr_of_eventuallyEq hev
    -- Derivative B: via Polynomial.hasDerivAt and quotient rule
    have hdB : HasDerivAt (fun t : ℝ => (HComb n).eval t / (wFn t) ^ (2 * n + 6))
        (((Polynomial.derivative (HComb n)).eval τ * (wFn τ) ^ (2 * n + 6) -
          (HComb n).eval τ * (((2 * n + 6 : ℕ) : ℝ) * (wFn τ) ^ (2 * n + 5) * (1 + 2 * τ))) /
          ((wFn τ) ^ (2 * n + 6)) ^ 2) τ := by
      have hnum := (HComb n).hasDerivAt τ
      have hden := (hasDerivAt_wFn τ).pow (2 * n + 6)
      simp only [show 2 * n + 6 - 1 = 2 * n + 5 by omega] at hden
      exact hnum.div hden (pow_ne_zero _ hw)
    have heq := hdB.unique hdA
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    rw [show τ * (τ + 1) = wFn τ by rfl]
    have hw26 : (wFn τ) ^ (2 * n + 6) = (wFn τ) ^ (2 * n + 5) * wFn τ := pow_succ _ _
    have hwp : (wFn τ) ^ (2 * n + 6) ≠ 0 := pow_ne_zero _ hw
    have hwp5 : (wFn τ) ^ (2 * n + 5) ≠ 0 := pow_ne_zero _ hw
    rw [hw26] at heq ⊢
    field_simp at heq
    linear_combination heq
  have hpoly := poly_eq_of_eval_eq_of_wFn_ne_zero hpoint
  have hneg0 := zero_residue_poly (2 * n + 6) (HComb n) (-Cval) hpoly
  linarith

lemma A1_recurrence (n : ℕ) :
    c0 n * (A1Q n : ℝ) + c1 n * (A1Q (n + 1) : ℝ) +
    c2 n * (A1Q (n + 2) : ℝ) + c3 n * (A1Q (n + 3) : ℝ) = 0 := by
  have hE := E1_recurrence n
  rw [E1_eq n, E1_eq (n + 1), E1_eq (n + 2), E1_eq (n + 3)] at hE
  linear_combination hE - Real.log (3 / 4) * B_recurrence n

lemma A2_recurrence (n : ℕ) :
    c0 n * (A2Q n : ℝ) + c1 n * (A2Q (n + 1) : ℝ) +
    c2 n * (A2Q (n + 2) : ℝ) + c3 n * (A2Q (n + 3) : ℝ) = 0 := by
  have hE := E2_recurrence n
  rw [E2_eq n, E2_eq (n + 1), E2_eq (n + 2), E2_eq (n + 3)] at hE
  linear_combination hE - Real.log (2 / 3) * B_recurrence n

/-! ### Part 4.4: Exact initial values (`n = 0, 1, 2`) and Casoratian nonvanishing -/

lemma divByMonic_eq_of_eq_mul_add {a d q r : Polynomial ℤ} (hd : d.Monic)
    (heq : a = d * q + r) (hr : r.degree < d.degree) : a /ₘ d = q := by
  by_contra hne
  have hsub_ne : a /ₘ d - q ≠ 0 := sub_ne_zero.mpr hne
  have hmod := Polynomial.modByMonic_add_div a d
  have hdiff : d * (a /ₘ d - q) = r - a %ₘ d := by linear_combination hmod + heq
  have hdeg_lhs : d.degree ≤ (d * (a /ₘ d - q)).degree := by
    rw [Polynomial.degree_eq_natDegree hd.ne_zero,
      Polynomial.degree_eq_natDegree (mul_ne_zero hd.ne_zero hsub_ne),
      hd.natDegree_mul' hsub_ne]
    exact_mod_cast Nat.le_add_right d.natDegree (a /ₘ d - q).natDegree
  have hrem_deg : (a %ₘ d).degree < d.degree := Polynomial.degree_modByMonic_lt a hd
  have hdeg_rhs : (r - a %ₘ d).degree < d.degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hr hrem_deg)
  rw [hdiff] at hdeg_lhs
  exact not_lt_of_ge hdeg_lhs hdeg_rhs

lemma PPoly_expanded :
    PPoly = 72 + 882 * X + 4483 * X ^ 2 + 12102 * X ^ 3 + 18301 * X ^ 4 +
      14700 * X ^ 5 + 4900 * X ^ 6 := by
  unfold PPoly; ring

lemma PPoly_coeff_0 : PPoly.coeff 0 = 72 := by rw [PPoly_expanded]; simp
lemma PPoly_coeff_1 : PPoly.coeff 1 = 882 := by rw [PPoly_expanded]; simp [Polynomial.coeff_X_pow]
lemma PPoly_coeff_2 : PPoly.coeff 2 = 4483 := by rw [PPoly_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
lemma PPoly_coeff_3 : PPoly.coeff 3 = 12102 := by rw [PPoly_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
lemma PPoly_coeff_4 : PPoly.coeff 4 = 18301 := by rw [PPoly_expanded]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

lemma PPoly_sq_coeff_0 : (PPoly ^ 2).coeff 0 = 5184 := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [PPoly_coeff_0]

lemma PPoly_sq_coeff_1 : (PPoly ^ 2).coeff 1 = 127008 := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, PPoly_coeff_0, PPoly_coeff_1]

lemma PPoly_sq_coeff_2 : (PPoly ^ 2).coeff 2 = 1423476 := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, PPoly_coeff_0, PPoly_coeff_1, PPoly_coeff_2]

lemma PPoly_sq_coeff_3 : (PPoly ^ 2).coeff 3 = 9650700 := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, PPoly_coeff_0, PPoly_coeff_1, PPoly_coeff_2, PPoly_coeff_3]

lemma PPoly_sq_coeff_4 : (PPoly ^ 2).coeff 4 = 44080561 := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, PPoly_coeff_0, PPoly_coeff_1, PPoly_coeff_2, PPoly_coeff_3, PPoly_coeff_4]

lemma Qint1_one : Qint1 1 = 350 := by
  unfold Qint1
  refine divByMonic_eq_of_eq_mul_add (den1Poly_monic 1)
    (r := 41177150 - 2520364 * X ^ 2 + 50414 * X ^ 4)
    (by unfold num1Poly den1Poly; ring) ?_
  rw [Polynomial.degree_eq_natDegree (den1Poly_monic 1).ne_zero, den1Poly_natDegree 1]
  have hr : (41177150 - 2520364 * X ^ 2 + 50414 * X ^ 4 : Polynomial ℤ).degree ≤ 4 := by
    compute_degree!
  exact lt_of_le_of_lt hr (by decide)

lemma Qint2_one : Qint2 1 = 490 := by
  unfold Qint2
  refine divByMonic_eq_of_eq_mul_add (den2Poly_monic 1)
    (r := 7656250 - 918500 * X ^ 2 + 36010 * X ^ 4)
    (by unfold num2Poly den2Poly; ring) ?_
  rw [Polynomial.degree_eq_natDegree (den2Poly_monic 1).ne_zero, den2Poly_natDegree 1]
  have hr : (7656250 - 918500 * X ^ 2 + 36010 * X ^ 4 : Polynomial ℤ).degree ≤ 4 := by
    compute_degree!
  exact lt_of_le_of_lt hr (by decide)

lemma Qint1_two : Qint1 2 = 2091950 + 8750 * X ^ 2 := by
  unfold Qint1
  refine divByMonic_eq_of_eq_mul_add (den1Poly_monic 2)
    (r := 590924097145550 - 57826718831000 * X ^ 2 + 2208948245364 * X ^ 4 -
      39933533528 * X ^ 6 + 302551214 * X ^ 8)
    (by unfold num1Poly den1Poly; ring) ?_
  rw [Polynomial.degree_eq_natDegree (den1Poly_monic 2).ne_zero, den1Poly_natDegree 2]
  have hr : (590924097145550 - 57826718831000 * X ^ 2 + 2208948245364 * X ^ 4 -
      39933533528 * X ^ 6 + 302551214 * X ^ 8 : Polynomial ℤ).degree ≤ 8 := by
    compute_degree!
  exact lt_of_le_of_lt hr (by decide)

lemma Qint2_two : Qint2 2 = 2928730 + 24010 * X ^ 2 := by
  unfold Qint2
  refine divByMonic_eq_of_eq_mul_add (den2Poly_monic 2)
    (r := 28600878906250 - 5485703125000 * X ^ 2 + 410719537500 * X ^ 4 -
      14553037000 * X ^ 6 + 216108010 * X ^ 8)
    (by unfold num2Poly den2Poly; ring) ?_
  rw [Polynomial.degree_eq_natDegree (den2Poly_monic 2).ne_zero, den2Poly_natDegree 2]
  have hr : (28600878906250 - 5485703125000 * X ^ 2 + 410719537500 * X ^ 4 -
      14553037000 * X ^ 6 + 216108010 * X ^ 8 : Polynomial ℤ).degree ≤ 8 := by
    compute_degree!
  exact lt_of_le_of_lt hr (by decide)

lemma BInt_0 : BInt 0 = 1 := by simp [BInt, cCoeff]
lemma A1Q_0 : A1Q 0 = 0 := by simp [A1Q]
lemma A2Q_0 : A2Q 0 = 0 := by simp [A2Q]

lemma cCoeff_1_1 : cCoeff 1 1 = 2269 := by
  simp [cCoeff, Finset.sum_range_succ, PPoly_coeff_0, PPoly_coeff_1, PPoly_coeff_2]; decide

lemma cCoeff_1_2 : cCoeff 1 2 = 666 := by
  simp [cCoeff, Finset.sum_range_succ, PPoly_coeff_0, PPoly_coeff_1]

lemma cCoeff_1_3 : cCoeff 1 3 = 72 := by
  simp [cCoeff, PPoly_coeff_0]

lemma BInt_1 : BInt 1 = 2269 := cCoeff_1_1

lemma A1Q_1 : A1Q 1 = 2611 / 4 := by
  unfold A1Q
  rw [Qint1_one]
  have hIcc : Finset.Icc 2 (2 * 1 + 1) = {2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_pair (by decide : 2 ≠ 3), cCoeff_1_2, cCoeff_1_3,
    Polynomial.coeff_ofNat_zero, Polynomial.coeff_ofNat_succ]
  norm_num

lemma A2Q_1 : A2Q 1 = 920 := by
  unfold A2Q
  rw [Qint2_one]
  have hIcc : Finset.Icc 2 (2 * 1 + 1) = {2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_pair (by decide : 2 ≠ 3), cCoeff_1_2, cCoeff_1_3,
    Polynomial.coeff_ofNat_zero, Polynomial.coeff_ofNat_succ]
  norm_num

lemma cCoeff_2_1 : cCoeff 2 1 = 13096801 := by
  simp [cCoeff, Finset.sum_range_succ, PPoly_sq_coeff_0, PPoly_sq_coeff_1, PPoly_sq_coeff_2,
    PPoly_sq_coeff_3, PPoly_sq_coeff_4]; decide

lemma cCoeff_2_2 : cCoeff 2 2 = 4257000 := by
  simp [cCoeff, Finset.sum_range_succ, PPoly_sq_coeff_0, PPoly_sq_coeff_1, PPoly_sq_coeff_2,
    PPoly_sq_coeff_3]; decide

lemma cCoeff_2_3 : cCoeff 2 3 = 866196 := by
  simp [cCoeff, Finset.sum_range_succ, PPoly_sq_coeff_0, PPoly_sq_coeff_1, PPoly_sq_coeff_2]; decide

lemma cCoeff_2_4 : cCoeff 2 4 = 101088 := by
  simp [cCoeff, Finset.sum_range_succ, PPoly_sq_coeff_0, PPoly_sq_coeff_1]

lemma cCoeff_2_5 : cCoeff 2 5 = 5184 := by
  simp [cCoeff, PPoly_sq_coeff_0]

lemma BInt_2 : BInt 2 = 13096801 := cCoeff_2_1

lemma A1Q_2 : A1Q 2 = 180850313 / 48 := by
  unfold A1Q
  rw [Qint1_two]
  have hIcc : Finset.Icc 2 (2 * 2 + 1) = {2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_pair (by decide : (4 : ℕ) ≠ 5),
    cCoeff_2_2, cCoeff_2_3, cCoeff_2_4, cCoeff_2_5,
    Polynomial.coeff_add, Polynomial.coeff_ofNat_zero, Polynomial.coeff_ofNat_succ,
    Polynomial.coeff_mul_X_pow']
  norm_num

lemma A2Q_2 : A2Q 2 = 31861775 / 6 := by
  unfold A2Q
  rw [Qint2_two]
  have hIcc : Finset.Icc 2 (2 * 2 + 1) = {2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_pair (by decide : (4 : ℕ) ≠ 5),
    cCoeff_2_2, cCoeff_2_3, cCoeff_2_4, cCoeff_2_5,
    Polynomial.coeff_add, Polynomial.coeff_ofNat_zero, Polynomial.coeff_ofNat_succ,
    Polynomial.coeff_mul_X_pow']
  norm_num

def Wdet (n : ℕ) : ℝ :=
  (BInt n : ℝ) * ((A1Q (n + 1) : ℝ) * (A2Q (n + 2) : ℝ) - (A2Q (n + 1) : ℝ) * (A1Q (n + 2) : ℝ)) -
  (A1Q n : ℝ) * ((BInt (n + 1) : ℝ) * (A2Q (n + 2) : ℝ) - (A2Q (n + 1) : ℝ) * (BInt (n + 2) : ℝ)) +
  (A2Q n : ℝ) * ((BInt (n + 1) : ℝ) * (A1Q (n + 2) : ℝ) - (A1Q (n + 1) : ℝ) * (BInt (n + 2) : ℝ))

lemma Wdet_zero : Wdet 0 = -16485 / 8 := by
  unfold Wdet
  rw [BInt_0, A1Q_0, A2Q_0, BInt_1, A1Q_1, A2Q_1, BInt_2, A1Q_2, A2Q_2]
  norm_num

lemma Wdet_step (n : ℕ) : c3 n * Wdet (n + 1) = -c0 n * Wdet n := by
  unfold Wdet
  have hB := B_recurrence n
  have hA1 := A1_recurrence n
  have hA2 := A2_recurrence n
  linear_combination
    ((A1Q (n + 1) : ℝ) * (A2Q (n + 2) : ℝ) - (A2Q (n + 1) : ℝ) * (A1Q (n + 2) : ℝ)) * hB +
    ((A2Q (n + 1) : ℝ) * (BInt (n + 2) : ℝ) - (BInt (n + 1) : ℝ) * (A2Q (n + 2) : ℝ)) * hA1 +
    ((BInt (n + 1) : ℝ) * (A1Q (n + 2) : ℝ) - (A1Q (n + 1) : ℝ) * (BInt (n + 2) : ℝ)) * hA2

lemma Wdet_ne_zero (n : ℕ) : Wdet n ≠ 0 := by
  induction n with
  | zero => rw [Wdet_zero]; norm_num
  | succ k ih =>
    intro h0
    have hstep := Wdet_step k
    rw [h0, mul_zero] at hstep
    have hc0 : -c0 k ≠ 0 := neg_ne_zero.mpr (ne_of_gt (c0_pos k))
    exact ih ((mul_eq_zero.mp hstep.symm).resolve_left hc0)

lemma exists_nonzero_lincomb (n : ℕ) {u v : ℝ} (hu : u ≠ 0) :
    ∃ m ∈ ({n, n + 1, n + 2} : Finset ℕ), u * (A1Q m : ℝ) + v * (A2Q m : ℝ) ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : u * (A1Q n : ℝ) + v * (A2Q n : ℝ) = 0 := h n (by simp)
  have h1 : u * (A1Q (n + 1) : ℝ) + v * (A2Q (n + 1) : ℝ) = 0 := h (n + 1) (by simp)
  have h2 : u * (A1Q (n + 2) : ℝ) + v * (A2Q (n + 2) : ℝ) = 0 := h (n + 2) (by simp)
  have ha0 : (A1Q n : ℝ) = -(v / u) * (A2Q n : ℝ) := by field_simp; linarith
  have ha1 : (A1Q (n + 1) : ℝ) = -(v / u) * (A2Q (n + 1) : ℝ) := by field_simp; linarith
  have ha2 : (A1Q (n + 2) : ℝ) = -(v / u) * (A2Q (n + 2) : ℝ) := by field_simp; linarith
  have hW0 : Wdet n = 0 := by
    unfold Wdet
    rw [ha0, ha1, ha2]
    ring
  exact Wdet_ne_zero n hW0

/-! ### Part 5a: Growth bound `|BInt n| ≤ 8105^n` and AM-GM decay bounds `|E1 n|, |E2 n| ≤ (1/180)^n` -/

def c1Abs (m : ℕ) : ℝ :=
  161586 + 100675 * (m : ℝ) + 146447 * (m : ℝ) ^ 2 + 168746 * (m : ℝ) ^ 3 +
    59388 * (m : ℝ) ^ 4 + 7056 * (m : ℝ) ^ 5

lemma abs_c1_le (m : ℕ) : |c1 m| ≤ c1Abs m := by
  rw [abs_le]
  constructor
  · have h : c1Abs m + c1 m =
        292894 * (m : ℝ) ^ 2 + 337492 * (m : ℝ) ^ 3 + 118776 * (m : ℝ) ^ 4 + 14112 * (m : ℝ) ^ 5 := by
      unfold c1Abs c1; ring
    have hnn : 0 ≤ c1Abs m + c1 m := by rw [h]; positivity
    linarith
  · have h : c1Abs m - c1 m = 323172 + 201350 * (m : ℝ) := by
      unfold c1Abs c1; ring
    have hnn : 0 ≤ c1Abs m - c1 m := by rw [h]; positivity
    linarith

lemma c2_neg (m : ℕ) : c2 m < 0 := by
  have h : -c2 m = 749465280 + 2806058754 * (m : ℝ) + 3743005469 * (m : ℝ) ^ 2 +
      2318238187 * (m : ℝ) ^ 3 + 679650090 * (m : ℝ) ^ 4 + 76222440 * (m : ℝ) ^ 5 := by
    unfold c2; ring
  have hpos : 0 < -c2 m := by rw [h]; positivity
  linarith

lemma recurrence_margin_le (m : ℕ) :
    (-c2 m) * (8105 : ℝ) ^ 2 + c1Abs m * (8105 : ℝ) + c0 m ≤ c3 m * (8105 : ℝ) ^ 3 := by
  have h : c3 m * (8105 : ℝ) ^ 3 - ((-c2 m) * (8105 : ℝ) ^ 2 + c1Abs m * (8105 : ℝ) + c0 m) =
      10952263887158196 + 36110554407547122 * (m : ℝ) + 38576177648587026 * (m : ℝ) ^ 2 +
      16691713186106426 * (m : ℝ) ^ 3 + 2521751184722700 * (m : ℝ) ^ 4 +
      1931258944944 * (m : ℝ) ^ 5 := by
    unfold c0 c1Abs c2 c3; ring
  have hnn : 0 ≤ c3 m * (8105 : ℝ) ^ 3 - ((-c2 m) * (8105 : ℝ) ^ 2 + c1Abs m * (8105 : ℝ) + c0 m) := by
    rw [h]; positivity
  linarith

lemma abs_BInt_le : ∀ n : ℕ, |(BInt n : ℝ)| ≤ (8105 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [BInt_0]; norm_num
    | 1 => rw [BInt_1]; norm_num
    | 2 => rw [BInt_2]; norm_num
    | m + 3 =>
      have hrec : c3 m * (BInt (m + 3) : ℝ) =
          (-c2 m) * (BInt (m + 2) : ℝ) + (-c1 m) * (BInt (m + 1) : ℝ) + (-c0 m) * (BInt m : ℝ) := by
        linarith [B_recurrence m]
      have hc3 : 0 < c3 m := c3_pos m
      have hc2 : 0 < -c2 m := by linarith [c2_neg m]
      have hc0 : 0 < c0 m := c0_pos m
      have hB2 := ih (m + 2) (by omega)
      have hB1 := ih (m + 1) (by omega)
      have hB0 := ih m (by omega)
      have hmul : c3 m * |(BInt (m + 3) : ℝ)| ≤ c3 m * (8105 : ℝ) ^ (m + 3) := by
        calc c3 m * |(BInt (m + 3) : ℝ)|
            = |c3 m * (BInt (m + 3) : ℝ)| := by rw [abs_mul, abs_of_pos hc3]
          _ = |(-c2 m) * (BInt (m + 2) : ℝ) + (-c1 m) * (BInt (m + 1) : ℝ) +
                (-c0 m) * (BInt m : ℝ)| := by rw [hrec]
          _ ≤ |(-c2 m) * (BInt (m + 2) : ℝ) + (-c1 m) * (BInt (m + 1) : ℝ)| +
                |(-c0 m) * (BInt m : ℝ)| := abs_add_le _ _
          _ ≤ |(-c2 m) * (BInt (m + 2) : ℝ)| + |(-c1 m) * (BInt (m + 1) : ℝ)| +
                |(-c0 m) * (BInt m : ℝ)| := by linarith [abs_add_le ((-c2 m) * (BInt (m + 2) : ℝ)) ((-c1 m) * (BInt (m + 1) : ℝ))]
          _ = (-c2 m) * |(BInt (m + 2) : ℝ)| + |c1 m| * |(BInt (m + 1) : ℝ)| +
                c0 m * |(BInt m : ℝ)| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc2, abs_neg, abs_neg, abs_of_pos hc0]
          _ ≤ (-c2 m) * (8105 : ℝ) ^ (m + 2) + c1Abs m * (8105 : ℝ) ^ (m + 1) +
                c0 m * (8105 : ℝ) ^ m := by
                have t1 : (-c2 m) * |(BInt (m + 2) : ℝ)| ≤ (-c2 m) * (8105 : ℝ) ^ (m + 2) :=
                  mul_le_mul_of_nonneg_left hB2 (le_of_lt hc2)
                have t2 : |c1 m| * |(BInt (m + 1) : ℝ)| ≤ c1Abs m * (8105 : ℝ) ^ (m + 1) :=
                  mul_le_mul (abs_c1_le m) hB1 (abs_nonneg _) (le_trans (abs_nonneg _) (abs_c1_le m))
                have t3 : c0 m * |(BInt m : ℝ)| ≤ c0 m * (8105 : ℝ) ^ m :=
                  mul_le_mul_of_nonneg_left hB0 (le_of_lt hc0)
                linarith
          _ = ((-c2 m) * (8105 : ℝ) ^ 2 + c1Abs m * (8105 : ℝ) + c0 m) * (8105 : ℝ) ^ m := by
                ring
          _ ≤ (c3 m * (8105 : ℝ) ^ 3) * (8105 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right (recurrence_margin_le m) (by positivity)
          _ = c3 m * (8105 : ℝ) ^ (m + 3) := by ring
      exact le_of_mul_le_mul_left hmul hc3

lemma abs_Qw_div_w_sq_le {w : ℝ} (hw1 : -1 / 4 ≤ w) (hw2 : w ≤ -6 / 25) :
    |QwFn w / w ^ 2| ≤ 1 / 180 := by
  set s : ℝ := 1 + 4 * w
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 / 25 := by dsimp [s]; linarith
  have h16w : 16 * w ^ 2 = (1 - s) ^ 2 := by dsimp [s]; ring
  have h16Q : 16 * QwFn w = s * (49 * s - 1) * (25 * s - 1) := by unfold QwFn; dsimp [s]; ring
  have h1ms_sq : (576 / 625 : ℝ) ≤ (1 - s) ^ 2 := by nlinarith
  have hnum_le : 180 * |s * (49 * s - 1) * (25 * s - 1)| ≤ (1 - s) ^ 2 := by
    by_cases h49 : 49 * s ≤ 1
    · have hnn : 0 ≤ s * (49 * s - 1) * (25 * s - 1) := by
        have : s * (49 * s - 1) * (25 * s - 1) = s * (1 - 49 * s) * (1 - 25 * s) := by ring
        rw [this]; exact mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
      rw [abs_of_nonneg hnn]
      have hprod : s * (1 - 49 * s) ≤ 1 / 196 := by nlinarith [sq_nonneg (1 - 98 * s)]
      have hnn1 : 0 ≤ s * (1 - 49 * s) := by nlinarith
      have hle2 : s * (1 - 49 * s) * (1 - 25 * s) ≤ 1 / 196 := by nlinarith
      nlinarith
    · push Not at h49
      have hnp : s * (49 * s - 1) * (25 * s - 1) ≤ 0 := by
        have : s * (49 * s - 1) * (25 * s - 1) = -(s * (49 * s - 1) * (1 - 25 * s)) := by ring
        rw [this]; exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith))
      rw [abs_of_nonpos hnp]
      have hprod : (49 * s - 1) * (1 - 25 * s) ≤ 144 / 1225 := by
        nlinarith [sq_nonneg (49 * (1 - 25 * s) - 25 * (49 * s - 1))]
      have hnn1 : 0 ≤ (49 * s - 1) * (1 - 25 * s) := by nlinarith
      have hle2 : s * (49 * s - 1) * (1 - 25 * s) ≤ (1 / 25) * (144 / 1225) := by nlinarith
      have hneg_eq : -(s * (49 * s - 1) * (25 * s - 1)) = s * (49 * s - 1) * (1 - 25 * s) := by ring
      rw [hneg_eq]
      nlinarith
  have hw_pos : 0 < w ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
  have h16abs : 16 * |QwFn w| = |s * (49 * s - 1) * (25 * s - 1)| := by
    rw [← h16Q, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  nlinarith

lemma abs_FFn_le (n : ℕ) {τ : ℝ} (h1 : -1 / 2 ≤ τ) (h2 : τ ≤ -2 / 5) :
    |FFn n τ| ≤ (25 / 6 : ℝ) * (1 / 180 : ℝ) ^ n := by
  have hw1 : -1 / 4 ≤ wFn τ := by
    unfold wFn; nlinarith [sq_nonneg (τ + 1 / 2)]
  have hw2 : wFn τ ≤ -6 / 25 := by
    unfold wFn; nlinarith
  have hw_neg : wFn τ < 0 := by linarith
  have hw_ne : wFn τ ≠ 0 := ne_of_lt hw_neg
  have hsplit : FFn n τ = (QwFn (wFn τ) / (wFn τ) ^ 2) ^ n / wFn τ := by
    unfold FFn
    rw [div_pow, ← pow_mul, pow_succ (wFn τ) (2 * n), mul_comm 2 n, div_div]
  rw [hsplit, abs_div, abs_pow]
  have hbase : |QwFn (wFn τ) / (wFn τ) ^ 2| ^ n ≤ (1 / 180 : ℝ) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_Qw_div_w_sq_le hw1 hw2) n
  have hinv : 1 / |wFn τ| ≤ 25 / 6 := by
    rw [abs_of_neg hw_neg, div_le_iff₀ (by linarith : 0 < -wFn τ)]
    linarith
  rw [div_eq_mul_inv, ← one_div]
  calc |QwFn (wFn τ) / (wFn τ) ^ 2| ^ n * (1 / |wFn τ|)
      ≤ (1 / 180 : ℝ) ^ n * (25 / 6) :=
        mul_le_mul hbase hinv (by positivity) (by positivity)
    _ = (25 / 6 : ℝ) * (1 / 180 : ℝ) ^ n := by ring

lemma abs_E1_le (n : ℕ) : |E1 n| ≤ (1 / 180 : ℝ) ^ n := by
  unfold E1
  have hle : ‖∫ τ in (-1 / 2 : ℝ)..(-3 / 7 : ℝ), FFn n τ‖ ≤
      ((25 / 6 : ℝ) * (1 / 180 : ℝ) ^ n) * |-3 / 7 - (-1 / 2 : ℝ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro τ hτ
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ -3 / 7)] at hτ
    rw [Real.norm_eq_abs]
    exact abs_FFn_le n (le_of_lt hτ.1) (by linarith [hτ.2])
  rw [Real.norm_eq_abs] at hle
  have hlen : |-3 / 7 - (-1 / 2 : ℝ)| = 1 / 14 := by norm_num
  rw [hlen] at hle
  have hpow : 0 ≤ (1 / 180 : ℝ) ^ n := by positivity
  nlinarith

lemma abs_E2_le (n : ℕ) : |E2 n| ≤ (1 / 180 : ℝ) ^ n := by
  unfold E2
  have hle : ‖∫ τ in (-1 / 2 : ℝ)..(-2 / 5 : ℝ), FFn n τ‖ ≤
      ((25 / 6 : ℝ) * (1 / 180 : ℝ) ^ n) * |-2 / 5 - (-1 / 2 : ℝ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro τ hτ
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ -2 / 5)] at hτ
    rw [Real.norm_eq_abs]
    exact abs_FFn_le n (le_of_lt hτ.1) hτ.2
  rw [Real.norm_eq_abs] at hle
  have hlen : |-2 / 5 - (-1 / 2 : ℝ)| = 1 / 10 := by norm_num
  rw [hlen] at hle
  have hpow : 0 ≤ (1 / 180 : ℝ) ^ n := by positivity
  nlinarith

/-! ### Part 5b: Final effective linear form bound `main_bound` -/

lemma main_bound (K N : ℕ) (hK : 2 ≤ K) (h32 : 3 ^ K < 2 ^ N) :
    (1 : ℝ) / ((2 : ℝ) ^ 100 * (K : ℝ) ^ 20) ≤
      (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hLam_pos : 0 < (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ N := by exact_mod_cast h32
    have hlog := Real.log_lt_log (by positivity) h32R
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hK_lt_N : K < N := by
    by_contra h
    push Not at h
    have h1 : 2 ^ N ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) h
    have h2 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  by_cases h2K : 2 * K ≤ N
  · -- Trivial regime N >= 2K
    have hN2K : (2 * (K : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h2K
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog43_id : 2 * Real.log 2 - Real.log 3 = Real.log (4 / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hlog43_lb : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      norm_num at h
      exact h
    have hLam_lb : (1 / 2 : ℝ) ≤ (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      calc (1 / 2 : ℝ) = 2 * (1 / 4) := by norm_num
        _ ≤ (K : ℝ) * Real.log (4 / 3) := by nlinarith
        _ = (2 * (K : ℝ)) * Real.log 2 - (K : ℝ) * Real.log 3 := by rw [← hlog43_id]; ring
        _ ≤ (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by nlinarith
    have hden_ge : (2 : ℝ) ≤ (2 : ℝ) ^ 100 * (K : ℝ) ^ 20 := by
      have hK20 : (1 : ℝ) ≤ (K : ℝ) ^ 20 := one_le_pow₀ hK1
      have h2100 : (2 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
      nlinarith
    have hinv_le : (1 : ℝ) / ((2 : ℝ) ^ 100 * (K : ℝ) ^ 20) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans hinv_le hLam_lb
  · -- Main regime K < N < 2K via Salikhov (a = 2) Type II linear forms
    push Not at h2K
    set u : ℤ := (K : ℤ) - (N : ℤ)
    set v : ℤ := 2 * (K : ℤ) - (N : ℤ)
    have hu_neg : (u : ℝ) < 0 := by
      have : (K : ℝ) < (N : ℝ) := by exact_mod_cast hK_lt_N
      dsimp only [u]; push_cast; linarith
    have hv_pos : 0 < (v : ℝ) := by
      have : (N : ℝ) < 2 * (K : ℝ) := by exact_mod_cast h2K
      dsimp only [v]; push_cast; linarith
    have hu_ne : (u : ℝ) ≠ 0 := ne_of_lt hu_neg
    have huv_abs : |(u : ℝ)| + |(v : ℝ)| = (K : ℝ) := by
      rw [abs_of_neg hu_neg, abs_of_pos hv_pos]
      dsimp only [u, v]; push_cast; ring
    have hLam_eq : (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
        (u : ℝ) * Real.log (3 / 4) + (v : ℝ) * Real.log (2 / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      dsimp only [u, v]; push_cast; ring
    -- Pick minimal n >= 1 with (45/8)^n >= 2*K
    classical
    have hex : ∃ n : ℕ, 2 * (K : ℝ) ≤ (45 / 8 : ℝ) ^ n := by
      refine ⟨2 * K, ?_⟩
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 37 / 8) (2 * K)
      rw [show (1 + 37 / 8 : ℝ) = 45 / 8 by norm_num] at hbern
      push_cast at hbern
      linarith
    set n : ℕ := Nat.find hex
    have hn_ge : 2 * (K : ℝ) ≤ (45 / 8 : ℝ) ^ n := Nat.find_spec hex
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, pow_zero] at hn_ge
      linarith
    have hn_prev : (45 / 8 : ℝ) ^ (n - 1) < 2 * (K : ℝ) := by
      have hmin := Nat.find_min hex (by omega : n - 1 < n)
      push Not at hmin
      exact hmin
    -- Choose m in {n, n+1, n+2} with u * A1Q m + v * A2Q m != 0
    obtain ⟨m, hm_mem, hm_ne⟩ := exists_nonzero_lincomb n (u := (u : ℝ)) (v := (v : ℝ)) hu_ne
    have hm_bounds : n ≤ m ∧ m ≤ n + 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
      omega
    obtain ⟨p1, hp1⟩ := D_mul_A1Q_int m
    obtain ⟨p2, hp2⟩ := D_mul_A2Q_int m
    set z : ℤ := u * p1 + v * p2
    have hp1R : (D m : ℝ) * (A1Q m : ℝ) = (p1 : ℝ) := by
      have h := congrArg (Rat.cast : ℚ → ℝ) hp1
      simpa using h
    have hp2R : (D m : ℝ) * (A2Q m : ℝ) = (p2 : ℝ) := by
      have h := congrArg (Rat.cast : ℚ → ℝ) hp2
      simpa using h
    have hz_eq : (z : ℝ) = (D m : ℝ) * ((u : ℝ) * (A1Q m : ℝ) + (v : ℝ) * (A2Q m : ℝ)) := by
      dsimp only [z]; push_cast
      linear_combination -(u : ℝ) * hp1R - (v : ℝ) * hp2R
    have hD_posR : (0 : ℝ) < (D m : ℝ) := by exact_mod_cast D_pos m
    have hz_neR : (z : ℝ) ≠ 0 := by
      rw [hz_eq]
      exact mul_ne_zero (ne_of_gt hD_posR) hm_ne
    have hz_ne : z ≠ 0 := by exact_mod_cast hz_neR
    have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
      exact_mod_cast h1
    -- Key linear form identity
    have hform : (u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m) =
        (z : ℝ) + (D m : ℝ) * (BInt m : ℝ) * ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
      rw [E1_eq m, E2_eq m, hLam_eq, hz_eq]
      ring
    -- Upper bound on |D m * E_j m| <= (8/45)^n
    have hD_leR : (D m : ℝ) ≤ (32 : ℝ) ^ m := by exact_mod_cast D_le m
    have hE_pow : (32 : ℝ) ^ m * (1 / 180 : ℝ) ^ m = (8 / 45 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have h845_mono : (8 / 45 : ℝ) ^ m ≤ (8 / 45 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_bounds.1
    have hDE1 : |(D m : ℝ) * E1 m| ≤ (8 / 45 : ℝ) ^ n := by
      rw [abs_mul, abs_of_pos hD_posR]
      calc (D m : ℝ) * |E1 m| ≤ (32 : ℝ) ^ m * (1 / 180 : ℝ) ^ m :=
            mul_le_mul hD_leR (abs_E1_le m) (abs_nonneg _) (by positivity)
        _ = (8 / 45 : ℝ) ^ m := hE_pow
        _ ≤ (8 / 45 : ℝ) ^ n := h845_mono
    have hDE2 : |(D m : ℝ) * E2 m| ≤ (8 / 45 : ℝ) ^ n := by
      rw [abs_mul, abs_of_pos hD_posR]
      calc (D m : ℝ) * |E2 m| ≤ (32 : ℝ) ^ m * (1 / 180 : ℝ) ^ m :=
            mul_le_mul hD_leR (abs_E2_le m) (abs_nonneg _) (by positivity)
        _ = (8 / 45 : ℝ) ^ m := hE_pow
        _ ≤ (8 / 45 : ℝ) ^ n := h845_mono
    have herr_le : |(u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m)| ≤ 1 / 2 := by
      have h1 : |(u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m)| ≤
          |(u : ℝ)| * |(D m : ℝ) * E1 m| + |(v : ℝ)| * |(D m : ℝ) * E2 m| := by
        calc |(u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m)|
            ≤ |(u : ℝ) * ((D m : ℝ) * E1 m)| + |(v : ℝ) * ((D m : ℝ) * E2 m)| := abs_add_le _ _
          _ = |(u : ℝ)| * |(D m : ℝ) * E1 m| + |(v : ℝ)| * |(D m : ℝ) * E2 m| := by
                rw [abs_mul (u : ℝ), abs_mul (v : ℝ)]
      have h2 : |(u : ℝ)| * |(D m : ℝ) * E1 m| + |(v : ℝ)| * |(D m : ℝ) * E2 m| ≤
          (K : ℝ) * (8 / 45 : ℝ) ^ n := by
        have t1 := mul_le_mul_of_nonneg_left hDE1 (abs_nonneg (u : ℝ))
        have t2 := mul_le_mul_of_nonneg_left hDE2 (abs_nonneg (v : ℝ))
        calc |(u : ℝ)| * |(D m : ℝ) * E1 m| + |(v : ℝ)| * |(D m : ℝ) * E2 m|
            ≤ |(u : ℝ)| * (8 / 45 : ℝ) ^ n + |(v : ℝ)| * (8 / 45 : ℝ) ^ n := by linarith
          _ = (|(u : ℝ)| + |(v : ℝ)|) * (8 / 45 : ℝ) ^ n := by ring
          _ = (K : ℝ) * (8 / 45 : ℝ) ^ n := by rw [huv_abs]
      have hinv_eq : (8 / 45 : ℝ) ^ n = ((45 / 8 : ℝ) ^ n)⁻¹ := by
        rw [← inv_pow]; norm_num
      have h3 : (K : ℝ) * (8 / 45 : ℝ) ^ n ≤ 1 / 2 := by
        rw [hinv_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      exact le_trans h1 (le_trans h2 h3)
    -- Triangle inequality gives 1/2 <= |D m * BInt m| * Lambda
    have hhalf_le : (1 / 2 : ℝ) ≤
        |(D m : ℝ) * (BInt m : ℝ)| * ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
      have hz_split : (z : ℝ) = ((u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m)) +
          (-((D m : ℝ) * (BInt m : ℝ) * ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3))) := by
        linarith [hform]
      have htri : |(z : ℝ)| ≤
          |(u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m)| +
          |(D m : ℝ) * (BInt m : ℝ)| * ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
        calc |(z : ℝ)|
            ≤ |(u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m)| +
              |-((D m : ℝ) * (BInt m : ℝ) * ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3))| := by
                rw [hz_split]; exact abs_add_le _ _
          _ = |(u : ℝ) * ((D m : ℝ) * E1 m) + (v : ℝ) * ((D m : ℝ) * E2 m)| +
              |(D m : ℝ) * (BInt m : ℝ)| * ((N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
                rw [abs_neg, abs_mul, abs_of_pos hLam_pos]
      linarith
    -- Upper bound 2 * |D m * BInt m| <= 2^100 * K^20
    have hDB_le : 2 * |(D m : ℝ) * (BInt m : ℝ)| ≤ (2 : ℝ) ^ 100 * (K : ℝ) ^ 20 := by
      have h1 : |(D m : ℝ) * (BInt m : ℝ)| ≤ (259360 : ℝ) ^ (n + 2) := by
        rw [abs_mul, abs_of_pos hD_posR]
        calc (D m : ℝ) * |(BInt m : ℝ)|
            ≤ (32 : ℝ) ^ m * (8105 : ℝ) ^ m :=
              mul_le_mul hD_leR (abs_BInt_le m) (abs_nonneg _) (by positivity)
          _ = (259360 : ℝ) ^ m := by rw [← mul_pow]; norm_num
          _ ≤ (259360 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) hm_bounds.2
      have hsplit_exp : n + 2 = 3 + (n - 1) := by omega
      have hbase_le : (259360 : ℝ) ≤ (45 / 8 : ℝ) ^ 8 := by norm_num
      have h2 : (259360 : ℝ) ^ (n - 1) ≤ 256 * (K : ℝ) ^ 8 := by
        calc (259360 : ℝ) ^ (n - 1)
            ≤ ((45 / 8 : ℝ) ^ 8) ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hbase_le (n - 1)
          _ = ((45 / 8 : ℝ) ^ (n - 1)) ^ 8 := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (2 * (K : ℝ)) ^ 8 := pow_le_pow_left₀ (by positivity) (le_of_lt hn_prev) 8
          _ = 256 * (K : ℝ) ^ 8 := by ring
      have hconst : 512 * (259360 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 100 := by norm_num
      have hKpow : (K : ℝ) ^ 8 ≤ (K : ℝ) ^ 20 := pow_le_pow_right₀ hK1 (by omega)
      calc 2 * |(D m : ℝ) * (BInt m : ℝ)|
          ≤ 2 * (259360 : ℝ) ^ (n + 2) := by linarith
        _ = 2 * ((259360 : ℝ) ^ 3 * (259360 : ℝ) ^ (n - 1)) := by rw [hsplit_exp, pow_add]
        _ ≤ 2 * ((259360 : ℝ) ^ 3 * (256 * (K : ℝ) ^ 8)) := by
              have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (259360 : ℝ) ^ 3)
              linarith
        _ = (512 * (259360 : ℝ) ^ 3) * (K : ℝ) ^ 8 := by ring
        _ ≤ (2 : ℝ) ^ 100 * (K : ℝ) ^ 20 :=
              mul_le_mul hconst hKpow (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end

end SalikhovLog23

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3.H1 :=
  SalikhovLog23.main_bound
