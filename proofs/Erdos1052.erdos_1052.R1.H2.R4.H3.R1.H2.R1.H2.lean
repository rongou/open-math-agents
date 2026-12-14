import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
For each odd prime d we prove finiteness for x^d + 1 = c y^d.
The auxiliary integral has kernel
  ((x^d+1 - x^d u^d) (1 - u^(-d)))^n.
At t = (1 + 1/x^d)^(1/d) its integral from 1 to t is a small
positive linear form in t. Clearing denominators only costs the
lcm up to dn+1. A second large solution gives an approximation
to t too accurate for these linear forms.
-/

namespace SmoothOddPowers
open Finset Real
noncomputable section

private def kernel (d n : ℕ) (s u : ℝ) :=
  (s + 1 - s * u ^ d)^n * (1 - (u ^ d)⁻¹)^n

private def idx (d i j : ℕ) : ℤ := (↑(d*i) : ℤ) - ↑(d*j)

private def coeff (n i j : ℕ) : ℤ :=
  (-1)^i * n.choose i * ((-1)^j * n.choose j : ℤ)

private lemma expand (d n : ℕ) (s u : ℝ) (hu : 0 < u) :
    kernel d n s u =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        (coeff n i j : ℝ) * s^i * (s+1)^(n-i) * u ^ idx d i j := by
  unfold kernel
  rw [sub_eq_neg_add, sub_eq_neg_add (1 : ℝ), add_pow, add_pow, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  unfold coeff idx
  rw [zpow_sub₀ hu.ne', zpow_natCast, zpow_natCast, pow_mul, pow_mul]
  push_cast
  rw [neg_eq_neg_one_mul (s * u ^ d), neg_eq_neg_one_mul ((u ^ d)⁻¹)]
  simp only [mul_pow, one_pow, inv_pow, div_eq_mul_inv]
  ring

private lemma den (d n i j : ℕ) (hd : 3 ≤ d) (hi : i ≤ n) (hj : j ≤ n) :
    ∃ w : ℤ, (w : ℝ) * ((idx d i j : ℝ) + 1) = (Nat.lcmUpto (d*n+1) : ℝ) ∧
      |(w : ℝ)| ≤ (Nat.lcmUpto (d*n+1) : ℝ) := by
  let m := idx d i j + 1
  have nz : m ≠ 0 := by
    dsimp [m, idx]
    rcases le_or_gt j i with h|h
    · have := Nat.mul_le_mul_left d h
      omega
    · have := Nat.mul_le_mul_left d (show i+1 ≤ j by omega)
      rw [Nat.mul_add, mul_one] at this
      omega
  have le : m.natAbs ≤ d*n+1 := by
    have := Nat.mul_le_mul_left d hi
    have := Nat.mul_le_mul_left d hj
    dsimp [m, idx]
    omega
  have dvd : m.natAbs ∣ Nat.lcmUpto (d*n+1) :=
    Finset.dvd_lcm (f := id) (b := m.natAbs) (mem_Icc.mpr ⟨Int.natAbs_pos.mpr nz, le⟩)
  have dd : m ∣ (Nat.lcmUpto (d*n+1) : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using dvd
  obtain ⟨w,hw⟩ := dd
  refine ⟨w, ?_, ?_⟩
  · have h := congrArg (Int.cast : ℤ → ℝ) hw
    dsimp [m] at h
    push_cast at h
    rw [h, mul_comm]
  · have h := congrArg Int.natAbs hw
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    have l : w.natAbs ≤ Nat.lcmUpto (d*n+1) := by
      rw [h]
      exact Nat.le_mul_of_pos_left _ (by omega)
    simpa using (show (w.natAbs : ℝ) ≤ (Nat.lcmUpto (d*n+1) : ℝ) by exact_mod_cast l)

private lemma cost (d n : ℕ) (hn : 1 ≤ n) :
    (Nat.lcmUpto (d*n+1) : ℝ) ≤ (exp ((log 4 + 4) * (d+1))) ^ n := by
  have h := Chebyshev.psi_le_const_mul_self (x := ((d*n+1 : ℕ) : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by exact_mod_cast Nat.lcmUpto_pos _)]
  refine h.trans ?_
  push_cast
  have h' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ log 4 + 4 by positivity)]

open MeasureTheory

set_option maxHeartbeats 1200000 in
private lemma linearForm {d n S : ℕ} (hd : 3 ≤ d) (hS : 1 ≤ S)
    {t : ℝ} (ht : 1 ≤ t) (he : (S : ℝ) * t^d = S + 1) :
    let L := (Nat.lcmUpto (d*n+1) : ℝ)
    ∃ a b : ℤ, L * (∫ u in (1 : ℝ)..t, kernel d n S u) = (a : ℝ)*t - b ∧
      |(a : ℝ)| ≤ L * (4 * ((S : ℝ)+1))^n := by
  intro L
  let W := range (n+1)
  have aux : ∀ i ∈ W, ∀ j ∈ W, ∃ w : ℤ,
      (w : ℝ) * ((idx d i j : ℝ) + 1) = L ∧ |(w : ℝ)| ≤ L :=
    fun i hi j hj => den d n i j hd (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))
  choose! w hw hb using aux
  let c := fun i j => w i j * coeff n i j
  let A := fun i j => c i j * (S:ℤ)^j * ((S:ℤ)+1)^(n-j)
  let B := fun i j => c i j * (S:ℤ)^i * ((S:ℤ)+1)^(n-i)
  refine ⟨∑ i ∈ W, ∑ j ∈ W, A i j, ∑ i ∈ W, ∑ j ∈ W, B i j, ?_, ?_⟩
  · let F := fun i j (u : ℝ) =>
      (coeff n i j : ℝ) * S^i * ((S:ℝ)+1)^(n-i) * u ^ idx d i j
    have hp : ∀ u ∈ Set.uIcc (1:ℝ) t, 0 < u := by
      rw [Set.uIcc_of_le ht]
      exact fun u hu => lt_of_lt_of_le zero_lt_one hu.1
    have hi : ∀ i j, IntervalIntegrable (F i j) volume 1 t := by
      intro i j
      apply ContinuousOn.intervalIntegrable
      exact continuousOn_const.mul (continuousOn_id.zpow₀ _ (fun x hx => Or.inl (hp x hx).ne'))
    have hh : (∫ u in (1:ℝ)..t, kernel d n S u) =
        ∑ i ∈ W, ∑ j ∈ W, ∫ u in (1:ℝ)..t, F i j u := by
      rw [intervalIntegral.integral_congr (g := fun u => ∑ i ∈ W, ∑ j ∈ W, F i j u)
        (fun u hu => expand d n S u (hp u hu))]
      rw [intervalIntegral.integral_finsetSum]
      · exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ => hi i j
      · intro i _
        rw [show (fun u => ∑ j ∈ W, F i j u) = ∑ j ∈ W, F i j from by ext; simp]
        exact IntervalIntegrable.sum W (fun j _ => hi i j)
    rw [hh]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i hi' => sum_congr rfl fun j hj' => ?_
    have hL : 0 < L := by dsimp [L]; exact_mod_cast Nat.lcmUpto_pos (d*n+1)
    have hden := hw i hi' j hj'
    have nz : (idx d i j : ℝ) + 1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hden
      linarith
    have ht0 : t ≠ 0 := by linarith
    have auxpow (k : ℕ) (hk : k ∈ W) :
        (S:ℝ)^k * ((S:ℝ)+1)^(n-k) * t^(d*k) = ((S:ℝ)+1)^n := by
      have kl : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [pow_mul, mul_right_comm, ← mul_pow, he, ← pow_add, Nat.add_sub_of_le kl]
    have key : (S:ℝ)^i * ((S:ℝ)+1)^(n-i) * t^(idx d i j+1) =
        (S:ℝ)^j * ((S:ℝ)+1)^(n-j) * t := by
      rw [zpow_add₀ ht0, zpow_one, idx, zpow_sub₀ ht0, zpow_natCast, zpow_natCast,
        ← mul_assoc, ← mul_div_assoc, auxpow i hi', ← auxpow j hj', mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
    unfold F
    rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by
        intro h
        apply nz
        rw [h]
        norm_num, fun h => (lt_irrefl 0 (hp 0 h))⟩), one_zpow, ← hden]
    unfold A B c
    push_cast
    field_simp
    linear_combination (w i j : ℝ) * (coeff n i j : ℝ) * key
  · have hL : 0 < L := by dsimp [L]; exact_mod_cast Nat.lcmUpto_pos (d*n+1)
    have hsum : ∑ i ∈ W, (n.choose i : ℝ) = 2^n := by
      exact_mod_cast Nat.sum_range_choose n
    push_cast
    calc
      _ ≤ ∑ i ∈ W, ∑ j ∈ W, |(A i j : ℝ)| :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs ..)
      _ ≤ ∑ i ∈ W, ∑ j ∈ W, (n.choose i : ℝ) *
          (n.choose j * (L * ((S:ℝ)+1)^n)) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        unfold A c coeff
        push_cast
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
          abs_of_pos (show (0:ℝ) < S+1 by positivity)]
        calc
          _ ≤ L * ((n.choose i : ℝ) * n.choose j) * ((S:ℝ)+1)^j * ((S:ℝ)+1)^(n-j) := by
            gcongr
            · exact hb i hi j hj
            · linarith
          _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj']; ring
      _ = _ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum]
        rw [mul_pow, show (4:ℝ) = 2*2 by norm_num, mul_pow]
        ring

private lemma increment (d : ℕ) {u : ℝ} (h : 1 ≤ u) (h' : u ≤ 2) :
    u^d - 1 ≤ 3^d * (u - 1) := by
  induction d with
  | zero => simp; linarith
  | succ d ih =>
    have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ u by linarith)
    have hl : (1 : ℝ) ≤ 3^d := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ 3^d * (u-1) by
      exact mul_nonneg (by positivity) (by linarith)), mul_le_mul_of_nonneg_right hl
        (show 0 ≤ u-1 by linarith)]

set_option maxHeartbeats 1000000 in
private lemma bounds {s t C : ℝ} {d : ℕ} (n : ℕ) (hd : 3 ≤ d)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (he : s * t^d = s+1) (hc : 4 * 3^d ≤ C) :
    let δ := 1 / (C*s)
    δ * (δ/4)^n ≤ (∫ u in (1:ℝ)..t, kernel d n s u) ∧
    (∫ u in (1:ℝ)..t, kernel d n s u) ≤ (1/s)^n := by
  intro δ
  have hc4 : 4 ≤ C := by linarith [show (1:ℝ) ≤ 3^d from one_le_pow₀ (by norm_num)]
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < C := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : C * s * δ = 1 := by unfold δ; field_simp
  have hδ' : 4 * δ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ C*s by nlinarith) hδ.le]
  have pow1 (u : ℝ) (hu : 1 ≤ u) : u ≤ u^d := by
    simpa using pow_le_pow_right₀ hu (show 1 ≤ d by omega)
  have ht2 : t^d ≤ 2 := by nlinarith
  have ht' : t ≤ 2 := (pow1 t ht).trans ht2
  have hupp (u : ℝ) (h : u ∈ Set.Icc (1:ℝ) t) :
      0 ≤ kernel d n s u ∧ kernel d n s u ≤ (1/s)^n := by
    have hl := one_le_pow₀ h.1 (n := d)
    have hu := pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 d
    have hx : 0 ≤ s+1-s*u^d := by nlinarith
    have hy : 0 ≤ 1-(u^d)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hl)
    have hy' : 1-(u^d)⁻¹ ≤ 1/s := by
      rw [le_div_iff₀ hs0]
      have inv : 1-(u^d)⁻¹ ≤ u^d-1 := by
        rw [← one_div, sub_le_comm, le_div_iff₀ (by linarith : 0 < u^d)]
        nlinarith [sq_nonneg (u^d-1)]
      nlinarith [mul_le_mul_of_nonneg_right inv hs0.le]
    unfold kernel
    rw [← mul_pow]
    exact ⟨by positivity, pow_le_pow_left₀ (by positivity) (by
      nlinarith [mul_le_of_le_one_left hy (show s+1-s*u^d ≤ 1 by nlinarith)]) _⟩
  have hint (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (kernel d n s) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have hu : ∀ u ∈ Set.Icc a b, u^d ≠ 0 :=
      fun u h => pow_ne_zero _ (by linarith [h.1])
    unfold kernel
    have hpow : ContinuousOn (fun u : ℝ => u^d) (Set.Icc a b) := continuousOn_id.pow d
    exact ((continuousOn_const.sub (continuousOn_const.mul hpow)).pow n).mul
      ((continuousOn_const.sub (hpow.inv₀ hu)).pow n)
  constructor
  · have hsmall (u : ℝ) (hl : 1 ≤ u) (hu : u ≤ 1+2*δ) :
        s * u^d ≤ s + 1/2 := by
      have hm := increment d hl (by linarith)
      have h1 := mul_le_mul_of_nonneg_left (show u-1 ≤ 2*δ by linarith)
        (show (0 : ℝ) ≤ 3^d by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (hm.trans h1) hs0.le,
        mul_le_mul_of_nonneg_right hc (show 0 ≤ s*δ by positivity)]
    have hright : 1+2*δ ≤ t := by
      by_contra! h
      linarith [hsmall t ht h.le]
    have hmid : 1+δ ≤ 1+2*δ := by linarith
    have hleft : 1 ≤ 1+δ := by linarith
    have hh := intervalIntegral.integral_mono_interval hleft hmid hright
      (μ := volume) (f := kernel d n s)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu => (hupp u ⟨hu.1.le, hu.2⟩).1))
      (hint 1 t le_rfl ht)
    refine le_trans ?_ hh
    have hlow := intervalIntegral.integral_mono_on hmid
      (intervalIntegrable_const (c := (δ/4)^n)) (hint _ _ hleft hmid) (by
        intro u hu
        have hl := hleft.trans hu.1
        have hv := hsmall u hl hu.2
        have ha : 1/2 ≤ s+1-s*u^d := by linarith
        have hb : δ/2 ≤ 1-(u^d)⁻¹ := by
          rw [← one_div, le_sub_comm, div_le_iff₀ (by linarith [pow1 u hl] : 0 < u^d)]
          have h2 : u^d ≤ 2 := by nlinarith
          nlinarith [pow1 u hl, hu.1]
        unfold kernel
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [mul_le_mul ha hb (by positivity) (by linarith)])
    rw [intervalIntegral.integral_const, smul_eq_mul, show 1+2*δ-(1+δ) = δ by ring] at hlow
    exact hlow
  · have hh := intervalIntegral.integral_mono_on ht (hint _ _ le_rfl ht)
      (intervalIntegrable_const (c := (1/s)^n)) (fun u hu => (hupp u hu).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact hh.trans (mul_le_of_le_one_left (by positivity) (by linarith))

/-- At scale z take six times its logarithm to base s^5.
The decay of the linear form beats z, while its lower bound
beats the denominator error after multiplication by z^3. -/
private lemma scales {s D C X : ℝ} (hs : 1 < s) (hd : 0 < D)
    (hc : 0 < C) (hx : 0 < X) (h1 : D^6 < s) (h2 : (32*D*C)^6 < s) :
    ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z → 1 ≤ z → ∃ n : ℕ, 1 ≤ n ∧
      4*X*z * (D^n * (1/s)^n) < 1 ∧
      (D^n * (4*(s+1))^n) * (2/z^3) < (1/(C*s)) * (1/(C*s)/4)^n := by
  have hs0 : 0 < s := by linarith
  have hr : 1 < s^5 := one_lt_pow₀ hs (by decide)
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(4*X*s^5) by positivity)
    (show D^6/s < 1 by rwa [div_lt_one hs0])
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (2*C*s) hs
  refine ⟨(s^5)^(a+b+1), fun z hz hz1 => ?_⟩
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hz1 hr
  have hm0 := (pow_lt_pow_iff_right₀ hr).mp (hz.trans_lt hm')
  have hz0 : 0 < z := by linarith
  refine ⟨6*m, by omega, ?_, ?_⟩
  · have hma := pow_le_pow_of_le_one (show 0 ≤ D^6/s by positivity)
      ((div_lt_one hs0).mpr h1).le (show a ≤ m by omega)
    have hl := (lt_div_iff₀ (by positivity : 0 < 4*X*s^5)).mp (hma.trans_lt ha)
    calc
      _ ≤ 4*X*(s^5)^(m+1) * (D^(6*m) * (1/s)^(6*m)) := by gcongr
      _ = (D^6/s)^m * (4*X*s^5) := by
        rw [pow_succ, pow_mul, pow_mul, div_pow, one_pow, pow_succ s 5, div_pow, mul_pow, div_pow, one_pow]
        field_simp
      _ < _ := hl
  · have hmb := hb.trans_le (pow_le_pow_right₀ hs.le (show b ≤ m by omega))
    have hds : (D * (4*(s+1)) * (4*C*s))^6 ≤ s^14 := by
      calc
        _ ≤ (32*D*C*s^2)^6 := by
          apply pow_le_pow_left₀ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left (show s + 1 ≤ 2*s by linarith)
            (show 0 ≤ 16*D*C*s by positivity)]
        _ ≤ s*s^12 := by rw [mul_pow, ← pow_mul]; gcongr
        _ ≤ s^14 := by rw [← pow_succ']; exact pow_le_pow_right₀ hs.le (by decide)
    have hmain : 2*C*s * (D * (4*(s+1)) * (4*C*s))^(6*m) < z^3 := by
      rw [pow_mul]
      calc
        _ < s^m * (s^14)^m :=
          (mul_lt_mul_of_pos_right hmb (by positivity : 0 < ((D * (4*(s+1)) * (4*C*s))^6)^m)).trans_le
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hds m) (by positivity))
        _ = ((s^5)^m)^3 := by simp only [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ _ := by gcongr
    simp only [mul_pow] at hmain
    simp only [div_pow, one_pow, mul_pow]
    field_simp
    convert hmain using 1
    ring

private lemma noInteger (a b : ℤ) (P Q : ℕ) {t l h : ℝ} (hq : 0 < (Q:ℝ))
    (hl : l ≤ (a:ℝ)*t - b) (hh : (a:ℝ)*t - b ≤ h)
    (herr : |(a:ℝ)| * |t - P/(Q:ℝ)| < l)
    (hs : 2 * Q * h < 1) : False := by
  rw [← abs_mul, abs_lt] at herr
  have h1 : 0 < (a:ℝ)*(P/(Q:ℝ)) - b := by linarith
  have h2 : (a:ℝ)*(P/(Q:ℝ)) - b < 2*h := by linarith
  have h3 := mul_lt_mul_of_pos_right h1 hq
  have h4 := mul_lt_mul_of_pos_right h2 hq
  rw [zero_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hq.ne'] at h3
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hq.ne'] at h4
  have h5 : (1 : ℤ) ≤ a*P - b*Q := by
    have : (0 : ℤ) < a*P - b*Q := by exact_mod_cast h3
    omega
  have h6 : (1:ℝ) ≤ (a:ℝ)*P - b*Q := by exact_mod_cast h5
  nlinarith

set_option maxHeartbeats 600000 in
private lemma exclude {d S : ℕ} {C D X t : ℝ} (hd : 3 ≤ d) (hs : 1 < (S : ℝ))
    (ht : 1 ≤ t) (he : (S : ℝ) * t^d = S+1)
    (hc : C = 4 * 3^d) (hd' : D = exp ((log 4+4)*(d+1))) (hx : 0 < X)
    (h1 : D^6 < S) (h2 : (32*D*C)^6 < S) :
    ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z → 1 ≤ z → ∀ P Q : ℕ,
      0 < (Q:ℝ) → (Q : ℝ) ≤ 2*X*z → |t - P/(Q:ℝ)| ≤ 2/z^3 → False := by
  have hc0 : 0 < C := hc ▸ by positivity
  have hd0 : 0 < D := hd' ▸ by positivity
  obtain ⟨Z,hZ⟩ := scales hs hd0 hc0 hx h1 h2
  refine ⟨Z, fun z hz hz1 P Q hq hq' he' => ?_⟩
  obtain ⟨n,hn,hn1,hn2⟩ := hZ z hz hz1
  let L := (Nat.lcmUpto (d*n+1) : ℝ)
  have hL : 1 ≤ L := by
    dsimp [L]
    exact_mod_cast (Nat.lcmUpto_pos (d*n+1))
  have hL' : L ≤ D^n := by rw [hd']; exact cost _ _ hn
  have hSl : 1 ≤ S := by exact_mod_cast hs.le
  obtain ⟨a,b,hab,ha⟩ := linearForm (n := n) hd hSl ht he
  have hl := bounds n hd hs.le ht he (le_of_eq hc.symm)
  apply noInteger a b P Q hq (l := 1/(C*S) * (1/(C*S)/4)^n)
    (h := D^n * (1/(S:ℝ))^n)
  · rw [← hab]
    exact hl.1.trans (le_mul_of_one_le_left (by exact le_trans (by positivity) hl.1) hL)
  · rw [← hab]
    exact mul_le_mul hL' hl.2 (le_trans (by positivity) hl.1) (by positivity)
  · refine lt_of_le_of_lt ?_ hn2
    exact mul_le_mul (ha.trans (mul_le_mul_of_nonneg_right hL' (by positivity)))
      he' (abs_nonneg _) (by positivity)
  · refine lt_of_le_of_lt ?_ hn1
    exact mul_le_mul_of_nonneg_right (show 2*(Q:ℝ) ≤ 4*X*z by linarith) (by positivity)

private lemma normalize {d : ℕ} (hd : 3 ≤ d) {x y A : ℝ} (hx : 1 ≤ x)
    (hy : 0 < y) (ha : 1 ≤ A) (he : x^d + 1 = A^d * y^d) :
    x^d * (A*y/x)^d = x^d + 1 ∧ 1 ≤ A*y/x ∧ A*y/x ≤ 2 ∧
      A*y/x - 1 ≤ 1/x^3 ∧ y ≤ 2*x := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < A := by linarith
  let u := A*y/x
  have eq : x^d*u^d = x^d+1 := by
    unfold u
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d hx0.ne'), mul_pow, he]
  have hxd := one_le_pow₀ hx (n := d)
  have hl : 1 ≤ u := by
    by_contra! hh
    have := pow_le_one₀ (show 0 ≤ u by dsimp [u]; positivity) hh.le (n := d)
    nlinarith
  have hu : u ≤ u^d := by simpa using pow_le_pow_right₀ hl (show 1 ≤ d by omega)
  have hu2 : u ≤ 2 := by nlinarith
  have hle : u - 1 ≤ 1/x^3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hd)
      (show 0 ≤ u-1 by linarith)]
  refine ⟨eq,hl,hu2,hle,?_⟩
  change A*y/x ≤ 2 at hu2
  nlinarith [(div_le_iff₀ hx0).mp hu2]

private lemma fixed (d c : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, ∀ x y : ℕ, x^d + 1 = c * y^d → x ≤ M := by
  let C := (4:ℝ) * 3^d
  let D := exp ((log 4+4)*(d+1))
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (max (D^6) ((32*D*C)^6)))
  by_cases small : ∀ x y : ℕ, x^d + 1 = c * y^d → x ≤ N
  · exact ⟨N,small⟩
  push Not at small
  obtain ⟨x,y,he,hx⟩ := small
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp [show d ≠ 0 by omega] at he)
  let A := (c:ℝ) ^ ((d:ℝ)⁻¹)
  have hA : A^d = c := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hA1 : 1 ≤ A := Real.one_le_rpow (by exact_mod_cast hc) (by positivity)
  have hx1 : 1 < (x:ℝ) := (le_max_left _ _).trans_lt (hN.trans (by exact_mod_cast hx))
  obtain ⟨ht,ht1,ht2,-,-⟩ := normalize (y := y) hd hx1.le (by exact_mod_cast hy) hA1
    (by rw [hA]; exact_mod_cast he)
  have hl : (N:ℝ) < ((x^d:ℕ):ℝ) := by
    push_cast
    exact lt_of_lt_of_le (show (N:ℝ) < x by exact_mod_cast hx)
      (by simpa using pow_le_pow_right₀ hx1.le (show 1 ≤ d by omega))
  rcases max_lt_iff.mp (hN.trans hl) with ⟨hS,hm⟩
  obtain ⟨Z,hZ⟩ := exclude hd hS ht1 (by push_cast; exact ht)
    (C := C) (D := D) rfl rfl (X := x) (by linarith)
    (max_lt_iff.mp hm).1 (max_lt_iff.mp hm).2
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 Z)
  refine ⟨M, fun z w hzw => ?_⟩
  by_contra! hz
  have hz' := hM.trans (show (M:ℝ) < z by exact_mod_cast hz)
  obtain ⟨hz1,hzZ⟩ := max_lt_iff.mp hz'
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp [show d ≠ 0 by omega] at hzw)
  obtain ⟨-,hu1,-,huerr,hw2⟩ := normalize (y := w) hd hz1.le (by exact_mod_cast hw) hA1
    (by rw [hA]; exact_mod_cast hzw)
  apply hZ z hzZ.le hz1.le (z*y) (x*w)
  · push_cast; positivity
  · push_cast; nlinarith
  · let t := A*y/x
    let v := A*w/z
    have ht0 : 0 ≤ t := by linarith
    have hv : 1 ≤ v := hu1
    have hv0 : 0 < v := by linarith
    have ha : 0 < A := by linarith
    have hx0 : 0 < (x:ℝ) := by linarith
    have hz0 : 0 < (z:ℝ) := by linarith
    have eq : ((↑(z*y) : ℝ) / ↑(x*w)) = t/v := by
      dsimp [t,v]
      push_cast
      field_simp
    rw [eq, show t - t/v = t*(v-1)/v by field_simp,
      abs_of_nonneg (div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hv)) hv0.le)]
    calc
      _ ≤ t*(v-1) := div_le_self (mul_nonneg ht0 (by linarith)) hv
      _ ≤ 2 * (1/(z:ℝ)^3) := mul_le_mul ht2 huerr (by linarith) (by norm_num)
      _ = _ := by ring

/-- A prime divisor of the alternating geometric sum either divides d
or gives a nontrivial d-th root of unity in its residue field. -/
private lemma degree {q d B : ℕ} (hq : q.Prime) (hd : d.Prime) (ho : Odd d)
    (hs : ∀ p : ℕ, p.Prime → p ∣ q^d + 1 → p ≤ B) : d ≤ B := by
  let M := ∑ i ∈ range d, (-(q:ℤ))^i
  have hM : M * (q+1 : ℤ) = (q:ℤ)^d + 1 := by
    have h := geom_sum_mul (-(q:ℤ)) d
    rw [ho.neg_pow] at h
    unfold M
    linarith
  have big : 1 < M := by
    have hq' : (q:ℤ) < (q:ℤ)^d := by
      exact_mod_cast (show q < q^d by simpa using Nat.pow_lt_pow_right hq.one_lt hd.one_lt)
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ q+1 by omega)]
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show M.natAbs ≠ 1 by omega)
  have hpm' : (p:ℤ) ∣ M := Int.natAbs_dvd_natAbs.mp (by simpa using hpm)
  have hpq : p ∣ q^d+1 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    rw [← hM]
    exact dvd_mul_of_dvd_left hpm' _
  have hpb := hs p hp hpq
  by_contra! h
  let : Fact p.Prime := ⟨hp⟩
  have hroot : (-(q : ZMod p)) ^ d = 1 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hpq
    push_cast at he
    rw [ho.neg_pow]
    exact neg_eq_iff_add_eq_zero.mpr he
  have hn : -(q : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd.ne_zero] at hroot
    exact zero_ne_one hroot
  have hg := pow_gcd_eq_one.mpr ⟨hroot, ZMod.pow_card_sub_one_eq_one hn⟩
  have hcop : Nat.Coprime d (p-1) := hd.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by omega))
  rw [hcop.gcd_eq_one, pow_one] at hg
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd M p).mpr hpm'
  unfold M at hm
  push_cast at hm
  simp [hg] at hm
  have hp' := (ZMod.natCast_eq_zero_iff _ _).mp hm
  have := (Nat.prime_dvd_prime_iff_eq hp hd).mp hp'
  omega

private lemma splitSmooth {d N B : ℕ} (hd : 3 ≤ d) (hN : N ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ N → p ≤ B) :
    ∃ c y : ℕ, c ≤ ∏ p ∈ Icc 1 B, p ^ d ∧ N = c*y^d := by
  let P := N.primeFactors
  refine ⟨∏ p ∈ P, p^(N.factorization p % d), ∏ p ∈ P, p^(N.factorization p / d), ?_, ?_⟩
  · have hP : P ⊆ Icc 1 B := by
      intro p hp
      obtain ⟨hp',hpd,-⟩ := Nat.mem_primeFactors.mp hp
      exact mem_Icc.mpr ⟨hp'.one_le, hs p hp' hpd⟩
    calc
      _ ≤ ∏ p ∈ P, p^d := by
        exact prod_le_prod' fun p hp => Nat.pow_le_pow_right
          (Nat.prime_of_mem_primeFactors hp).pos (Nat.mod_lt _ (by omega : 0 < d)).le
      _ ≤ _ := prod_le_prod_of_subset_of_one_le' hP
        (fun p hp _ => Nat.one_le_pow _ _ (mem_Icc.mp hp).1)
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hN).trans (prod_congr rfl ?_)
    intro p hp
    rw [← pow_mul, ← pow_add, add_comm (_ % d), Nat.div_add_mod' _ _]

private lemma baseBound (B d : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, ∀ x : ℕ, (∀ p : ℕ, p.Prime → p ∣ x^d+1 → p ≤ B) → x ≤ M := by
  choose M hM using fun c => fixed d c hd
  refine ⟨(Iic (∏ p ∈ Icc 1 B, p^d)).sup M, fun x hs => ?_⟩
  obtain ⟨c,y,hc,he⟩ := splitSmooth hd (by omega) hs
  exact (hM c x y he).trans (le_sup (f := M) (mem_Iic.mpr hc))

end
end SmoothOddPowers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R1.H2 := by
  intro B
  choose M hM using fun d : ℕ => SmoothOddPowers.baseBound B (d+3) (by omega)
  refine ⟨(Finset.Iic B).sup M, fun q e hq he ho hs => ?_⟩
  obtain ⟨d,hd,hde⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have hod := ho.of_dvd_nat hde
  have hd3 : 3 ≤ d := by have := hd.two_le; rcases hod with ⟨k,hk⟩; omega
  obtain ⟨k,hk⟩ := hde
  have hok := ho.of_dvd_nat (show k ∣ e from hk.symm ▸ dvd_mul_left _ _)
  have hdiv : q^d+1 ∣ 1+q^e := by
    have h := hok.add_dvd_pow_add_pow ((q:ℤ)^d) 1
    rw [one_pow, ← pow_mul, ← hk, add_comm ((q:ℤ)^e)] at h
    exact_mod_cast h
  have hsmall := fun p hp (h : p ∣ q^d+1) => hs p hp (h.trans hdiv)
  have hdB := SmoothOddPowers.degree hq hd hod hsmall
  have hfix := hM (d-3)
  rw [Nat.sub_add_cancel hd3] at hfix
  exact (hfix q hsmall).trans (Finset.le_sup (f := M)
    (Finset.mem_Iic.mpr (show d-3 ≤ B by omega)))
