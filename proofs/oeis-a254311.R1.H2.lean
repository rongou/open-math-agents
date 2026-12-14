import OMAReductions.R_oeis_a254311_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.MeanValue

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a254311.lean (author @deetilya)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a254311), followed by this step's proof.

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by max-otc (upstream commit 0f66f4ccba6293d0e5cb2b47dcef7d9e4b8dab16).
Proof from @openai1226 (PR #210582, commit fae38037eec43caed4ff6f4628742e66389c987b).
Source: https://github.com/lefttosolve2/open-math-agents/blob/fae38037eec43caed4ff6f4628742e66389c987b/proofs/oeis-a254311.lean
Changes: added source attribution and normalized line endings.
-/


/-!
A254312 is a permutation of A254311

This file proves both injectivity and the exact value-set identity.
The two valuations follow the observations of perturbedmuffin and mariebks
on Left to Solve. The statement was contributed there by max-otc.
The power gap is proved here by a Laurent polynomial argument, using
the mean value theorem, a factorial quotient and elementary log estimates.

For v above 10000, choose an even r and a common denominator L.
A primitive of (3-x) * poly(x)^r / x is a logarithm plus a rational
Laurent sum. Its values at 2, 3, 4 give an integer which, under the
hypothesis that the power gap is too small, lies strictly between 0 and 1.
The main steps are denomBound, Sp.primitive, slopes, logLarge and gap.
-/

/- Rows and the congruence fixing the column -/
namespace Cert

def entry (n e k : ℕ) : ℤ :=
  (2 ^ e * (6 * (k : ℤ) - (3 - (-1) ^ e) * (1 - (-1) ^ n) / 2) - 2 ^ n + 4) / 6

lemma pow_two_residue (j : ℕ) (hj : 1 ≤ j) :
    ((-1 : ℤ)^j = 1 ∧ ∃ z : ℤ, (2 : ℤ)^j = 6*z+4) ∨
    ((-1 : ℤ)^j = -1 ∧ ∃ z : ℤ, (2 : ℤ)^j = 6*z+2) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      exact Or.inr ⟨by norm_num, 0, by norm_num⟩
    rw [pow_succ, pow_succ]
    rcases ih (by omega) with ⟨hs,z,hz⟩ | ⟨hs,z,hz⟩
    · exact Or.inr ⟨by omega, 2*z+1, by omega⟩
    · exact Or.inl ⟨by omega, 2*z, by omega⟩

lemma row_offset (n e : ℕ) (hn : 1 ≤ n) (he : 2*n ≤ e) :
    ∃ w t : ℤ, 0 ≤ w ∧ w ≤ 2 ∧
    (3 - (-1 : ℤ) ^ e) * (1 - (-1 : ℤ) ^ n) / 2 = 2*w ∧
    (2 : ℤ)^(e+1)*w + 2^n - 4 = 6*t := by
  rw [pow_succ]
  rcases pow_two_residue n hn with ⟨hs,z,hz⟩ | ⟨hs,z,hz⟩
  · exact ⟨0, z, by norm_num, by norm_num, by rw [hs]; ring_nf; norm_num, by omega⟩
  · rcases pow_two_residue e (by omega) with ⟨hs',a,ha⟩ | ⟨hs',a,ha⟩
    · exact ⟨1, 2*a+z+1, by norm_num, by norm_num, by rw [hs, hs']; norm_num, by omega⟩
    · exact ⟨2, 4*a+z+1, by norm_num, by norm_num, by rw [hs, hs']; norm_num, by omega⟩

lemma row_linear (n e k : ℕ) (w t : ℤ)
    (hw : (3 - (-1 : ℤ) ^ e) * (1 - (-1 : ℤ) ^ n) / 2 = 2*w)
    (ht : (2 : ℤ)^(e+1)*w + 2^n - 4 = 6*t) :
    entry n e k = (2 : ℤ)^e * k - t := by
  unfold entry
  rw [hw]
  rw [pow_succ] at ht
  have h : (2 : ℤ)^e * (6 * (k : ℤ) - 2*w) - 2^n + 4 =
      6 * ((2 : ℤ)^e*k-t) := by linarith
  omega

lemma row_cancel (e : ℕ) (z : ℤ) (h : 3 ∣ (2 : ℤ)^e*z) : 3 ∣ z := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ', mul_assoc] at h
    apply ih
    omega

theorem row (n e : ℕ) (hn : 1 ≤ n) (he : 2*n ≤ e) (x : ℤ) :
    (∃ k : ℕ, 1 ≤ k ∧ entry n e k = x) ↔
    (1 ≤ x ∧ (2 : ℤ)^(e+1) ∣ 6*x-4+2^n) := by
  obtain ⟨w,t,hw0,hw2,hw,ht⟩ := row_offset n e hn he
  have hq : 0 < (2 : ℤ)^(e+1) := pow_pos (by norm_num) _
  have hm : (2 : ℤ)^n ≤ 2^(e+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hf (k : ℕ) : 6*entry n e k-4+2^n = (2 : ℤ)^(e+1)*(3*k-w) := by
    rw [row_linear n e k w t hw ht, pow_succ]
    rw [pow_succ] at ht
    linarith
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hb := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 3*k-w by omega) hq.le
    exact ⟨by have := hf k; omega, 3*k-w, hf k⟩
  · rintro ⟨hx,y,hy⟩
    have hypos : 0 < y := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt h)
      have hp : 0 < (2 : ℤ)^n := pow_pos (by norm_num) _
      omega
    have hd : 3 ∣ (2 : ℤ)^(e+1)*(y+w) := by
      refine ⟨2*(x+t), ?_⟩
      rw [mul_add]
      omega
    obtain ⟨k,hk⟩ := row_cancel (e+1) (y+w) hd
    refine ⟨k.toNat, by omega, ?_⟩
    have hk' : 3*(k.toNat : ℤ)-w = y := by omega
    have h := hf k.toNat
    rw [hk'] at h
    omega

theorem unique_col (n e k l : ℕ) (hn : 1 ≤ n) (he : 2*n ≤ e)
    (h : entry n e k = entry n e l) : k = l := by
  obtain ⟨w,t,_,_,hw,ht⟩ := row_offset n e hn he
  rw [row_linear n e k w t hw ht, row_linear n e l w t hw ht] at h
  have hq : 0 < (2 : ℤ)^e := pow_pos (by norm_num) _
  have hk : (k : ℤ) = l := mul_left_cancel₀ hq.ne' (sub_left_inj.mp h)
  omega

end Cert

/- The two consecutive 2-adic valuations in S -/
namespace Cert

def F (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

def S (n : ℕ) : ℕ :=
  (3 + 3 ^ padicValNat 2 (1 + F (4 * n - 3)) *
    ((1 + F (4 * n - 3)) / 2 ^ padicValNat 2 (1 + F (4 * n - 3)))) / 6

theorem odd_quot (x : ℕ) (hx : x ≠ 0) : Odd (x / 2 ^ padicValNat 2 x) := by
  have h : ¬ 2 ∣ x / 2 ^ padicValNat 2 x := by
    intro hd
    apply pow_succ_padicValNat_not_dvd (p := 2) hx
    rw [pow_succ]
    have hdiv := mul_dvd_mul_left (2 ^ padicValNat 2 x) hd
    rwa [Nat.mul_div_cancel' pow_padicValNat_dvd] at hdiv
  exact ⟨(x / 2 ^ padicValNat 2 x) / 2, by omega⟩

theorem decomp (m : ℕ) (hm : 1 ≤ m) :
    ∃ n v w : ℕ, 1 ≤ n ∧ 1 ≤ v ∧ 1 ≤ w ∧ Odd w ∧
      6*(m : ℤ)-4 = 2^n*(2^v*(w : ℤ)-1) ∧ 6*(S m : ℤ) = 3+3^v*(w : ℤ) := by
  let x := 3 * (4 * m - 3) + 1
  let d := padicValNat 2 x
  let f := F (4 * m - 3)
  let v := padicValNat 2 (1 + f)
  let w := (1 + f) / 2 ^ v
  have hx : x ≠ 0 := by unfold x; omega
  have hd : 2 ≤ d :=
    (padicValNat_dvd_iff_le (p := 2) hx).mp ⟨3 * m - 2, by unfold x; omega⟩
  have hf : Odd f := odd_quot x hx
  have hv : 1 ≤ v := by
    apply (padicValNat_dvd_iff_le (p := 2) (show 1 + f ≠ 0 by omega)).mp
    obtain ⟨a, ha⟩ := hf
    exact ⟨a+1, by omega⟩
  have hw : Odd w := odd_quot (1+f) (by omega)
  have hwpos : 1 ≤ w := by obtain ⟨a, ha⟩ := hw; omega
  refine ⟨d-1, v, w, by omega, hv, hwpos, hw, ?_, ?_⟩
  · have he : 2 ^ d * f = x := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hf' : 2 ^ v * w = 1 + f := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hfi : (2 : ℤ) ^ v * w = 1 + (f : ℤ) := by exact_mod_cast hf'
    have hei : (2 : ℤ) ^ d * f = (x : ℤ) := by exact_mod_cast he
    have hxi : (x : ℤ) = 12 * (m : ℤ) - 8 := by unfold x; omega
    have hdi : (2 : ℤ) ^ d = 2 ^ (d - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hfi, add_comm, add_sub_cancel_right]
    rw [hdi, hxi] at hei
    linarith
  · have hdiv : 6 ∣ 3 + 3 ^ v * w := by
      have hp : Odd (3 ^ (v - 1) * w) := (Odd.pow (by exact ⟨1, rfl⟩ : Odd (3:ℕ))).mul hw
      obtain ⟨b, hb⟩ := hp
      have hvp : (3 : ℕ) ^ v = 3 * 3 ^ (v - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hv]
      rw [hvp, mul_assoc, hb]
      exact ⟨b+1, by omega⟩
    have he : 6 * S m = 3 + 3 ^ v * w := Nat.mul_div_cancel' hdiv
    exact_mod_cast he

end Cert

/- The logarithmic threshold -/
namespace Cert

noncomputable def a (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊

theorem a_ge (n : ℕ) : 2*n ≤ a n := by
  have hp : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have h' : Real.log ((3/2)^2) ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h'
  apply Nat.le_floor
  rw [le_div_iff₀ hp]
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) n)]

theorem threshold (n v : ℕ) : a n < n+v ↔ (2:ℤ)^(n+v) < 3^v := by
  have hp : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hh : (0:ℝ) ≤ n * Real.log 3 / Real.log (3/2) := by positivity
  have hcast : (2:ℤ)^(n+v) < 3^v ↔ (2:ℝ)^(n+v) < 3^v := by norm_cast
  unfold a
  rw [Nat.floor_lt hh, div_lt_iff₀ hp, hcast, ← Real.log_lt_log_iff (show 0 < (2:ℝ)^(n+v) by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith

end Cert

/- Small cases and a rational approximation for the middle range -/
namespace Cert

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem smallGap : ∀ N v : Fin 28, 1 ≤ v.val → v.val < N.val →
    (3:ℕ)^v.val < 2^N.val → 3^v.val + 2^(N.val-v.val) ≤ 2^N.val + 1 := by
  decide +kernel

theorem log2_coarse_lower : (7:ℝ)/12 ≤ Real.log 2 := by
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
  have he : Real.log ((3:ℝ)/2) + Real.log (4/3) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith

set_option maxRecDepth 8000 in
theorem logRatio665 :
    0 ≤ 665 * Real.log 3 - 1054 * Real.log 2 ∧
    665 * Real.log 3 - 1054 * Real.log 2 ≤ 1/20000 := by
  have h₁ : (2:ℕ)^1054 < 3^665 := by decide +kernel
  have h₂ : (20000:ℕ) * 3^665 < 20001 * 2^1054 := by decide +kernel
  have h₃ : (2:ℝ)^1054 < 3^665 := by exact_mod_cast h₁
  have h₄ : (20000:ℝ) * 3^665 < 20001 * 2^1054 := by exact_mod_cast h₂
  have he : Real.log ((3:ℝ)^665 / 2^1054) =
      665 * Real.log 3 - 1054 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    rfl
  rw [← he]
  constructor
  · exact Real.log_nonneg ((one_le_div (by positivity)).mpr h₃.le)
  · refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    rw [show (1:ℝ)/20000+1 = 20001/20000 by norm_num, div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num), mul_comm]
    exact h₄.le

theorem logRangeMid (N v : ℕ) (hv : 14 ≤ v) (hbound : v ≤ 10000)
    (hpos : 0 < (N:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3) :
    2 / (2:ℝ)^v ≤ (N:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3 := by
  have hlog := log2_coarse_lower
  have hlogpos : 0 < Real.log 2 := by linarith
  obtain ⟨ha, hb⟩ := logRatio665
  have hv₀ : (0:ℝ) ≤ v := by positivity
  have hc : (1054:ℝ) * v < 665 * N := by
    apply lt_of_mul_lt_mul_right _ hlogpos.le
    linarith only [mul_nonneg hv₀ ha, hpos]
  have hcn : 1054 * v < 665 * N := by exact_mod_cast hc
  have hcn' : (1054:ℝ) * v + 1 ≤ 665 * N := by
    exact_mod_cast (show 1054 * v + 1 ≤ 665 * N by omega)
  have hmul := mul_le_mul_of_nonneg_right hcn' hlogpos.le
  have hvmax : (v:ℝ) ≤ 10000 := by exact_mod_cast hbound
  have hpow : (8192:ℝ)*2 ≤ (2:ℝ)^v := by
    calc
      _ = (2:ℝ)^14 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  have he : 2 / (2:ℝ)^v ≤ 1/8192 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hpow]
  apply he.trans
  linarith only [hmul, hvmax, hlog, mul_le_mul_of_nonneg_left hb hv₀]

theorem gapFromLog (hlarge : ∀ N v : ℕ, 10000 < v → v < N → N ≤ 2*v →
    0 < (N:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3 →
    2 / (2:ℝ)^v ≤ (N:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3)
    (n v : ℕ) (hn : 1 ≤ n) (hv : 1 ≤ v) (hlt : (3:ℤ)^v < 2^(n+v)) :
    (3:ℤ)^v + 2^n ≤ 2^(n+v)+1 := by
  by_cases hs : n+v < 28
  · have ht : (3:ℕ)^v < 2^(n+v) := by exact_mod_cast hlt
    have hh := smallGap ⟨n+v,hs⟩ ⟨v, by omega⟩ hv (by simp; omega) ht
    simp only [Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  by_cases h : v < n
  · have hi : (3:ℕ)^v ≤ (2:ℕ)^(n+v-1) := by
      calc
        _ ≤ (2^2:ℕ)^v := Nat.pow_le_pow_left (by decide) v
        _ = 2^(2*v) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have hj : (2:ℕ)^n ≤ 2^(n+v-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hk : (2:ℕ)^(n+v) = 2^(n+v-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hh : (3:ℕ)^v + 2^n ≤ 2^(n+v)+1 := by omega
    exact_mod_cast hh
  have ht : (3:ℝ)^v < 2^(n+v) := by exact_mod_cast hlt
  have hx : 0 < ((n+v:ℕ):ℝ)*Real.log 2 - (v:ℝ)*Real.log 3 := by
    rw [← Real.log_pow, ← Real.log_pow]
    exact sub_pos.mpr (Real.log_lt_log (by positivity) ht)
  have hlo : 2 / (2:ℝ)^v ≤ ((n+v:ℕ):ℝ)*Real.log 2 - (v:ℝ)*Real.log 3 := by
    by_cases hm : v ≤ 10000
    · exact logRangeMid (n+v) v (by omega) hm hx
    · exact hlarge (n+v) v (by omega) (by omega) (by omega) hx
  rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div (by positivity) (by positivity)] at hlo
  have hcomp := hlo.trans (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)] at hcomp
  have htwice : (2:ℝ)^n * 2 ≤ 2^(n+v) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have han : (3:ℝ)^v + 2^n ≤ 2^(n+v)+1 := by
    by_contra! hh
    have hd : (2:ℝ)^(n+v) - 3^v < 2^n := by linarith only [hh]
    have hsmall := mul_lt_mul_of_pos_right hd (by positivity : (0:ℝ) < 2^v)
    rw [← pow_add] at hsmall
    linarith only [hsmall, hd, hcomp, htwice]
  exact_mod_cast han

end Cert

/- Covering every required prime power by a factorial quotient -/
namespace Cert
open Finset

theorem valuationCoverD (u h T : ℕ) (hT : T ≠ 0)
    (hcount : ∀ p : ℕ, p.Prime → ∀ b : ℕ, Nat.log p h < b →
      (∑ i ∈ Ico 1 b, if u < p^i ∧ p^i ≤ h then 1 else 0) ≤ T.factorization p)
    (L : ℕ) (hL : ∀ j : ℕ, 1 ≤ j → j ≤ u → j ∣ L)
    (j : ℕ) (hj : 1 ≤ j) (hjh : j ≤ h) : j ∣ T * L := by
  by_cases hzero : L = 0
  · simp [hzero]
  apply (Nat.factorization_prime_le_iff_dvd (by omega : j ≠ 0) (mul_ne_zero hT hzero)).mp
  intro p hp
  let b := Nat.log p (max h L) + 1
  have hb : max h L < p ^ b := Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_succ_self _)
  have hc := hcount p hp b ((Nat.log_mono_right (le_max_left h L)).trans_lt (Nat.lt_succ_self _))
  rw [Nat.factorization_mul hT hzero, Finsupp.coe_add, Pi.add_apply]
  apply le_trans _ (Nat.add_le_add_right hc (L.factorization p))
  have hjp : j < p ^ b := by omega
  have hLp : L < p ^ b := by omega
  have hv (x : ℕ) (hx : 0 < x) (hxb : x < p ^ b) :
      x.factorization p = ∑ i ∈ Ico 1 b, if p^i ∣ x then 1 else 0 := by
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hx hxb, sum_boole, Nat.cast_id]
  rw [hv j hj hjp, hv L (by omega) hLp, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hd : p ^ i ∣ j
  · have hi : p ^ i ≤ h := (Nat.le_of_dvd hj hd).trans hjh
    by_cases hs : p ^ i ≤ u
    · have hh := hL _ (Nat.pow_pos hp.pos) hs
      simp [hd, hh]
    · simp [hd, hi, Nat.lt_of_not_ge hs]
  · simp [hd]

theorem floorCoverD (s d : ℕ) (hd : 0 < d) :
    15*s/d + 10*s/d + 6*s/d + (if 5*s < d ∧ d ≤ 30*s then 1 else 0) ≤
      30*s/d + s/d := by
  have divaux (a c : ℕ) (ha : 0 < a) (hac : a*c = 30) :
      30*s/d/a = c*s/d := by
    rw [Nat.div_div_eq_div_mul, mul_comm d a, ← hac, mul_assoc, Nat.mul_div_mul_left _ _ ha]
  have ha (t : ℕ) : t/2 + t/3 + t/5 + (if 1 ≤ t ∧ t < 6 then 1 else 0) ≤ t + t/30 := by
    split <;> omega
  have h := ha (30*s/d)
  have he : (1 ≤ 30*s/d ∧ 30*s/d < 6) ↔ (5*s < d ∧ d ≤ 30*s) := by
    rw [Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd]
    omega
  rw [divaux 2 15 (by decide) (by decide), divaux 3 10 (by decide) (by decide),
    divaux 5 6 (by decide) (by decide), divaux 30 1 (by decide) (by decide), one_mul, if_congr he rfl rfl] at h
  exact h

theorem denomD (s : ℕ) : ∃ T : ℕ,
    T * ((15*s).factorial * (10*s).factorial * (6*s).factorial) =
      (30*s).factorial * s.factorial ∧
    ∀ L : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ 5*s → j ∣ L) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 30*s → j ∣ T * L := by
  let D := (15*s).factorial * (10*s).factorial * (6*s).factorial
  let N := (30*s).factorial * s.factorial
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)
  have hN : N ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hbound (p : ℕ) (hp : p.Prime) (b : ℕ) (hb : Nat.log p (30*s) < b) :
      D.factorization p + (∑ i ∈ Ico 1 b, if 5*s < p^i ∧ p^i ≤ 30*s then 1 else 0) ≤
        N.factorization p := by
    have hf (k : ℕ) (hk : k ≤ 30*s) := Nat.factorization_factorial hp
      ((Nat.log_mono_right hk).trans_lt hb)
    dsimp [D, N]
    rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [hf (15*s) (by omega), hf (10*s) (by omega), hf (6*s) (by omega),
      hf (30*s) le_rfl, hf s (by omega)]
    simp only [← sum_add_distrib]
    exact sum_le_sum fun i _ => floorCoverD s (p^i) (Nat.pow_pos hp.pos)
  have hdvd : D ∣ N := by
    apply (Nat.factorization_prime_le_iff_dvd hD hN).mp
    intro p hp
    exact (Nat.le_add_right _ _).trans (hbound p hp _ (Nat.lt_succ_self _))
  obtain ⟨T, hT⟩ := hdvd
  have hT0 : T ≠ 0 := by
    intro hz
    apply hN
    rw [hT, hz, mul_zero]
  refine ⟨T, (mul_comm T D).trans hT.symm, valuationCoverD (5*s) (30*s) T hT0 ?_⟩
  intro p hp b hb
  have h := hbound p hp b hb
  rw [hT, Nat.factorization_mul hD hT0, Finsupp.coe_add, Pi.add_apply] at h
  exact Nat.le_of_add_le_add_left h

theorem coarseD (h : ℕ) : ∃ L : ℕ, 0 < L ∧ L ≤ 4^h ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ h → j ∣ L := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hsmall : h ≤ 1
    · refine ⟨1, by decide, Nat.one_le_pow _ _ (by decide), ?_⟩
      intro j hj hjh
      rw [show j = 1 by omega]
    let k := (h+1)/2
    have hkh : k < h := by dsimp [k]; omega
    have hhk : h-k ≤ k := by dsimp [k]; omega
    obtain ⟨L, hL, hL4, hLc⟩ := ih k hkh
    have hc : 0 < h.choose k := Nat.choose_pos hkh.le
    refine ⟨h.choose k * L, Nat.mul_pos hc hL, ?_, valuationCoverD k h (h.choose k) hc.ne' ?_ L hLc⟩
    · have hbound : h.choose k ≤ 2 ^ (h-1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ h)] using Nat.choose_succ_le_two_pow (h-1) k
      have hstep : h.choose k ≤ 4 ^ (h-k) := by
        rw [show (4:ℕ) = 2^2 by rfl, ← pow_mul]
        exact hbound.trans (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
      refine (Nat.mul_le_mul hstep hL4).trans ?_
      rw [← pow_add, Nat.sub_add_cancel hkh.le]
    · intro p hp b hb
      rw [Nat.factorization_choose hp hkh.le hb, sum_boole, Nat.cast_id]
      apply card_le_card
      intro i hi
      obtain ⟨hi, hki, hih⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi, ?_⟩
      rw [Nat.mod_eq_of_lt hki, Nat.mod_eq_of_lt (hhk.trans_lt hki), Nat.add_sub_of_le hkh.le]
      exact hih

end Cert

/- An upper bound by pairing the factors of successive quotients -/
namespace Cert

/-- An intermediate comparison after pairing i of the thirty new numerator
factors with a, b and c of the factors in the three denominator blocks. -/
def BlockBound (s i a b c K : ℕ) : Prop :=
  (30*s+i).factorial * s.factorial ≤ K * 1007769600000^s *
    ((15*s+a).factorial * (10*s+b).factorial * (6*s+c).factorial)

lemma BlockBound.two {s i a b c K : ℕ} (h : BlockBound s i a b c K)
    (hij : i+1 ≤ 2*(a+1)) :
    BlockBound s (i+1) (a+1) b c (2*K) := by
  unfold BlockBound at *
  rw [← Nat.add_assoc, Nat.factorial_succ, ← Nat.add_assoc (15*s) a, Nat.factorial_succ,
    mul_assoc (30*s+i+1)]
  exact (Nat.mul_le_mul (show 30*s+i+1 ≤ 2*(15*s+a+1) by omega) h).trans_eq (by ring)

lemma BlockBound.three {s i a b c K : ℕ} (h : BlockBound s i a b c K)
    (hij : i+1 ≤ 3*(b+1)) :
    BlockBound s (i+1) a (b+1) c (3*K) := by
  unfold BlockBound at *
  rw [← Nat.add_assoc, Nat.factorial_succ, ← Nat.add_assoc (10*s) b, Nat.factorial_succ,
    mul_assoc (30*s+i+1)]
  exact (Nat.mul_le_mul (show 30*s+i+1 ≤ 3*(10*s+b+1) by omega) h).trans_eq (by ring)

lemma BlockBound.five {s i a b c K : ℕ} (h : BlockBound s i a b c K)
    (hij : i+1 ≤ 5*(c+1)) :
    BlockBound s (i+1) a b (c+1) (5*K) := by
  unfold BlockBound at *
  rw [← Nat.add_assoc, Nat.factorial_succ, ← Nat.add_assoc (6*s) c, Nat.factorial_succ,
    mul_assoc (30*s+i+1)]
  exact (Nat.mul_le_mul (show 30*s+i+1 ≤ 5*(6*s+c+1) by omega) h).trans_eq (by ring)

/-- The successive factorial ratios satisfy the bound B^s.
The merged lists 2,4,...,30 and 3,6,...,30 and 5,10,...,25 have
their i-th term at least i. The last factor 6s+6 absorbs s+1. -/
theorem factorial_bound (s : ℕ) :
    (30*s).factorial * s.factorial ≤ 1007769600000^s *
      ((15*s).factorial * (10*s).factorial * (6*s).factorial) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have h0 : BlockBound s 0 0 0 0 1 := by simpa [BlockBound] using ih
    have h5 := (((((h0.two (by decide)).three (by decide)).two (by decide)).five (by decide)).two (by decide))
    have h10 := (((((h5.three (by decide)).two (by decide)).three (by decide)).two (by decide)).five (by decide))
    have h15 := (((((h10.two (by decide)).three (by decide)).two (by decide)).three (by decide)).five (by decide))
    have h20 := (((((h15.two (by decide)).two (by decide)).three (by decide)).two (by decide)).five (by decide))
    have h25 := (((((h20.three (by decide)).two (by decide)).two (by decide)).three (by decide)).five (by decide))
    have h30 := (((((h25.two (by decide)).three (by decide)).two (by decide)).two (by decide)).three (by decide))
    norm_num only at h30
    unfold BlockBound at h30
    rw [Nat.mul_succ 30, Nat.mul_succ 15, Nat.mul_succ 10, Nat.mul_succ 6,
      Nat.factorial_succ s, pow_succ, show 6*s+6 = (6*s+5)+1 by omega,
      Nat.factorial_succ (6*s+5)]
    calc
      _ = (s+1) * ((30*s+30).factorial * s.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul_left (s+1) h30
      _ = _ := by ring

theorem TboundStrong (s T : ℕ)
    (ht : T * ((15*s).factorial * (10*s).factorial * (6*s).factorial) =
      (30*s).factorial * s.factorial) : T ≤ 1007769600000^s := by
  have h := factorial_bound s
  rw [← ht] at h
  have hp := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos (15*s)) (Nat.factorial_pos (10*s)))
    (Nat.factorial_pos (6*s))
  exact Nat.le_of_mul_le_mul_right h hp

end Cert

/- Choosing the degree and the common denominator -/
namespace Cert

lemma TpositiveD (s T : ℕ) (h :
    T * ((15*s).factorial * (10*s).factorial * (6*s).factorial) =
      (30*s).factorial * s.factorial) : 0 < T := by
  have hp := Nat.mul_pos (Nat.factorial_pos (30*s)) (Nat.factorial_pos s)
  rw [← h] at hp
  exact Nat.pos_of_mul_pos_right hp

lemma marginD (d : ℕ) (hd : 6 ≤ d) : 288000*(d+1) < 900^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d _ ih =>
    rw [pow_succ]
    omega

lemma growthD (d L : ℕ)
    (hl : L ≤ 1007769600000^(6*d) * (1007769600000^d * 4^(5*d))) :
    900^d * L ≤ 10^(90*d) := by
  calc
    _ ≤ _ := Nat.mul_le_mul_left (900^d) hl
    _ = (900 * (1007769600000^7 * 4^5))^d := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 7*d = 6*d+d by omega, pow_add]
      simp only [Nat.mul_assoc]
    _ ≤ (10^90)^d := Nat.pow_le_pow_left (by norm_num) _
    _ = _ := (pow_mul _ _ _).symm

/-- An even index and a common multiple small enough for the logarithmic estimate. -/
theorem denomBound (v : ℕ) (hv : 10000 < v) :
    ∃ r L : ℕ, Even r ∧ 2 ≤ r ∧ 16*r ≤ v ∧ 0 < L ∧ 2*L*v < 10^r ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2*r+1 → j ∣ L := by
  let d := v/1440
  let r := 90*d-2
  have hd : 6 ≤ d := by unfold d; omega
  have hr : r + 2 = 90*d := by unfold r; omega
  have hsmall : 200*v < 900^d := by
    have hm := marginD d hd
    have hdiv : v < 1440*(d+1) := by unfold d; omega
    omega
  obtain ⟨L₀, hp₀, hb₀, hd₀⟩ := coarseD (5*d)
  obtain ⟨T₁, h₁, hcover₁⟩ := denomD d
  obtain ⟨T₆, h₆, hcover₆⟩ := denomD (6*d)
  let L := T₆ * (T₁*L₀)
  have hpos : 0 < L := Nat.mul_pos (TpositiveD _ _ h₆) (Nat.mul_pos (TpositiveD _ _ h₁) hp₀)
  have hwide : 900^d * L ≤ 10^(90*d) := growthD d L
    (Nat.mul_le_mul (TboundStrong _ _ h₆) (Nat.mul_le_mul (TboundStrong _ _ h₁) hb₀))
  refine ⟨r, L, ⟨45*d-1, by omega⟩, by omega, by unfold r d; omega, hpos, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := 10^2)
    calc
      _ = (200*v)*L := by ring
      _ < 900^d * L := Nat.mul_lt_mul_of_pos_right hsmall hpos
      _ ≤ 10^(90*d) := hwide
      _ = 10^r * 10^2 := by rw [← pow_add, hr]
  · intro j hj hjr
    apply hcover₆ (T₁*L₀) _ j hj (by omega)
    intro i hi hil
    exact hcover₁ L₀ hd₀ i hi (by omega)

end Cert

/- Laurent sums with integral endpoint values and controlled signs -/
namespace Cert

def Node (x : ℝ) : Prop := x = 2 ∨ x = 3 ∨ x = 4

inductive Sp : ℕ → (ℝ → ℝ) → Prop where
  | atom {d : ℕ} {f : ℝ → ℝ} (j : ℤ) (z : ℝ)
      (deg : j.natAbs ≤ d)
      (repr : ∀ x : ℝ, x ≠ 0 → f x = z * x ^ j)
      (sign : 0 ≤ f (-3))
      (ints : ∀ x, Node x → ∃ b : ℤ, f x = b) : Sp d f
  | add {d : ℕ} {f g : ℝ → ℝ} (hf : Sp d f) (hg : Sp d g) : Sp d (fun x => f x + g x)

lemma Sp.mul {d e : ℕ} {f g : ℝ → ℝ} (hf : Sp d f) (hg : Sp e g) :
    Sp (d+e) (fun x => f x * g x) := by
  induction hf with
  | @atom f i u hi hfi hfs hfz =>
    induction hg with
    | @atom g j v hj hgj hgs hgz =>
      refine Sp.atom (i+j) (u*v) (by omega) ?_ (mul_nonneg hfs hgs) ?_
      · intro x hx
        rw [hfi x hx, hgj x hx, zpow_add₀ hx]
        ring
      · intro x hx
        obtain ⟨a,ha⟩ := hfz x hx
        obtain ⟨b,hb⟩ := hgz x hx
        exact ⟨a*b, by rw [ha,hb,Int.cast_mul]⟩
    | add _ _ ih1 ih2 =>
      simp only [mul_add]
      exact Sp.add ih1 ih2
  | add _ _ ih1 ih2 =>
    simp only [add_mul]
    exact Sp.add ih1 ih2

lemma Sp.power {d : ℕ} {f : ℝ → ℝ} (hf : Sp d f) (r : ℕ) :
    Sp (d*r) (fun x => f x ^ r) := by
  induction r with
  | zero =>
    simp only [mul_zero,pow_zero]
    exact Sp.atom 0 1 (by decide) (by intros; simp) (by norm_num) (fun x _ => ⟨1,by simp⟩)
  | succ r ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

noncomputable def poly (x : ℝ) : ℝ :=
  2*x^2 + (-24)*x + 106 + (-204)/x + 144/x^2

lemma polySp : Sp 2 poly := by
  unfold poly
  refine Sp.add (Sp.add (Sp.add (Sp.add ?_ ?_) ?_) ?_) ?_
  · refine Sp.atom 2 2 (by decide) (by intro x _; norm_num) (by norm_num) ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨8,by norm_num⟩
    · exact ⟨18,by norm_num⟩
    · exact ⟨32,by norm_num⟩
  · refine Sp.atom 1 (-24) (by decide) (by intro x _; norm_num) (by norm_num) ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨-48,by norm_num⟩
    · exact ⟨-72,by norm_num⟩
    · exact ⟨-96,by norm_num⟩
  · exact Sp.atom 0 106 (by decide) (by intros; simp) (by norm_num) (fun x _ => ⟨106,by norm_num⟩)
  · refine Sp.atom (-1) (-204) (by decide) (by intro x _; simp [div_eq_mul_inv]) (by norm_num) ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨-102,by norm_num⟩
    · exact ⟨-68,by norm_num⟩
    · exact ⟨-51,by norm_num⟩
  · refine Sp.atom (-2) 144 (by decide) (by intro x _; norm_num [div_eq_mul_inv]) (by norm_num) ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨36,by norm_num⟩
    · exact ⟨16,by norm_num⟩
    · exact ⟨9,by norm_num⟩

noncomputable def auxQ (r : ℕ) (x : ℝ) := (3-x)*poly x ^ r

lemma auxSp (r : ℕ) : Sp (2*r+1) (auxQ r) := by
  have hh : Sp 1 (fun x => 3 + -x) := by
    refine Sp.add (Sp.atom 0 3 (by decide) (by intros; simp) (by norm_num)
      (fun x _ => ⟨3, by norm_num⟩)) ?_
    refine Sp.atom 1 (-1) (by decide) (by intros; simp) (by norm_num) ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨-2,by norm_num⟩
    · exact ⟨-3,by norm_num⟩
    · exact ⟨-4,by norm_num⟩
  rw [add_comm]
  exact hh.mul (polySp.power r)

end Cert

/- Primitives and cancellation of the logarithms at 2, 3 and 4 -/
namespace Cert

lemma Sp.primitive {d L : ℕ} {f : ℝ → ℝ} (hf : Sp d f)
    (hL : ∀ j : ℕ, 1 ≤ j → j ≤ d → j ∣ L) :
    ∃ (F : ℝ → ℝ) (c : ℝ), 0 ≤ c ∧ c ≤ f (-3) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt F (f x / x) x) ∧
      (∀ x : ℝ, Node x → ∃ b : ℤ, (L:ℝ) * (F x - c * Real.log x) = b) := by
  induction hf with
  | @atom f j z hj he hs hz =>
    by_cases hj0 : j = 0
    · subst j
      have h : f (-3) = z := by simpa using he (-3) (by norm_num)
      refine ⟨fun x => z * Real.log x, z, h ▸ hs, h.ge, ?_, ?_⟩
      · intro x hx
        rw [he x hx.ne', zpow_zero, mul_one, div_eq_mul_inv]
        exact (Real.hasDerivAt_log hx.ne').const_mul z
      · exact fun x _ => ⟨0, by simp⟩
    · have hjr : (j:ℝ) ≠ 0 := by exact_mod_cast hj0
      have hd : j ∣ (L:ℤ) := by
        apply Int.natAbs_dvd_natAbs.mp
        simpa using hL j.natAbs (by omega) hj
      obtain ⟨k,hk⟩ := hd
      have hkr : (L:ℝ) = (j:ℝ) * (k:ℝ) := by exact_mod_cast hk
      refine ⟨fun x => (z / j) * x ^ j, 0, le_rfl, hs, ?_, ?_⟩
      · intro x hx
        have hder := (hasDerivAt_zpow j x (Or.inl hx.ne')).const_mul (z / (j:ℝ))
        rw [he x hx.ne', show z * x ^ j / x = z / (j:ℝ) * ((j:ℝ) * x ^ (j-1)) by
          rw [zpow_sub₀ hx.ne', zpow_one]; field_simp]
        exact hder
      · intro x hx
        obtain ⟨b,hb⟩ := hz x hx
        have hx0 : x ≠ 0 := by rcases hx with rfl|rfl|rfl <;> norm_num
        refine ⟨k*b, ?_⟩
        rw [hkr, Int.cast_mul, ← hb, he x hx0, zero_mul, sub_zero]
        field_simp
  | @add f g _ _ ihf ihg =>
    obtain ⟨F,c,hc,hcu,hF,hi⟩ := ihf
    obtain ⟨G,b,hb,hbu,hG,hj⟩ := ihg
    refine ⟨fun x => F x + G x, c+b, add_nonneg hc hb, add_le_add hcu hbu, ?_, ?_⟩
    · intro x hx
      rw [add_div]
      exact (hF x hx).add (hG x hx)
    · intro x hx
      obtain ⟨i,hi'⟩ := hi x hx
      obtain ⟨j,hj'⟩ := hj x hx
      refine ⟨i+j, ?_⟩
      rw [Int.cast_add, ← hi', ← hj']
      ring

lemma integralCombination (N v L : ℕ) (F : ℝ → ℝ) (c : ℝ)
    (hi : ∀ x : ℝ, Node x → ∃ b : ℤ, (L:ℝ) * (F x - c * Real.log x) = b) :
    ∃ z : ℤ, (L:ℝ) * (((2*(v:ℝ)-N)*(F 3-F 2) + ((N:ℝ)-v)*(F 3-F 4)) +
        c*((N:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3)) = z := by
  obtain ⟨b₂,h₂⟩ := hi 2 (Or.inl rfl)
  obtain ⟨b₃,h₃⟩ := hi 3 (Or.inr (Or.inl rfl))
  obtain ⟨b₄,h₄⟩ := hi 4 (Or.inr (Or.inr rfl))
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  refine ⟨(2*(v:ℤ)-N)*(b₃-b₂) + ((N:ℤ)-v)*(b₃-b₄), ?_⟩
  push_cast
  rw [← h₂, ← h₃, ← h₄, hl]
  ring

end Cert

/- Bounds for the increments of a primitive by the mean value theorem -/
namespace Cert

lemma polyPowBounds (r : ℕ) (hr : Even r) (x : ℝ)
    (h2 : 2 < x) (h4 : x < 4) (hne : x ≠ 3) :
    0 < poly x ^ r ∧ poly x ^ r ≤ 1 / (10:ℝ)^r := by
  have hx : 0 < x := by linarith
  have he : -poly x = 2 * (x-2) * (x-3)^2 * (4-x) / x^2 := by
    unfold poly
    field_simp
    ring
  have hpos : 0 < -poly x := by
    rw [he]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h2))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (sub_pos.mpr h4)) (sq_pos_of_pos hx)
  have hsos : x^2 * (1 - 10 * (-poly x)) =
      20 * ((3-x)^2 - 23/40)^2 + 4 * ((3-x)-3/4)^2 + 11/80 := by
    rw [he]
    field_simp
    ring
  have hpos' : 0 < x^2 * (1 - 10 * (-poly x)) := by
    rw [hsos]
    positivity
  have hle : -poly x ≤ 1 / 10 := by
    have ha := pos_of_mul_pos_right hpos' (sq_nonneg x)
    linarith
  rw [← hr.neg_pow (poly x)]
  refine ⟨pow_pos hpos _, ?_⟩
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ hpos.le hle r

lemma slopeBounds (r : ℕ) (hr : Even r) (x y : ℝ)
    (h2 : 2 < x) (h4 : x < 4) (hne : x ≠ 3) (hy : 0 < y) (hyx : y ≤ x) :
    0 < y * poly x ^ r / x ∧ y * poly x ^ r / x ≤ 1 / (10:ℝ)^r := by
  have hx := hy.trans_le hyx
  obtain ⟨hp, hpu⟩ := polyPowBounds r hr x h2 h4 hne
  refine ⟨div_pos (mul_pos hy hp) hx, ?_⟩
  apply le_trans _ hpu
  rw [div_le_iff₀ hx, mul_comm (poly x ^ r)]
  exact mul_le_mul_of_nonneg_right hyx hp.le

theorem slopes (r : ℕ) (hr : Even r) (F : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt F (auxQ r x / x) x) :
    (0 < F 3 - F 2 ∧ F 3 - F 2 ≤ 1 / (10:ℝ)^r) ∧
    (0 < F 3 - F 4 ∧ F 3 - F 4 ≤ 1 / (10:ℝ)^r) := by
  have mvt (a b : ℝ) (ha : 0 < a) (hab : a < b) (h1 : b - a = 1) :
      ∃ x : ℝ, a < x ∧ x < b ∧ auxQ r x / x = F b - F a := by
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F (fun x => auxQ r x / x) hab
      (fun t ht => (hf t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (ha.trans ht.1))
    rw [h1, div_one] at he
    exact ⟨x, hx.1, hx.2, he⟩
  constructor
  · obtain ⟨x, h2, h3, he⟩ := mvt 2 3 (by norm_num) (by norm_num) (by norm_num)
    rw [← he]
    exact slopeBounds r hr x (3-x) h2 (by linarith) h3.ne (by linarith) (by linarith)
  · obtain ⟨x, h3, h4, he⟩ := mvt 3 4 (by norm_num) (by norm_num) (by norm_num)
    have he' : F 3 - F 4 = (x-3) * poly x ^ r / x := by
      rw [← neg_sub (F 4) (F 3), ← he, auxQ, ← neg_div, ← neg_mul, neg_sub]
    rw [he']
    exact slopeBounds r hr x (x-3) (by linarith) h4 h3.ne' (by linarith) (by linarith)

end Cert

/- The final integer lies strictly between zero and one -/
namespace Cert

theorem endBound (r L v : ℕ) (hr : 2 ≤ r) (hrv : 16*r ≤ v)
    (hL : 0 < L) (hb : 2*L*v < 10^r) (J c X : ℝ)
    (hj : 0 < J) (hju : J ≤ (v:ℝ) / 10^r) (hc : 0 ≤ c)
    (hcu : c ≤ 6 * 280^r) (hx : 0 < X) (hxu : X < 2 / (2:ℝ)^v)
    (hint : ∃ z : ℤ, (L:ℝ) * (J + c*X) = z) : False := by
  have hv : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hpow : (12:ℝ) * 2800^r ≤ 2^v := by
    calc
      _ ≤ 12^r * (2800:ℝ)^r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 12)
          (show 1 ≤ r by omega)
      _ = ((12:ℝ)*2800)^r := (mul_pow _ _ _).symm
      _ ≤ ((2:ℝ)^16)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2:ℝ)^(16*r) := (pow_mul _ _ _).symm
      _ ≤ (2:ℝ)^v := pow_le_pow_right₀ (by norm_num) hrv
  have hcx : c * X ≤ (v:ℝ) / 10^r := by
    calc
      _ ≤ (6 * 280^r) * (2 / (2:ℝ)^v) :=
        mul_le_mul hcu hxu.le hx.le (by positivity)
      _ ≤ 1 / (10:ℝ)^r := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc
          _ = (12:ℝ) * 2800^r := by
            rw [show (2800:ℝ) = 280 * 10 by norm_num, mul_pow]
            ring
          _ ≤ _ := hpow
      _ ≤ _ := div_le_div_of_nonneg_right hv (by positivity)
  obtain ⟨z, hz⟩ := hint
  have hzp : (0:ℝ) < z := by rw [← hz]; positivity
  have hzl : (z:ℝ) < 1 := by
    rw [← hz]
    calc
      _ ≤ (L:ℝ) * ((v:ℝ)/10^r + (v:ℝ)/10^r) :=
        mul_le_mul_of_nonneg_left (add_le_add hju hcx) (by positivity)
      _ = 2 * (L:ℝ) * v / 10^r := by ring
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast hb
  have hp : (0:ℤ) < z := by exact_mod_cast hzp
  have hl : z < 1 := by exact_mod_cast hzl
  omega

end Cert

/- Unconditional separation of powers of two and three -/
namespace Cert

/-- A linear form in log 2 and log 3 cannot be too small on the positive side. -/
theorem logLarge (N v : ℕ) (hv : 10000 < v) (hlt : v < N) (hle : N ≤ 2*v)
    (hx : 0 < (N:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3) :
    2 / (2:ℝ)^v ≤ (N:ℝ)*Real.log 2 - (v:ℝ)*Real.log 3 := by
  by_contra! hxu
  obtain ⟨r,L,he,hr,hrv,hL,hb,hd⟩ := denomBound v hv
  obtain ⟨F,c,hc,hcu,hF,hi⟩ := (auxSp r).primitive hd
  have hq : auxQ r (-3) = 6 * 280^r := by norm_num [auxQ, poly]
  rw [hq] at hcu
  obtain ⟨⟨hp,hpu⟩,⟨hq',hqu⟩⟩ := slopes r he F hF
  have hn : (N:ℝ) ≤ 2*(v:ℝ) := by exact_mod_cast hle
  have hvn : (v:ℝ) < N := by exact_mod_cast hlt
  have ha := sub_nonneg.mpr hn
  have hpos := sub_pos.mpr hvn
  refine endBound r L v hr hrv hL hb _ c _ ?_ ?_ hc hcu hx hxu (integralCombination N v L F c hi)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hp.le) (mul_pos hpos hq')
  · refine (add_le_add (mul_le_mul_of_nonneg_left hpu ha)
      (mul_le_mul_of_nonneg_left hqu hpos.le)).trans ?_
    exact le_of_eq (by ring)

/-- The separation estimate needed in the ascending-index test. -/
theorem gap (n v : ℕ) (hn : 1 ≤ n) (hv : 1 ≤ v)
    (hlt : (3:ℤ)^v < 2^(n+v)) : (3:ℤ)^v + 2^n ≤ 2^(n+v)+1 :=
  gapFromLog logLarge n v hn hv hlt

end Cert

/- Identification of the rows and proof of the permutation statement -/
namespace Cert

noncomputable def A (n k : ℕ) : ℤ := entry n (a n) k
abbrev P (m : ℕ) : Prop := 1 ≤ m ∧ m < S m

lemma exactPower (i j : ℕ) (z : ℤ) (hz : Odd z) :
    (2:ℤ)^i ∣ 2^j*z ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hlt
    have hd : (2:ℤ)^(j+1) ∣ 2^j*z :=
      dvd_trans (pow_dvd_pow 2 (show j+1 ≤ i by omega)) h
    obtain ⟨c,hc⟩ := hd
    rw [pow_succ, mul_assoc] at hc
    have hh := mul_left_cancel₀ (show (2:ℤ)^j ≠ 0 by positivity) hc
    obtain ⟨b,hb⟩ := hz
    omega
  · intro h
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _

lemma rowVal (x : ℤ) (i n v w : ℕ) (hi : 1 ≤ i) (hv : 1 ≤ v) (hw : Odd w)
    (hx : 6*x-4 = 2^n*(2^v*(w:ℤ)-1)) (hpos : 1 ≤ x) :
    (∃ k : ℕ, 1 ≤ k ∧ A i k = x) ↔ i = n ∧ a n < n+v := by
  change (∃ k : ℕ, 1 ≤ k ∧ entry i (a i) k = x) ↔ _
  rw [row i (a i) hi (a_ge i) x, and_iff_right hpos]
  have hw' : Odd (w:ℤ) := by exact_mod_cast hw
  have hs : 6*x-4+2^n = 2^(n+v)*(w:ℤ) := by rw [hx, pow_add]; ring
  have hd : (2:ℤ)^(a n+1) ∣ 6*x-4+2^n ↔ a n < n+v := by
    rw [hs, exactPower _ _ _ hw']
    omega
  constructor
  · intro h
    have ht : (2:ℤ)^(i+1) ∣ 6*x-4+2^i :=
      dvd_trans (pow_dvd_pow 2 (by have := a_ge i; omega)) h
    obtain ⟨c,hc⟩ := ht
    rw [pow_succ] at hc
    have hy : 6*x-4 = 2^i*(2*c-1) := by linarith
    have hz : Odd ((2:ℤ)^v*w-1) := by
      refine ⟨2^(v-1)*(w:ℤ)-1, ?_⟩
      have he : (2:ℤ)^v = 2*2^(v-1) := by rw [← pow_succ', Nat.sub_add_cancel hv]
      rw [he]; ring
    have hil : i ≤ n := (exactPower i n _ hz).mp (by rw [← hx,hy]; exact dvd_mul_right _ _)
    have hnl : n ≤ i := (exactPower n i (2*c-1) ⟨c-1, by ring⟩).mp
      (by rw [← hy,hx]; exact dvd_mul_right _ _)
    have heq := le_antisymm hil hnl
    subst i
    exact ⟨rfl,hd.mp h⟩
  · rintro ⟨rfl,h⟩
    exact hd.mpr h

theorem ascent (m n v w : ℕ) (hn : 1 ≤ n) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hx : 6*(m:ℤ)-4 = 2^n*(2^v*(w:ℤ)-1)) (hy : 6*(S m:ℤ) = 3+3^v*(w:ℤ)) :
    m < S m ↔ a n < n+v := by
  rw [threshold]
  have hdiff : 6*(S m:ℤ)-6*(m:ℤ) = (3^v-2^(n+v))*(w:ℤ)+2^n-1 := by
    rw [pow_add]; linarith
  have hp : (1:ℤ) ≤ 2^n := by exact_mod_cast Nat.one_le_pow n 2 (by decide)
  have hw' : (1:ℤ) ≤ w := by omega
  constructor
  · intro h
    by_contra hle
    have hne : (3:ℤ)^v ≠ 2^(n+v) := by
      have ho : Odd ((3:ℤ)^v) := Odd.pow (by exact ⟨1,rfl⟩ : Odd (3:ℤ))
      obtain ⟨b,hb⟩ := ho
      have he : (2:ℤ)^(n+v) = 2*2^(n+v-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      omega
    have hl : (3:ℤ)^v < 2^(n+v) := by omega
    have hg := gap n v hn hv hl
    have hm := mul_le_mul_of_nonpos_left hw' (sub_nonpos.mpr hl.le)
    omega
  · intro h
    have hm := mul_pos (sub_pos.mpr h) (show (0:ℤ) < w by omega)
    omega

theorem permutation :
    (∀ p q : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → 1 ≤ q.1 → 1 ≤ q.2 →
      A p.1 p.2 = A q.1 q.2 → p = q) ∧
    {x : ℤ | ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ A n k = x} =
      {x : ℤ | ∃ m : ℕ, P m ∧ x = (m : ℤ)} := by
  have pos (i k : ℕ) (hi : 1 ≤ i) (hk : 1 ≤ k) : 1 ≤ A i k :=
    ((row i (a i) hi (a_ge i) (A i k)).mp ⟨k,hk,rfl⟩).1
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩ hi hk hj hl h
    simp only at hi hk hj hl h ⊢
    have hp := pos i k hi hk
    let m := (A i k).toNat
    have hm : 1 ≤ m := by unfold m; omega
    have he : (m:ℤ) = A i k := by unfold m; omega
    obtain ⟨n,v,w,_,hv,_,hw,hx,_⟩ := decomp m hm
    rw [he] at hx
    have h1 := ((rowVal _ i n v w hi hv hw hx hp).mp ⟨k,hk,rfl⟩).1
    have h2 := ((rowVal _ j n v w hj hv hw hx hp).mp ⟨l,hl,h.symm⟩).1
    subst i; subst j
    have hkl := unique_col n (a n) k l hi (a_ge n) h
    rw [hkl]
  · ext x
    constructor
    · rintro ⟨i,k,hi,hk,rfl⟩
      have hp := pos i k hi hk
      let m := (A i k).toNat
      have hm : 1 ≤ m := by unfold m; omega
      have he : (m:ℤ) = A i k := by unfold m; omega
      obtain ⟨n,v,w,hn,hv,hw,ho,hx,hy⟩ := decomp m hm
      refine ⟨m,⟨hm,(ascent m n v w hn hv hw hx hy).mpr ?_⟩,he.symm⟩
      exact ((rowVal _ i n v w hi hv ho hx (by omega)).mp ⟨k,hk,he.symm⟩).2
    · rintro ⟨m,⟨hm,h⟩,rfl⟩
      obtain ⟨n,v,w,hn,hv,hw,ho,hx,hy⟩ := decomp m hm
      have ht := (ascent m n v w hn hv hw hx hy).mp h
      obtain ⟨k,hk,he⟩ := (rowVal _ n n v w hn hv ho hx (by omega)).mpr ⟨rfl,ht⟩
      exact ⟨n,k,hn,hk,he⟩

end Cert

theorem OMA.rootSolution_oeis_a254311 : type_of% @OMA.S_oeis_a254311.main := by
  exact Cert.permutation

-- Step proof (proverF2r for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_oeis_a254311_R1.H2 :=
  OMA.rootSolution_oeis_a254311.2
