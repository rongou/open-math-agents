import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.Chebyshev

-- Step Erdos396.erdos_396.R6.H2.R1.H1.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R1.H1.R1.H2.R2.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R1.H1.R1.H2.R1.H1.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R6.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean

/-! A uniform reciprocal-prime bound from geometric intervals. -/

open Finset Nat Real

private noncomputable def mass (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, (1 : ℝ) / p

private lemma splitBand (f : ℕ → ℝ) {x y : ℕ} (h : x ≤ y) :
    (∑ p ∈ (range (y+1)).filter Nat.Prime, f p) =
    (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) +
    ∑ p ∈ (range (y+1)).filter (fun p => p.Prime ∧ x < p), f p := by
  classical
  rw [← sum_union]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, mem_range]
    by_cases hp : p.Prime <;> simp [hp] <;> omega
  · rw [disjoint_left]
    simp only [mem_filter, mem_range]
    omega

private lemma monoMass : Monotone mass := by
  intro x y h
  unfold mass
  rw [splitBand _ h]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

private lemma thetaNat (n : ℕ) : Chebyshev.theta n =
    ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log p := by
  simp [Chebyshev.theta_eq_sum_Icc, range_succ_eq_Icc_zero]

private lemma block (k : ℕ) (hk : 8 ≤ k) :
    1 / (16 * (k+1 : ℕ) : ℝ) ≤ mass (16^(k+1)) - mass (16^k) := by
  have hsize : 64 * ((k+1:ℕ):ℝ) ≤ (4:ℝ)^(k+1) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      push_cast at *
      linarith
  let x := 16^k
  let y := 16^(k+1)
  have hxy : x ≤ y := Nat.pow_le_pow_right (by decide) (by omega)
  have hy : (y : ℝ) = (16:ℝ)^(k+1) := by simp [y]
  have hx : (x : ℝ)*16 = y := by simp [x,y,pow_succ]
  have hlog : Real.log (y : ℝ) = (k+1 : ℕ) * (4 * Real.log 2) := by
    rw [hy, Real.log_pow, show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  have hsqrt : Real.sqrt y = (4:ℝ)^(k+1) := by
    rw [hy, show (16:ℝ) = 4^2 by norm_num, ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hsquare : ((4:ℝ)^(k+1))^2 = y := by rw [← hsqrt, Real.sq_sqrt (by positivity)]
  have herr := mul_le_mul_of_nonneg_right hsize (show 0 ≤ (4:ℝ)^(k+1) by positivity)
  have herr' : 64 * ((k+1:ℕ):ℝ) * (4:ℝ)^(k+1) ≤ y := by nlinarith only [herr, hsquare]
  have hlog2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hypos : (1:ℝ) ≤ y := by rw [hy]; exact one_le_pow₀ (by norm_num)
  have hlogplus : Real.log ((y:ℝ)+1) ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have ht := Chebyshev.theta_ge y
  have hu := Chebyshev.theta_le_log4_mul_x (x := (x:ℝ)) (by positivity)
  rw [h4] at hu
  rw [hsqrt,hlog] at ht
  rw [hlog] at hlogplus
  have hroot : 1 ≤ (4:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
  have hsmall := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 64 * ((k+1:ℕ):ℝ) by positivity)
  have hmain : (y:ℝ) * Real.log 2 / 2 ≤ Chebyshev.theta y - Chebyshev.theta x := by
    have he : (x:ℝ)*16*Real.log 2 = (y:ℝ)*Real.log 2 := by rw [hx]
    have hp : 0 ≤ (y:ℝ)*Real.log 2 := by positivity
    linarith only [hp,ht,hu,hlogplus,mul_le_mul_of_nonneg_right herr' hlog2.le,
      mul_le_mul_of_nonneg_right hsmall hlog2.le, he,
      show Real.log 2 ≤ ((k+1:ℕ):ℝ) * Real.log 2 by
        apply le_mul_of_one_le_left hlog2.le; exact_mod_cast Nat.le_add_left 1 k]
  rw [thetaNat y, thetaNat x, splitBand _ hxy, add_sub_cancel_left] at hmain
  have hbound : ∀ p ∈ (range (y+1)).filter (fun p => p.Prime ∧ x < p),
      Real.log p ≤ ((y:ℝ) * Real.log y) * (1 / (p:ℝ)) := by
    intro p hp
    obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
    have hp' : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hpy : (p:ℝ) ≤ y := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hr)
    rw [mul_one_div, le_div_iff₀ hp']
    calc
      Real.log p * p ≤ Real.log y * y := mul_le_mul (Real.log_le_log hp' hpy) hpy hp'.le (Real.log_nonneg hypos)
      _ = _ := mul_comm ..
  have hb := hmain.trans (sum_le_sum hbound)
  rw [← mul_sum, hlog] at hb
  change _ ≤ mass y - mass x
  unfold mass
  rw [splitBand _ hxy, add_sub_cancel_left]
  apply (div_le_iff₀ (by positivity)).2
  by_contra! bad
  have := mul_lt_mul_of_pos_right bad (show 0 < (y:ℝ) * Real.log 2 by positivity)
  nlinarith only [this,hb,show 0 < (y:ℝ) * Real.log 2 by positivity]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro s hs
  refine ⟨1/64, by norm_num, (16^8)^(2*s), ?_⟩
  intro T hT
  let r := Nat.nthRoot (2*s) T
  let m := Nat.log 16 r
  have hr : 16^8 ≤ r := (le_nthRoot_iff (by omega : 2*s ≠ 0)).2 hT
  have hm : 8 ≤ m := Nat.le_log_of_pow_le (by decide) hr
  have hlow : r ≤ 16^(m+1) := (Nat.lt_pow_succ_log_self (by decide) r).le
  have hhigh : 16^(2*m) ≤ Nat.nthRoot s T := by
    apply (le_nthRoot_iff (by omega)).2
    rw [mul_comm 2 m, pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 16 (by omega : r ≠ 0)) _).trans
      (pow_nthRoot_le (Or.inl (by omega)))
  have steps (i : ℕ) (hi : m+1+i ≤ 2*m) :
      (i:ℝ) / (32*m) ≤ mass (16^(m+1+i)) - mass (16^(m+1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ih' := ih (by omega)
      have hb := block (m+1+i) (by omega)
      have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hd : (16:ℝ) * ((m+1+i+1 : ℕ):ℝ) ≤ 32*m := by
        exact_mod_cast (by omega : 16*(m+1+i+1) ≤ 32*m)
      have hrec := one_div_le_one_div_of_le (by positivity) hd
      push_cast at *
      rw [add_div, ← Nat.add_assoc (m+1) i 1]
      linarith
  have h := steps (m-1) (by omega)
  rw [show m+1+(m-1) = 2*m by omega, Nat.cast_sub (by omega : 1 ≤ m)] at h
  norm_num only [Nat.cast_one] at h
  have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc : (1:ℝ)/64 ≤ ((m:ℝ)-1)/(32*m) := by
    apply (le_div_iff₀ (by positivity)).2
    have : (8:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have htotal : (1:ℝ)/64 ≤ mass (Nat.nthRoot s T) - mass r := by
    linarith [monoMass hlow, monoMass hhigh]
  have hle : r ≤ Nat.nthRoot s T :=
    hlow.trans ((Nat.pow_le_pow_right (by decide) (by omega : m+1 ≤ 2*m)).trans hhigh)
  unfold mass at htotal
  rwa [splitBand _ hle, add_sub_cancel_left] at htotal
