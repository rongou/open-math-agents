import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2

/-! Kernel-verified proof of Lagarias's inequality for `1 < n ≤ 5040`. -/

-- Step RiemannHypothesis.lagarias_criterion.R1.H1.R2.H1
-- Credit: @pankajarm

namespace LagariasFinite5040

open Real
open scoped ArithmeticFunction.sigma

private def S : ℕ := 1000000

private def hNat : ℕ → ℕ
  | 0 => 0
  | n + 1 => hNat n + S / (n + 1)

private def ePow : ℕ → ℕ
  | 0 => S
  | q + 1 => ePow q * 2718281 / S

private def rhsLo (h : ℕ) : ℕ :=
  let q := h / S
  let r := h % S
  let r2 := r * r / S
  let r3 := r2 * r / S
  let r4 := r3 * r / S
  let expR := S + r + r2 / 2 + r3 / 6 + r4 / 24
  let expH := ePow q * expR / S
  let kt :=
    if h ≥ 8 * S then (3, 8 * S)
    else if h ≥ 4 * S then (2, 4 * S)
    else if h ≥ 2 * S then (1, 2 * S)
    else (0, S)
  let u := (h - kt.2) * S / (h + kt.2)
  let logH := kt.1 * 693147 + 2 * u
  h + expH * logH / S

private def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 0)
  | fuel + 1, n =>
    if n % p == 0 then
      let r := stripPow p fuel (n / p)
      (r.1, r.2 + 1)
    else (n, 0)

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => sigmaPow p k * p + 1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private def stripList : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], m, acc => (m, acc)
  | p :: ps, m, acc =>
    let r := stripPow p 13 m
    stripList ps r.1 (acc * sigmaPow p r.2)

private def sigmaFast (n : ℕ) : ℕ :=
  let r := stripList smallPrimes n 1
  if r.1 == 1 then r.2 else r.2 * (r.1 + 1)

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, n, hPrev =>
    let hCur := hPrev + S / n
    if sigmaFast n * S < rhsLo hCur then
      checkRange count (n + 1) hCur
    else false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checkRange_5040 : checkRange 5039 2 (hNat 1) = true := by
  decide +kernel

private lemma checkRange_spec (count n : ℕ) (hn : 1 ≤ n)
    (h : checkRange count n (hNat (n - 1)) = true) :
    ∀ k : ℕ, n ≤ k → k < n + count → sigmaFast k * S < rhsLo (hNat k) := by
  induction count generalizing n with
  | zero =>
    intro k hk1 hk2
    omega
  | succ count ih =>
    unfold checkRange at h
    have hEq : hNat (n - 1) + S / n = hNat n := by
      cases n with
      | zero => omega
      | succ m => rfl
    rw [hEq] at h
    dsimp only at h
    split_ifs at h with hlt
    intro k hk1 hk2
    by_cases hkn : k = n
    · subst hkn
      exact hlt
    · have hih := ih (n + 1) (by omega) (by simpa using h)
      exact hih k (by omega) (by omega)

private lemma nat_div_cast_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma hNat_le_harmonic (n : ℕ) :
    (hNat n : ℝ) / (S : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero =>
    simp [hNat, harmonic]
  | succ n ih =>
    rw [hNat, harmonic_succ]
    push_cast
    rw [add_div]
    have hstep : ((S / (n + 1) : ℕ) : ℝ) / (S : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by
      have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hS, inv_mul_eq_div]
      simpa only [Nat.cast_add, Nat.cast_one] using nat_div_cast_le S (n + 1) (Nat.succ_pos n)
    linarith

private lemma hNat_ge_S (n : ℕ) (hn : 1 ≤ n) : S ≤ hNat n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [hNat, S]
    | succ k =>
      rw [hNat]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)

private lemma ePow_le_exp (q : ℕ) : (ePow q : ℝ) / (S : ℝ) ≤ Real.exp (q : ℝ) := by
  induction q with
  | zero =>
    simp [ePow, S]
  | succ q ih =>
    rw [ePow, Nat.cast_add, Nat.cast_one, Real.exp_add]
    have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
    have he1 : (2718281 : ℝ) / (S : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      norm_num [S] at this ⊢
      linarith
    have h1 : ((ePow q * 2718281 / S : ℕ) : ℝ) / (S : ℝ) ≤
        ((ePow q : ℝ) / (S : ℝ)) * ((2718281 : ℝ) / (S : ℝ)) := by
      have hd := nat_div_cast_le (ePow q * 2718281) S (by decide : 0 < S)
      push_cast at hd
      calc ((ePow q * 2718281 / S : ℕ) : ℝ) / (S : ℝ)
          ≤ ((ePow q : ℝ) * 2718281 / (S : ℝ)) / (S : ℝ) := by gcongr
        _ = ((ePow q : ℝ) / (S : ℝ)) * (2718281 / (S : ℝ)) := by ring
    calc ((ePow q * 2718281 / S : ℕ) : ℝ) / (S : ℝ)
        ≤ ((ePow q : ℝ) / (S : ℝ)) * ((2718281 : ℝ) / (S : ℝ)) := h1
      _ ≤ Real.exp (q : ℝ) * Real.exp 1 := by gcongr

private lemma taylor4_le_exp (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
  norm_num at h
  linarith

private lemma two_sub_div_add_le_log (y : ℝ) (hy : 1 ≤ y) :
    2 * (y - 1) / (y + 1) ≤ Real.log y := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hcont : ContinuousOn g (Set.Ici 1) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    exact ((Real.continuousAt_log ht0).sub
      ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.add continuousAt_const) ht1)).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt g (1 / t - 4 / (t + 1) ^ 2) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hnum : HasDerivAt (fun u : ℝ => 2 * (u - 1)) 2 t := by
      simpa using (hasDerivAt_id t |>.sub_const 1).const_mul 2
    have hden : HasDerivAt (fun u : ℝ => u + 1) 1 t := by
      simpa using (hasDerivAt_id t).add_const 1
    have hquot := hnum.div hden ht1
    refine (hlog.sub hquot).congr_deriv ?_
    field_simp [ht0, ht1]
    ring
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    · exact fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Ici] at ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht1 : 0 < t + 1 := by linarith
      have hdiff : 1 / t - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
        field_simp [ht0.ne', ht1.ne']
        ring
      rw [hdiff]
      positivity
  have h1 : g 1 ≤ g y := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h1
  dsimp only [g] at h1
  linarith

private lemma rhsLo_le_real (h : ℕ) (hh : S ≤ h) :
    (rhsLo h : ℝ) / (S : ℝ) ≤ (h : ℝ) / (S : ℝ) +
      Real.exp ((h : ℝ) / (S : ℝ)) * Real.log ((h : ℝ) / (S : ℝ)) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hSnat : 0 < S := by decide
  unfold rhsLo
  dsimp only
  set q := h / S
  set r := h % S
  set r2 := r * r / S
  set r3 := r2 * r / S
  set r4 := r3 * r / S
  set expR := S + r + r2 / 2 + r3 / 6 + r4 / 24
  set expH := ePow q * expR / S
  set kt :=
    if h ≥ 8 * S then (3, 8 * S)
    else if h ≥ 4 * S then (2, 4 * S)
    else if h ≥ 2 * S then (1, 2 * S)
    else (0, S)
  set u := (h - kt.2) * S / (h + kt.2)
  set logH := kt.1 * 693147 + 2 * u
  let x : ℝ := (r : ℝ) / (S : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hr2 : (r2 : ℝ) / (S : ℝ) ≤ x ^ 2 := by
    have hd := nat_div_cast_le (r * r) S hSnat
    push_cast at hd
    calc (r2 : ℝ) / (S : ℝ) ≤ ((r : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
      _ = x ^ 2 := by dsimp only [x]; ring
  have hr3 : (r3 : ℝ) / (S : ℝ) ≤ x ^ 3 := by
    have hd := nat_div_cast_le (r2 * r) S hSnat
    push_cast at hd
    calc (r3 : ℝ) / (S : ℝ) ≤ ((r2 : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
      _ = ((r2 : ℝ) / (S : ℝ)) * x := by dsimp only [x]; ring
      _ ≤ x ^ 2 * x := by gcongr
      _ = x ^ 3 := by ring
  have hr4 : (r4 : ℝ) / (S : ℝ) ≤ x ^ 4 := by
    have hd := nat_div_cast_le (r3 * r) S hSnat
    push_cast at hd
    calc (r4 : ℝ) / (S : ℝ) ≤ ((r3 : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
      _ = ((r3 : ℝ) / (S : ℝ)) * x := by dsimp only [x]; ring
      _ ≤ x ^ 3 * x := by gcongr
      _ = x ^ 4 := by ring
  have hexpR : (expR : ℝ) / (S : ℝ) ≤ Real.exp x := by
    have hd2 : ((r2 / 2 : ℕ) : ℝ) ≤ (r2 : ℝ) / 2 := nat_div_cast_le r2 2 (by decide)
    have hd3 : ((r3 / 6 : ℕ) : ℝ) ≤ (r3 : ℝ) / 6 := nat_div_cast_le r3 6 (by decide)
    have hd4 : ((r4 / 24 : ℕ) : ℝ) ≤ (r4 : ℝ) / 24 := nat_div_cast_le r4 24 (by decide)
    have hsum : (expR : ℝ) / (S : ℝ) ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      dsimp only [expR]
      push_cast
      rw [add_div, add_div, add_div, add_div, div_self hSpos.ne']
      have h2 : ((r2 / 2 : ℕ) : ℝ) / (S : ℝ) ≤ x ^ 2 / 2 := by
        calc ((r2 / 2 : ℕ) : ℝ) / (S : ℝ) ≤ ((r2 : ℝ) / 2) / (S : ℝ) := by gcongr
          _ = ((r2 : ℝ) / (S : ℝ)) / 2 := by ring
          _ ≤ x ^ 2 / 2 := by gcongr
      have h3 : ((r3 / 6 : ℕ) : ℝ) / (S : ℝ) ≤ x ^ 3 / 6 := by
        calc ((r3 / 6 : ℕ) : ℝ) / (S : ℝ) ≤ ((r3 : ℝ) / 6) / (S : ℝ) := by gcongr
          _ = ((r3 : ℝ) / (S : ℝ)) / 6 := by ring
          _ ≤ x ^ 3 / 6 := by gcongr
      have h4 : ((r4 / 24 : ℕ) : ℝ) / (S : ℝ) ≤ x ^ 4 / 24 := by
        calc ((r4 / 24 : ℕ) : ℝ) / (S : ℝ) ≤ ((r4 : ℝ) / 24) / (S : ℝ) := by gcongr
          _ = ((r4 : ℝ) / (S : ℝ)) / 24 := by ring
          _ ≤ x ^ 4 / 24 := by gcongr
      dsimp only [x] at h2 h3 h4 ⊢
      linarith
    exact hsum.trans (taylor4_le_exp x hx0)
  have hqr : (q : ℝ) + x = (h : ℝ) / (S : ℝ) := by
    have hdiv : h = q * S + r := by
      have := Nat.div_add_mod h S
      dsimp only [q, r]
      linarith
    have hdivR : (h : ℝ) = (q : ℝ) * (S : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    dsimp only [x]
    rw [hdivR, add_div, mul_div_cancel_right₀ _ hSpos.ne']
  have hexpH : (expH : ℝ) / (S : ℝ) ≤ Real.exp ((h : ℝ) / (S : ℝ)) := by
    have hd := nat_div_cast_le (ePow q * expR) S hSnat
    push_cast at hd
    rw [← hqr, Real.exp_add]
    calc (expH : ℝ) / (S : ℝ)
        ≤ ((ePow q : ℝ) * (expR : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
      _ = ((ePow q : ℝ) / (S : ℝ)) * ((expR : ℝ) / (S : ℝ)) := by ring
      _ ≤ Real.exp (q : ℝ) * Real.exp x := by
          gcongr
          exact ePow_le_exp q
  have hkt_props : kt.2 = 2 ^ kt.1 * S ∧ kt.2 ≤ h := by
    dsimp only [kt]
    split_ifs <;> simp only <;> constructor <;> norm_num <;> omega
  have hkt2_pos : (0 : ℝ) < (kt.2 : ℝ) := by
    rw [hkt_props.1]
    push_cast
    positivity
  have hlogH : (logH : ℝ) / (S : ℝ) ≤ Real.log ((h : ℝ) / (S : ℝ)) := by
    have hln2 : (693147 : ℝ) / (S : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      norm_num [S] at this ⊢
      linarith
    have hht : (1 : ℝ) ≤ (h : ℝ) / (kt.2 : ℝ) := by
      rw [one_le_div hkt2_pos]
      exact_mod_cast hkt_props.2
    have hu : (u : ℝ) / (S : ℝ) ≤ ((h : ℝ) - (kt.2 : ℝ)) / ((h : ℝ) + (kt.2 : ℝ)) := by
      have hd := nat_div_cast_le ((h - kt.2) * S) (h + kt.2) (by omega)
      have hsub : ((h - kt.2 : ℕ) : ℝ) = (h : ℝ) - (kt.2 : ℝ) := Nat.cast_sub hkt_props.2
      rw [Nat.cast_mul, Nat.cast_add, hsub] at hd
      calc (u : ℝ) / (S : ℝ)
          ≤ (((h : ℝ) - (kt.2 : ℝ)) * (S : ℝ) / ((h : ℝ) + (kt.2 : ℝ))) / (S : ℝ) := by gcongr
        _ = ((h : ℝ) - (kt.2 : ℝ)) / ((h : ℝ) + (kt.2 : ℝ)) := by
            field_simp [hSpos.ne']
    have h2u : 2 * ((u : ℝ) / (S : ℝ)) ≤ Real.log ((h : ℝ) / (kt.2 : ℝ)) := by
      have hratio : 2 * ((h : ℝ) / (kt.2 : ℝ) - 1) / ((h : ℝ) / (kt.2 : ℝ) + 1) =
          2 * (((h : ℝ) - (kt.2 : ℝ)) / ((h : ℝ) + (kt.2 : ℝ))) := by
        have hsum_pos : (0 : ℝ) < (h : ℝ) + (kt.2 : ℝ) := by linarith
        field_simp [hkt2_pos.ne', hsum_pos.ne']
      calc 2 * ((u : ℝ) / (S : ℝ))
          ≤ 2 * (((h : ℝ) - (kt.2 : ℝ)) / ((h : ℝ) + (kt.2 : ℝ))) := by gcongr
        _ = 2 * ((h : ℝ) / (kt.2 : ℝ) - 1) / ((h : ℝ) / (kt.2 : ℝ) + 1) := hratio.symm
        _ ≤ Real.log ((h : ℝ) / (kt.2 : ℝ)) := two_sub_div_add_le_log _ hht
    have hsplit : Real.log ((h : ℝ) / (S : ℝ)) =
        (kt.1 : ℝ) * Real.log 2 + Real.log ((h : ℝ) / (kt.2 : ℝ)) := by
      have hktR : (kt.2 : ℝ) = (2 : ℝ) ^ kt.1 * (S : ℝ) := by exact_mod_cast hkt_props.1
      have hpos : (0 : ℝ) < (h : ℝ) := by
        have : (0 : ℝ) < (S : ℝ) := hSpos
        have : (S : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      rw [hktR, Real.log_div hpos.ne' hSpos.ne',
        Real.log_div hpos.ne' (by positivity),
        Real.log_mul (by positivity) hSpos.ne', Real.log_pow]
      ring
    rw [hsplit]
    dsimp only [logH]
    push_cast
    rw [add_div, mul_div_assoc, mul_div_assoc]
    have hkterm : (kt.1 : ℝ) * (693147 / (S : ℝ)) ≤ (kt.1 : ℝ) * Real.log 2 := by gcongr
    linarith
  have hprod : ((expH * logH / S : ℕ) : ℝ) / (S : ℝ) ≤
      Real.exp ((h : ℝ) / (S : ℝ)) * Real.log ((h : ℝ) / (S : ℝ)) := by
    have hd := nat_div_cast_le (expH * logH) S hSnat
    push_cast at hd
    calc ((expH * logH / S : ℕ) : ℝ) / (S : ℝ)
        ≤ ((expH : ℝ) * (logH : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
      _ = ((expH : ℝ) / (S : ℝ)) * ((logH : ℝ) / (S : ℝ)) := by ring
      _ ≤ Real.exp ((h : ℝ) / (S : ℝ)) * Real.log ((h : ℝ) / (S : ℝ)) := by
          gcongr
  push_cast
  rw [add_div]
  linarith

private lemma stripPow_spec (p fuel n : ℕ) (hp : 2 ≤ p) (hn : 0 < n) (hlt : n < 2 ^ fuel) :
    (stripPow p fuel n).1 * p ^ (stripPow p fuel n).2 = n ∧
    ¬ (p ∣ (stripPow p fuel n).1) ∧
    0 < (stripPow p fuel n).1 ∧
    (stripPow p fuel n).1 ≤ n := by
  induction fuel generalizing n with
  | zero =>
    simp at hlt
    omega
  | succ fuel ih =>
    unfold stripPow
    by_cases hd : n % p == 0
    · rw [if_pos hd]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_lt : n / p < 2 ^ fuel := by
        have hmul : 2 * (n / p) ≤ n := by
          calc 2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp
            _ = n := Nat.mul_div_cancel' hdvd
        rw [pow_succ'] at hlt
        omega
      obtain ⟨heq, hnd, hpos, hle⟩ := ih (n / p) hdiv_pos hdiv_lt
      refine ⟨?_, hnd, hpos, hle.trans (Nat.div_le_self n p)⟩
      dsimp only
      rw [pow_succ, ← mul_assoc, heq, Nat.div_mul_cancel hdvd]
    · rw [if_neg hd]
      have hnd : ¬ p ∣ n := fun h => hd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨by simp, hnd, hn, le_rfl⟩

private lemma sigmaPow_eq_sum (p k : ℕ) :
    sigmaPow p k = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  induction k with
  | zero => simp [sigmaPow]
  | succ k ih =>
    rw [sigmaPow, ih, Finset.sum_mul, Finset.sum_range_succ' (fun i => p ^ i) (k + 1)]
    simp only [pow_zero, pow_succ]

private lemma sigmaPow_eq (p : ℕ) (hp : p.Prime) (k : ℕ) :
    sigmaPow p k = σ 1 (p ^ k) := by
  rw [sigmaPow_eq_sum, ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private lemma stripList_spec (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime)
    (n acc : ℕ) (hn : 0 < n) (hlt : n < 2 ^ 13) :
    let r := stripList ps n acc
    0 < r.1 ∧ r.1 ≤ n ∧ r.1 ∣ n ∧ (∀ p ∈ ps, ¬ p ∣ r.1) ∧ acc * σ 1 n = r.2 * σ 1 r.1 := by
  induction ps generalizing n acc with
  | nil =>
    exact ⟨hn, le_rfl, dvd_rfl, by simp, rfl⟩
  | cons p ps ih =>
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    obtain ⟨heq, hnd, hm_pos, hm_le⟩ := stripPow_spec p 13 n hp.two_le hn hlt
    set m := (stripPow p 13 n).1
    set k := (stripPow p 13 n).2
    have hmdvd : m ∣ n := ⟨p ^ k, heq.symm⟩
    have hcop : Nat.Coprime m (p ^ k) :=
      (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right k
    have hsig : σ 1 n = σ 1 (p ^ k) * σ 1 m := by
      rw [← heq, mul_comm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop.symm]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hps' m (acc * sigmaPow p k) hm_pos (lt_of_le_of_lt hm_le hlt)
    refine ⟨h1, h2.trans hm_le, h3.trans hmdvd, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact fun hd => hnd (hd.trans h3)
      · exact h4 q hq'
    · rw [hsig, ← sigmaPow_eq p hp k, ← mul_assoc]
      exact h5

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide

private lemma prime_mem_smallPrimes (q : ℕ) (hq : q.Prime) (hle : q ≤ 70) :
    q ∈ smallPrimes := by
  have hdec : ∀ m : Fin 71, m.val.Prime → m.val ∈ smallPrimes := by decide
  exact hdec ⟨q, by omega⟩ hq

private lemma sigmaFast_eq (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 5040) :
    sigmaFast n = σ 1 n := by
  have hlt : n < 2 ^ 13 := by omega
  obtain ⟨hpos, hle, _, hnd, hsig⟩ :=
    stripList_spec smallPrimes smallPrimes_prime n 1 (by omega) hlt
  rw [one_mul] at hsig
  unfold sigmaFast
  set r := stripList smallPrimes n 1
  by_cases hr1 : r.1 = 1
  · have hbeq : (r.1 == 1) = true := beq_iff_eq.mpr hr1
    rw [if_pos hbeq, hsig, hr1]
    simp
  · have hbeq : (r.1 == 1) = false := beq_false_of_ne hr1
    rw [if_neg (by simp [hbeq]), hsig]
    have hprime : r.1.Prime := by
      by_contra hnp
      have hmin_prime : r.1.minFac.Prime := Nat.minFac_prime hr1
      have hmin_dvd : r.1.minFac ∣ r.1 := Nat.minFac_dvd r.1
      have hmin_sq : r.1.minFac ^ 2 ≤ r.1 := Nat.minFac_sq_le_self hpos hnp
      have hmin_le : r.1.minFac ≤ 70 := by
        by_contra hgt
        have : 71 ^ 2 ≤ r.1.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      exact hnd r.1.minFac (prime_mem_smallPrimes _ hmin_prime hmin_le) hmin_dvd
    have hsig_p : σ 1 r.1 = r.1 + 1 := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors hprime,
        Finset.sum_pair hprime.ne_one.symm, add_comm]
    rw [hsig_p]

theorem lagarias_le_5040 : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2.H1 := by
  intro n hn1 hn2
  have hchk := checkRange_spec 5039 2 (by decide) checkRange_5040 n hn1 (by omega)
  rw [sigmaFast_eq n (by omega) hn2] at hchk
  have hSpos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have hlt1 : (ArithmeticFunction.sigma 1 n : ℝ) < (rhsLo (hNat n) : ℝ) / (S : ℝ) := by
    rw [lt_div_iff₀ hSpos]
    exact_mod_cast hchk
  have hgeS : S ≤ hNat n := hNat_ge_S n (by omega)
  have hlt2 := rhsLo_le_real (hNat n) hgeS
  have hH := hNat_le_harmonic n
  have h1le : (1 : ℝ) ≤ (hNat n : ℝ) / (S : ℝ) := by
    rw [one_le_div hSpos]
    exact_mod_cast hgeS
  have hlog_nonneg : 0 ≤ Real.log ((hNat n : ℝ) / (S : ℝ)) := Real.log_nonneg h1le
  have hmono : (hNat n : ℝ) / (S : ℝ) +
      Real.exp ((hNat n : ℝ) / (S : ℝ)) * Real.log ((hNat n : ℝ) / (S : ℝ)) ≤
      (harmonic n : ℝ) + Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
    have hexp_le : Real.exp ((hNat n : ℝ) / (S : ℝ)) ≤ Real.exp (harmonic n : ℝ) :=
      Real.exp_le_exp.mpr hH
    have hlog_le : Real.log ((hNat n : ℝ) / (S : ℝ)) ≤ Real.log (harmonic n : ℝ) :=
      Real.log_le_log (by linarith) hH
    have hprod_le :
        Real.exp ((hNat n : ℝ) / (S : ℝ)) * Real.log ((hNat n : ℝ) / (S : ℝ)) ≤
        Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
      mul_le_mul hexp_le hlog_le hlog_nonneg (Real.exp_pos _).le
    linarith
  exact lt_of_lt_of_le hlt1 (hlt2.trans hmono)

end LagariasFinite5040

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2.H1 :=
  LagariasFinite5040.lagarias_le_5040
