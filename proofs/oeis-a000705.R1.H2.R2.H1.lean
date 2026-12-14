import OMAReductions.R_oeis_a000705_R1_H2_R2
import Mathlib

-- Step oeis-a000705.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a000705.R1.H2.R2
-- Credit: @MatEE404
-- H1 (exponents at least 1/6) is the lemma no_large_collision of the merged reduction oeis-a000705.R1.H2.R3; its finite certificate is reused verbatim.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000705.R1.H2.R3.lean (via LTS Wiki)

namespace OMA.N1_a000705_large



/-- For `a ≥ 9`, the neighbor ratio is at most `10/9`. -/
lemma ratio_le_ten_ninth {a : ℕ} (ha : 9 ≤ a) :
    ((a : ℝ) + 1) / (a : ℝ) ≤ (10 : ℝ) / 9 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  rw [div_le_div_iff₀ ha0 (by norm_num : (0 : ℝ) < 9)]
  have ha9 : (9 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

/-- `(10/9)^6 < 2`, proved by comparing the integer powers `10^6` and `2 * 9^6`. -/
lemma ten_ninth_pow_six_lt_two : ((10 : ℝ) / 9) ^ (6 : ℕ) < 2 := by
  have hnat : (10 : ℕ) ^ 6 < 2 * 9 ^ 6 := by norm_num
  rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (9 : ℝ) ^ 6)]
  exact_mod_cast hnat

/-- Hence `10/9 < 2^(1/6)`. -/
lemma ten_ninth_lt_two_rpow_sixth : (10 : ℝ) / 9 < (2 : ℝ) ^ (1 / 6 : ℝ) := by
  have h6r : ((10 : ℝ) / 9) ^ ((6 : ℕ) : ℝ) < 2 := by
    simpa [Real.rpow_natCast] using ten_ninth_pow_six_lt_two
  have hinv : (1 / 6 : ℝ) = (((6 : ℕ) : ℝ))⁻¹ := by norm_num
  rw [hinv]
  exact (Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).2 h6r

/-- For every positive integer, `(a+1)/a = 1 + 1/a ≤ 2`. -/
lemma ratio_le_two {a : ℕ} (ha : 0 < a) : ((a : ℝ) + 1) / (a : ℝ) ≤ 2 := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.succ_le_of_lt ha)
  rw [div_le_iff₀ (by exact_mod_cast ha : (0 : ℝ) < a)]
  linarith

/-- There is no prime strictly between 61 and 67. -/
lemma no_prime_from_62_to_66 {p : ℕ} (hp : p.Prime) (hlo : 62 ≤ p) (hhi : p ≤ 66) : False := by
  interval_cases p
  · exact Nat.not_prime_of_mul_eq (by norm_num : 2 * 31 = 62) (by norm_num) (by norm_num) hp
  · exact Nat.not_prime_of_mul_eq (by norm_num : 7 * 9 = 63) (by norm_num) (by norm_num) hp
  · exact Nat.not_prime_of_mul_eq (by norm_num : 2 * 32 = 64) (by norm_num) (by norm_num) hp
  · exact Nat.not_prime_of_mul_eq (by norm_num : 5 * 13 = 65) (by norm_num) (by norm_num) hp
  · exact Nat.not_prime_of_mul_eq (by norm_num : 2 * 33 = 66) (by norm_num) (by norm_num) hp

/-- `64 = 2^6`, so the sixth root of 64 is 2. -/
lemma sixty_four_rpow_sixth : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
  have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
  have hinv : (1 / 6 : ℝ) = (6 : ℝ)⁻¹ := by norm_num
  rw [h64, hinv]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

lemma large_exponent_bounds {p a : ℕ} {ε : ℝ} (hp : p.Prime) (ha : 0 < a)
    (hε : (1/6 : ℝ) ≤ ε) (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) : p ≤ 61 ∧ a ≤ 8 := by
  have hp_one : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hmono : (p : ℝ) ^ (1 / 6 : ℝ) ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hp_one hε
  have htwo : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ (p : ℝ) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)
  have ha_le : a ≤ 8 := by
    by_contra ha_gt
    have ha9 : 9 ≤ a := by omega
    -- `(a+1)/a ≤ 10/9 < 2^(1/6) ≤ p^(1/6) ≤ p^ε`.
    have hlt : ((a : ℝ) + 1) / a < (p : ℝ) ^ ε := by
      calc
        ((a : ℝ) + 1) / a ≤ (10 : ℝ) / 9 := ratio_le_ten_ninth ha9
        _ < (2 : ℝ) ^ (1 / 6 : ℝ) := ten_ninth_lt_two_rpow_sixth
        _ ≤ (p : ℝ) ^ (1 / 6 : ℝ) := htwo
        _ ≤ (p : ℝ) ^ ε := hmono
    exact (ne_of_lt hlt) h.symm
  have hp_le : p ≤ 61 := by
    by_contra hp_gt
    have h62 : 62 ≤ p := by omega
    have h67 : 67 ≤ p := by
      by_contra hlt
      exact no_prime_from_62_to_66 hp h62 (by omega)
    have hp64 : (64 : ℝ) < p := by exact_mod_cast (show 64 < p by omega)
    -- `p > 64 = 2^6`, so `p^(1/6) > 2 ≥ (a+1)/a`, and `ε ≥ 1/6` preserves the inequality.
    have hsixth : (2 : ℝ) < (p : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← sixty_four_rpow_sixth]
      exact Real.rpow_lt_rpow (by norm_num) hp64 (by norm_num)
    have hlt : ((a : ℝ) + 1) / a < (p : ℝ) ^ ε := by
      calc
        ((a : ℝ) + 1) / a ≤ 2 := ratio_le_two ha
        _ < (p : ℝ) ^ (1 / 6 : ℝ) := hsixth
        _ ≤ (p : ℝ) ^ ε := hmono
    exact (ne_of_lt hlt) h.symm
  exact ⟨hp_le, ha_le⟩

lemma ratio_gt_rpow {a p u v : ℕ} (ha : 0 < a) (hp : 0 < p) (hv : 0 < v)
    (h : a ^ v * p ^ u < (a + 1) ^ v) :
    (p : ℝ) ^ ((u : ℝ) / v) < ((a : ℝ) + 1) / a := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hreal : (a : ℝ) ^ v * (p : ℝ) ^ u < ((a : ℝ) + 1) ^ v := by exact_mod_cast h
  have hroot := Real.rpow_lt_rpow (by positivity) hreal (one_div_pos.mpr hv0)
  have hvne : v ≠ 0 := Nat.ne_of_gt hv
  have hR : (((a : ℝ) + 1) ^ v) ^ ((1 : ℝ) / v) = (a : ℝ) + 1 := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (by positivity) hvne
  have hL : ((a : ℝ) ^ v * (p : ℝ) ^ u) ^ ((1 : ℝ) / v) =
      (a : ℝ) * (p : ℝ) ^ ((u : ℝ) / v) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [show ((a : ℝ) ^ v) ^ ((1 : ℝ) / v) = (a : ℝ) by
      rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hvne]
    rw [show ((p : ℝ) ^ u) ^ ((1 : ℝ) / v) = (p : ℝ) ^ ((u : ℝ) / v) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]
      ring_nf]
  rw [hL, hR] at hroot
  rw [lt_div_iff₀ (by exact_mod_cast ha)]
  simpa [mul_comm] using hroot

lemma ratio_lt_rpow {b q u v : ℕ} (hb : 0 < b) (hq : 0 < q) (hv : 0 < v)
    (h : (b + 1) ^ v < b ^ v * q ^ u) :
    ((b : ℝ) + 1) / b < (q : ℝ) ^ ((u : ℝ) / v) := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hreal : ((b : ℝ) + 1) ^ v < (b : ℝ) ^ v * (q : ℝ) ^ u := by exact_mod_cast h
  have hroot := Real.rpow_lt_rpow (by positivity) hreal (one_div_pos.mpr hv0)
  have hvne : v ≠ 0 := Nat.ne_of_gt hv
  have hL : (((b : ℝ) + 1) ^ v) ^ ((1 : ℝ) / v) = (b : ℝ) + 1 := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (by positivity) hvne
  have hR : ((b : ℝ) ^ v * (q : ℝ) ^ u) ^ ((1 : ℝ) / v) =
      (b : ℝ) * (q : ℝ) ^ ((u : ℝ) / v) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [show ((b : ℝ) ^ v) ^ ((1 : ℝ) / v) = (b : ℝ) by
      rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hvne]
    rw [show ((q : ℝ) ^ u) ^ ((1 : ℝ) / v) = (q : ℝ) ^ ((u : ℝ) / v) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (q : ℝ))]
      ring_nf]
  rw [hL, hR] at hroot
  rw [div_lt_iff₀ (by exact_mod_cast hb)]
  simpa [mul_comm] using hroot

lemma thresh_eq_of_equation {p a : ℕ} {ε : ℝ} (hp : 1 < p) (_ha : 0 < a)
    (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / a) : ε = (Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlog : ε * Real.log (p : ℝ) = Real.log (((a : ℝ) + 1) / a) := by
    simpa [h] using (Real.log_rpow hp0 ε).symm
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
  exact (eq_div_iff hlogp).mpr hlog

lemma thresh_gt_sep {p a u v : ℕ} (hp : 1 < p) (_ha : 0 < a) (_hv : 0 < v)
    (h : (p : ℝ) ^ ((u : ℝ) / v) < ((a : ℝ) + 1) / a) :
    (u : ℝ) / v < (Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hlog : ((u : ℝ) / v) * Real.log (p : ℝ) < Real.log (((a : ℝ) + 1) / a) := by
    have hpos : 0 < (p : ℝ) ^ ((u : ℝ) / v) := Real.rpow_pos_of_pos hp0 _
    have := Real.log_lt_log hpos h
    rwa [Real.log_rpow hp0] at this
  rw [lt_div_iff₀ hlogp]
  exact hlog

lemma sep_gt_thresh {q b u v : ℕ} (hq : 1 < q) (_hb : 0 < b) (_hv : 0 < v)
    (h : ((b : ℝ) + 1) / b < (q : ℝ) ^ ((u : ℝ) / v)) :
    (Real.log (((b : ℝ) + 1) / (b : ℝ)) / Real.log (q : ℝ)) < (u : ℝ) / v := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hlog : Real.log (((b : ℝ) + 1) / b) < ((u : ℝ) / v) * Real.log (q : ℝ) := by
    have hpos : 0 < ((b : ℝ) + 1) / b := by positivity
    have := Real.log_lt_log hpos h
    rwa [Real.log_rpow hq0] at this
  rw [div_lt_iff₀ hlogq]
  exact hlog

lemma ratio_lt_rpow_sixth {a p : ℕ} (ha : 0 < a) (hp : 0 < p)
    (h : (a + 1) ^ 6 < p * a ^ 6) :
    ((a : ℝ) + 1) / a < (p : ℝ) ^ ((1 : ℝ) / 6) := by
  have hdiv : (((a : ℝ) + 1) / a) ^ (6 : ℕ) < (p : ℝ) := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast h
  have hinv : ((1 : ℝ) / 6) = (6 : ℝ)⁻¹ := by norm_num
  rw [hinv, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  convert hdiv using 1
  rw [← Real.rpow_natCast]
  rfl

lemma no_equation_of_sixth {a p : ℕ} {ε : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hε : (1 / 6 : ℝ) ≤ ε) (h : (a + 1) ^ 6 < p * a ^ 6) :
    (p : ℝ) ^ ε ≠ ((a : ℝ) + 1) / a := by
  intro heq
  have hlt := ratio_lt_rpow_sixth ha (by omega) h
  have hmono : (p : ℝ) ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (le_of_lt hp)) hε
  exact (ne_of_lt (lt_of_lt_of_le hlt hmono)) heq.symm

lemma step0 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 2) (u := 2) (v := 3)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 3) (u := 2) (v := 3)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 3) (b := 1) (u := 2) (v := 3)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 1) (u := 2) (v := 3)
      (by decide) (by decide) (by decide) hhi)

lemma step1 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 3) (u := 3) (v := 5)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 2) (q := 2) (u := 3) (v := 5)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 2) (b := 2) (u := 3) (v := 5)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 3) (a := 1) (u := 3) (v := 5)
      (by decide) (by decide) (by decide) hhi)

lemma step2 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 2) (p := 2) (u := 1) (v := 2)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 5) (u := 1) (v := 2)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 5) (b := 1) (u := 1) (v := 2)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 2) (u := 1) (v := 2)
      (by decide) (by decide) (by decide) hhi)

lemma step3 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 5) (u := 3) (v := 7)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 3) (q := 2) (u := 3) (v := 7)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 2) (b := 3) (u := 3) (v := 7)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 5) (a := 1) (u := 3) (v := 7)
      (by decide) (by decide) (by decide) hhi)

lemma step4 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 3) (p := 2) (u := 2) (v := 5)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 2) (q := 3) (u := 2) (v := 5)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 3) (b := 2) (u := 2) (v := 5)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 3) (u := 2) (v := 5)
      (by decide) (by decide) (by decide) hhi)

lemma step5 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 2) (p := 3) (u := 4) (v := 11)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 7) (u := 4) (v := 11)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 7) (b := 1) (u := 4) (v := 11)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 3) (a := 2) (u := 4) (v := 11)
      (by decide) (by decide) (by decide) hhi)

lemma step6 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 7) (u := 1) (v := 3)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 4) (q := 2) (u := 1) (v := 3)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 2) (b := 4) (u := 1) (v := 3)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 7) (a := 1) (u := 1) (v := 3)
      (by decide) (by decide) (by decide) hhi)

lemma step7 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 4) (p := 2) (u := 3) (v := 10)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 11) (u := 3) (v := 10)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 11) (b := 1) (u := 3) (v := 10)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 4) (u := 3) (v := 10)
      (by decide) (by decide) (by decide) hhi)

lemma step8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 11) (u := 2) (v := 7)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 13) (u := 2) (v := 7)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 13) (b := 1) (u := 2) (v := 7)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 11) (a := 1) (u := 2) (v := 7)
      (by decide) (by decide) (by decide) hhi)

lemma step9 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 13) (u := 4) (v := 15)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 5) (q := 2) (u := 4) (v := 15)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 2) (b := 5) (u := 4) (v := 15)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 13) (a := 1) (u := 4) (v := 15)
      (by decide) (by decide) (by decide) hhi)

lemma step10 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 5) (p := 2) (u := 11) (v := 42)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 3) (q := 3) (u := 11) (v := 42)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 3) (b := 3) (u := 11) (v := 42)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 5) (u := 11) (v := 42)
      (by decide) (by decide) (by decide) hhi)

lemma step11 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 3) (p := 3) (u := 6) (v := 23)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 2) (q := 5) (u := 6) (v := 23)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 5) (b := 2) (u := 6) (v := 23)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 3) (a := 3) (u := 6) (v := 23)
      (by decide) (by decide) (by decide) hhi)

lemma step12 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 2) (p := 5) (u := 1) (v := 4)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 17) (u := 1) (v := 4)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 17) (b := 1) (u := 1) (v := 4)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 5) (a := 2) (u := 1) (v := 4)
      (by decide) (by decide) (by decide) hhi)

lemma step13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 17) (u := 5) (v := 21)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 19) (u := 5) (v := 21)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 19) (b := 1) (u := 5) (v := 21)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 17) (a := 1) (u := 5) (v := 21)
      (by decide) (by decide) (by decide) hhi)

lemma step14 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 19) (u := 3) (v := 13)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 6) (q := 2) (u := 3) (v := 13)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 2) (b := 6) (u := 3) (v := 13)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 19) (a := 1) (u := 3) (v := 13)
      (by decide) (by decide) (by decide) hhi)

lemma step15 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 6) (p := 2) (u := 2) (v := 9)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 23) (u := 2) (v := 9)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 23) (b := 1) (u := 2) (v := 9)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 6) (u := 2) (v := 9)
      (by decide) (by decide) (by decide) hhi)

lemma step16 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 23) (u := 3) (v := 14)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 2) (q := 7) (u := 3) (v := 14)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 7) (b := 2) (u := 3) (v := 14)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 23) (a := 1) (u := 3) (v := 14)
      (by decide) (by decide) (by decide) hhi)

lemma step17 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 2) (p := 7) (u := 5) (v := 24)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 29) (u := 5) (v := 24)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 29) (b := 1) (u := 5) (v := 24)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 7) (a := 2) (u := 5) (v := 24)
      (by decide) (by decide) (by decide) hhi)

lemma step18 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 29) (u := 8) (v := 39)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 4) (q := 3) (u := 8) (v := 39)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 3) (b := 4) (u := 8) (v := 39)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 29) (a := 1) (u := 8) (v := 39)
      (by decide) (by decide) (by decide) hhi)

lemma step19 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 4) (p := 3) (u := 14) (v := 69)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 31) (u := 14) (v := 69)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 31) (b := 1) (u := 14) (v := 69)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 3) (a := 4) (u := 14) (v := 69)
      (by decide) (by decide) (by decide) hhi)

lemma step20 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 31) (u := 1) (v := 5)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 7) (q := 2) (u := 1) (v := 5)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 2) (b := 7) (u := 1) (v := 5)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 31) (a := 1) (u := 1) (v := 5)
      (by decide) (by decide) (by decide) hhi)

lemma step21 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 7) (p := 2) (u := 5) (v := 26)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 37) (u := 5) (v := 26)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 37) (b := 1) (u := 5) (v := 26)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 7) (u := 5) (v := 26)
      (by decide) (by decide) (by decide) hhi)

lemma step22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 37) (u := 3) (v := 16)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 41) (u := 3) (v := 16)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 41) (b := 1) (u := 3) (v := 16)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 37) (a := 1) (u := 3) (v := 16)
      (by decide) (by decide) (by decide) hhi)

lemma step23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 41) (u := 5) (v := 27)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 43) (u := 5) (v := 27)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 43) (b := 1) (u := 5) (v := 27)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 41) (a := 1) (u := 5) (v := 27)
      (by decide) (by decide) (by decide) hhi)

lemma step24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 43) (u := 2) (v := 11)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 47) (u := 2) (v := 11)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 47) (b := 1) (u := 2) (v := 11)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 43) (a := 1) (u := 2) (v := 11)
      (by decide) (by decide) (by decide) hhi)

lemma step25 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 47) (u := 7) (v := 39)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 3) (q := 5) (u := 7) (v := 39)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 5) (b := 3) (u := 7) (v := 39)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 47) (a := 1) (u := 7) (v := 39)
      (by decide) (by decide) (by decide) hhi)

lemma step26 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 3) (p := 5) (u := 3) (v := 17)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 53) (u := 3) (v := 17)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 53) (b := 1) (u := 3) (v := 17)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 5) (a := 3) (u := 3) (v := 17)
      (by decide) (by decide) (by decide) hhi)

lemma step27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 53) (u := 4) (v := 23)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 59) (u := 4) (v := 23)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 59) (b := 1) (u := 4) (v := 23)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 53) (a := 1) (u := 4) (v := 23)
      (by decide) (by decide) (by decide) hhi)

lemma step28 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 1) (p := 59) (u := 26) (v := 153)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 8) (q := 2) (u := 26) (v := 153)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 2) (b := 8) (u := 26) (v := 153)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 59) (a := 1) (u := 26) (v := 153)
      (by decide) (by decide) (by decide) hhi)

lemma step29 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 8) (p := 2) (u := 9) (v := 53)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 2) (q := 11) (u := 9) (v := 53)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 11) (b := 2) (u := 9) (v := 53)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 2) (a := 8) (u := 9) (v := 53)
      (by decide) (by decide) (by decide) hhi)

lemma step30 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  have hhi := ratio_gt_rpow (a := 2) (p := 11) (u := 12) (v := 71)
    (by decide) (by decide) (by decide) (by norm_num)
  have hlo := ratio_lt_rpow (b := 1) (q := 61) (u := 12) (v := 71)
    (by decide) (by decide) (by decide) (by norm_num)
  exact lt_trans
    (sep_gt_thresh (q := 61) (b := 1) (u := 12) (v := 71)
      (by decide) (by decide) (by decide) hlo)
    (thresh_gt_sep (p := 11) (a := 2) (u := 12) (v := 71)
      (by decide) (by decide) (by decide) hhi)

lemma gap_0_1 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step0

lemma gap_1_2 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact step1

lemma gap_2_3 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step2

lemma gap_3_4 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact step3

lemma gap_4_5 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step4

lemma gap_5_6 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact step5

lemma gap_6_7 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact step6

lemma gap_7_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step7

lemma gap_8_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact step8

lemma gap_9_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact step9

lemma gap_10_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step10

lemma gap_11_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact step11

lemma gap_12_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact step12

lemma gap_13_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact step13

lemma gap_14_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact step14

lemma gap_15_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step15

lemma gap_16_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact step16

lemma gap_17_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact step17

lemma gap_18_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact step18

lemma gap_19_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact step19

lemma gap_20_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact step20

lemma gap_21_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step21

lemma gap_22_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact step22

lemma gap_23_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact step23

lemma gap_24_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  exact step24

lemma gap_25_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) := by
  exact step25

lemma gap_26_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact step26

lemma gap_27_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) := by
  exact step27

lemma gap_28_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) := by
  exact step28

lemma gap_29_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact step29

lemma gap_30_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact step30

lemma gap_0_2 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_2 step0

lemma gap_1_3 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_3 step1

lemma gap_2_4 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_4 step2

lemma gap_3_5 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_5 step3

lemma gap_4_6 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_6 step4

lemma gap_5_7 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_7 step5

lemma gap_6_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_8 step6

lemma gap_7_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_9 step7

lemma gap_8_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_10 step8

lemma gap_9_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_11 step9

lemma gap_10_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_12 step10

lemma gap_11_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_13 step11

lemma gap_12_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_14 step12

lemma gap_13_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_15 step13

lemma gap_14_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_16 step14

lemma gap_15_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_17 step15

lemma gap_16_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_18 step16

lemma gap_17_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_19 step17

lemma gap_18_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_20 step18

lemma gap_19_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_21 step19

lemma gap_20_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_22 step20

lemma gap_21_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_23 step21

lemma gap_22_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_24 step22

lemma gap_23_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact lt_trans gap_24_25 step23

lemma gap_24_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  exact lt_trans gap_25_26 step24

lemma gap_25_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) := by
  exact lt_trans gap_26_27 step25

lemma gap_26_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_27_28 step26

lemma gap_27_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) := by
  exact lt_trans gap_28_29 step27

lemma gap_28_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) := by
  exact lt_trans gap_29_30 step28

lemma gap_29_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_30_31 step29

lemma gap_0_3 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_3 step0

lemma gap_1_4 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_4 step1

lemma gap_2_5 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_5 step2

lemma gap_3_6 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_6 step3

lemma gap_4_7 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_7 step4

lemma gap_5_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_8 step5

lemma gap_6_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_9 step6

lemma gap_7_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_10 step7

lemma gap_8_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_11 step8

lemma gap_9_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_12 step9

lemma gap_10_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_13 step10

lemma gap_11_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_14 step11

lemma gap_12_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_15 step12

lemma gap_13_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_16 step13

lemma gap_14_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_17 step14

lemma gap_15_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_18 step15

lemma gap_16_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_19 step16

lemma gap_17_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_20 step17

lemma gap_18_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_21 step18

lemma gap_19_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_22 step19

lemma gap_20_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_23 step20

lemma gap_21_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_24 step21

lemma gap_22_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_25 step22

lemma gap_23_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact lt_trans gap_24_26 step23

lemma gap_24_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  exact lt_trans gap_25_27 step24

lemma gap_25_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) := by
  exact lt_trans gap_26_28 step25

lemma gap_26_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_27_29 step26

lemma gap_27_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) := by
  exact lt_trans gap_28_30 step27

lemma gap_28_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) := by
  exact lt_trans gap_29_31 step28

lemma gap_0_4 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_4 step0

lemma gap_1_5 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_5 step1

lemma gap_2_6 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_6 step2

lemma gap_3_7 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_7 step3

lemma gap_4_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_8 step4

lemma gap_5_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_9 step5

lemma gap_6_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_10 step6

lemma gap_7_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_11 step7

lemma gap_8_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_12 step8

lemma gap_9_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_13 step9

lemma gap_10_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_14 step10

lemma gap_11_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_15 step11

lemma gap_12_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_16 step12

lemma gap_13_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_17 step13

lemma gap_14_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_18 step14

lemma gap_15_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_19 step15

lemma gap_16_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_20 step16

lemma gap_17_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_21 step17

lemma gap_18_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_22 step18

lemma gap_19_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_23 step19

lemma gap_20_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_24 step20

lemma gap_21_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_25 step21

lemma gap_22_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_26 step22

lemma gap_23_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact lt_trans gap_24_27 step23

lemma gap_24_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  exact lt_trans gap_25_28 step24

lemma gap_25_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) := by
  exact lt_trans gap_26_29 step25

lemma gap_26_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_27_30 step26

lemma gap_27_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) := by
  exact lt_trans gap_28_31 step27

lemma gap_0_5 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_5 step0

lemma gap_1_6 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_6 step1

lemma gap_2_7 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_7 step2

lemma gap_3_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_8 step3

lemma gap_4_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_9 step4

lemma gap_5_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_10 step5

lemma gap_6_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_11 step6

lemma gap_7_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_12 step7

lemma gap_8_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_13 step8

lemma gap_9_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_14 step9

lemma gap_10_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_15 step10

lemma gap_11_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_16 step11

lemma gap_12_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_17 step12

lemma gap_13_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_18 step13

lemma gap_14_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_19 step14

lemma gap_15_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_20 step15

lemma gap_16_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_21 step16

lemma gap_17_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_22 step17

lemma gap_18_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_23 step18

lemma gap_19_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_24 step19

lemma gap_20_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_25 step20

lemma gap_21_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_26 step21

lemma gap_22_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_27 step22

lemma gap_23_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact lt_trans gap_24_28 step23

lemma gap_24_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  exact lt_trans gap_25_29 step24

lemma gap_25_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) := by
  exact lt_trans gap_26_30 step25

lemma gap_26_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_27_31 step26

lemma gap_0_6 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_6 step0

lemma gap_1_7 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_7 step1

lemma gap_2_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_8 step2

lemma gap_3_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_9 step3

lemma gap_4_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_10 step4

lemma gap_5_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_11 step5

lemma gap_6_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_12 step6

lemma gap_7_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_13 step7

lemma gap_8_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_14 step8

lemma gap_9_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_15 step9

lemma gap_10_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_16 step10

lemma gap_11_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_17 step11

lemma gap_12_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_18 step12

lemma gap_13_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_19 step13

lemma gap_14_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_20 step14

lemma gap_15_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_21 step15

lemma gap_16_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_22 step16

lemma gap_17_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_23 step17

lemma gap_18_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_24 step18

lemma gap_19_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_25 step19

lemma gap_20_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_26 step20

lemma gap_21_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_27 step21

lemma gap_22_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_28 step22

lemma gap_23_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact lt_trans gap_24_29 step23

lemma gap_24_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  exact lt_trans gap_25_30 step24

lemma gap_25_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) := by
  exact lt_trans gap_26_31 step25

lemma gap_0_7 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_7 step0

lemma gap_1_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_8 step1

lemma gap_2_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_9 step2

lemma gap_3_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_10 step3

lemma gap_4_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_11 step4

lemma gap_5_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_12 step5

lemma gap_6_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_13 step6

lemma gap_7_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_14 step7

lemma gap_8_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_15 step8

lemma gap_9_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_16 step9

lemma gap_10_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_17 step10

lemma gap_11_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_18 step11

lemma gap_12_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_19 step12

lemma gap_13_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_20 step13

lemma gap_14_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_21 step14

lemma gap_15_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_22 step15

lemma gap_16_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_23 step16

lemma gap_17_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_24 step17

lemma gap_18_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_25 step18

lemma gap_19_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_26 step19

lemma gap_20_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_27 step20

lemma gap_21_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_28 step21

lemma gap_22_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_29 step22

lemma gap_23_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact lt_trans gap_24_30 step23

lemma gap_24_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) := by
  exact lt_trans gap_25_31 step24

lemma gap_0_8 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_8 step0

lemma gap_1_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_9 step1

lemma gap_2_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_10 step2

lemma gap_3_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_11 step3

lemma gap_4_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_12 step4

lemma gap_5_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_13 step5

lemma gap_6_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_14 step6

lemma gap_7_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_15 step7

lemma gap_8_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_16 step8

lemma gap_9_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_17 step9

lemma gap_10_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_18 step10

lemma gap_11_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_19 step11

lemma gap_12_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_20 step12

lemma gap_13_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_21 step13

lemma gap_14_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_22 step14

lemma gap_15_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_23 step15

lemma gap_16_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_24 step16

lemma gap_17_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_25 step17

lemma gap_18_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_26 step18

lemma gap_19_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_27 step19

lemma gap_20_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_28 step20

lemma gap_21_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_29 step21

lemma gap_22_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_30 step22

lemma gap_23_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) := by
  exact lt_trans gap_24_31 step23

lemma gap_0_9 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_9 step0

lemma gap_1_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_10 step1

lemma gap_2_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_11 step2

lemma gap_3_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_12 step3

lemma gap_4_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_13 step4

lemma gap_5_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_14 step5

lemma gap_6_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_15 step6

lemma gap_7_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_16 step7

lemma gap_8_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_17 step8

lemma gap_9_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_18 step9

lemma gap_10_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_19 step10

lemma gap_11_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_20 step11

lemma gap_12_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_21 step12

lemma gap_13_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_22 step13

lemma gap_14_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_23 step14

lemma gap_15_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_24 step15

lemma gap_16_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_25 step16

lemma gap_17_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_26 step17

lemma gap_18_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_27 step18

lemma gap_19_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_28 step19

lemma gap_20_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_29 step20

lemma gap_21_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_30 step21

lemma gap_22_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) := by
  exact lt_trans gap_23_31 step22

lemma gap_0_10 : (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_10 step0

lemma gap_1_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_11 step1

lemma gap_2_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_12 step2

lemma gap_3_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_13 step3

lemma gap_4_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_14 step4

lemma gap_5_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_15 step5

lemma gap_6_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_16 step6

lemma gap_7_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_17 step7

lemma gap_8_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_18 step8

lemma gap_9_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_19 step9

lemma gap_10_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_20 step10

lemma gap_11_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_21 step11

lemma gap_12_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_22 step12

lemma gap_13_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_23 step13

lemma gap_14_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_24 step14

lemma gap_15_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_25 step15

lemma gap_16_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_26 step16

lemma gap_17_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_27 step17

lemma gap_18_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_28 step18

lemma gap_19_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_29 step19

lemma gap_20_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_30 step20

lemma gap_21_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_22_31 step21

lemma gap_0_11 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_11 step0

lemma gap_1_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_12 step1

lemma gap_2_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_13 step2

lemma gap_3_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_14 step3

lemma gap_4_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_15 step4

lemma gap_5_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_16 step5

lemma gap_6_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_17 step6

lemma gap_7_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_18 step7

lemma gap_8_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_19 step8

lemma gap_9_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_20 step9

lemma gap_10_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_21 step10

lemma gap_11_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_22 step11

lemma gap_12_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_23 step12

lemma gap_13_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_24 step13

lemma gap_14_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_25 step14

lemma gap_15_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_26 step15

lemma gap_16_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_27 step16

lemma gap_17_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_28 step17

lemma gap_18_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_29 step18

lemma gap_19_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_30 step19

lemma gap_20_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) := by
  exact lt_trans gap_21_31 step20

lemma gap_0_12 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_12 step0

lemma gap_1_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_13 step1

lemma gap_2_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_14 step2

lemma gap_3_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_15 step3

lemma gap_4_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_16 step4

lemma gap_5_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_17 step5

lemma gap_6_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_18 step6

lemma gap_7_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_19 step7

lemma gap_8_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_20 step8

lemma gap_9_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_21 step9

lemma gap_10_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_22 step10

lemma gap_11_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_23 step11

lemma gap_12_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_24 step12

lemma gap_13_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_25 step13

lemma gap_14_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_26 step14

lemma gap_15_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_27 step15

lemma gap_16_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_28 step16

lemma gap_17_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_29 step17

lemma gap_18_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_30 step18

lemma gap_19_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_20_31 step19

lemma gap_0_13 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_13 step0

lemma gap_1_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_14 step1

lemma gap_2_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_15 step2

lemma gap_3_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_16 step3

lemma gap_4_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_17 step4

lemma gap_5_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_18 step5

lemma gap_6_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_19 step6

lemma gap_7_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_20 step7

lemma gap_8_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_21 step8

lemma gap_9_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_22 step9

lemma gap_10_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_23 step10

lemma gap_11_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_24 step11

lemma gap_12_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_25 step12

lemma gap_13_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_26 step13

lemma gap_14_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_27 step14

lemma gap_15_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_28 step15

lemma gap_16_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_29 step16

lemma gap_17_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_30 step17

lemma gap_18_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) := by
  exact lt_trans gap_19_31 step18

lemma gap_0_14 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_14 step0

lemma gap_1_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_15 step1

lemma gap_2_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_16 step2

lemma gap_3_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_17 step3

lemma gap_4_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_18 step4

lemma gap_5_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_19 step5

lemma gap_6_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_20 step6

lemma gap_7_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_21 step7

lemma gap_8_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_22 step8

lemma gap_9_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_23 step9

lemma gap_10_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_24 step10

lemma gap_11_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_25 step11

lemma gap_12_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_26 step12

lemma gap_13_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_27 step13

lemma gap_14_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_28 step14

lemma gap_15_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_29 step15

lemma gap_16_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_30 step16

lemma gap_17_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_18_31 step17

lemma gap_0_15 : (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_15 step0

lemma gap_1_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_16 step1

lemma gap_2_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_17 step2

lemma gap_3_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_18 step3

lemma gap_4_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_19 step4

lemma gap_5_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_20 step5

lemma gap_6_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_21 step6

lemma gap_7_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_22 step7

lemma gap_8_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_23 step8

lemma gap_9_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_24 step9

lemma gap_10_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_25 step10

lemma gap_11_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_26 step11

lemma gap_12_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_27 step12

lemma gap_13_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_28 step13

lemma gap_14_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_29 step14

lemma gap_15_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_30 step15

lemma gap_16_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) := by
  exact lt_trans gap_17_31 step16

lemma gap_0_16 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((23 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_16 step0

lemma gap_1_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_17 step1

lemma gap_2_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_18 step2

lemma gap_3_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_19 step3

lemma gap_4_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_20 step4

lemma gap_5_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_21 step5

lemma gap_6_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_22 step6

lemma gap_7_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_23 step7

lemma gap_8_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_24 step8

lemma gap_9_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_25 step9

lemma gap_10_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_26 step10

lemma gap_11_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_27 step11

lemma gap_12_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_28 step12

lemma gap_13_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_29 step13

lemma gap_14_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_30 step14

lemma gap_15_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((6 : Nat) : ℝ) + 1) / ((6 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_16_31 step15

lemma gap_0_17 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_17 step0

lemma gap_1_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_18 step1

lemma gap_2_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_19 step2

lemma gap_3_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_20 step3

lemma gap_4_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_21 step4

lemma gap_5_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_22 step5

lemma gap_6_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_23 step6

lemma gap_7_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_24 step7

lemma gap_8_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_25 step8

lemma gap_9_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_26 step9

lemma gap_10_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_27 step10

lemma gap_11_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_28 step11

lemma gap_12_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_29 step12

lemma gap_13_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_30 step13

lemma gap_14_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((19 : Nat) : ℝ)) := by
  exact lt_trans gap_15_31 step14

lemma gap_0_18 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((29 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_18 step0

lemma gap_1_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_19 step1

lemma gap_2_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_20 step2

lemma gap_3_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_21 step3

lemma gap_4_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_22 step4

lemma gap_5_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_23 step5

lemma gap_6_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_24 step6

lemma gap_7_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_25 step7

lemma gap_8_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_26 step8

lemma gap_9_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_27 step9

lemma gap_10_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_28 step10

lemma gap_11_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_29 step11

lemma gap_12_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_30 step12

lemma gap_13_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((17 : Nat) : ℝ)) := by
  exact lt_trans gap_14_31 step13

lemma gap_0_19 : (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_19 step0

lemma gap_1_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_20 step1

lemma gap_2_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_21 step2

lemma gap_3_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_22 step3

lemma gap_4_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_23 step4

lemma gap_5_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_24 step5

lemma gap_6_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_25 step6

lemma gap_7_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_26 step7

lemma gap_8_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_27 step8

lemma gap_9_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_28 step9

lemma gap_10_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_29 step10

lemma gap_11_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_30 step11

lemma gap_12_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_13_31 step12

lemma gap_0_20 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((31 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_20 step0

lemma gap_1_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_21 step1

lemma gap_2_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_22 step2

lemma gap_3_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_23 step3

lemma gap_4_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_24 step4

lemma gap_5_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_25 step5

lemma gap_6_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_26 step6

lemma gap_7_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_27 step7

lemma gap_8_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_28 step8

lemma gap_9_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_29 step9

lemma gap_10_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_30 step10

lemma gap_11_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_12_31 step11

lemma gap_0_21 : (Real.log (((((7 : Nat) : ℝ) + 1) / ((7 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_21 step0

lemma gap_1_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_22 step1

lemma gap_2_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_23 step2

lemma gap_3_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_24 step3

lemma gap_4_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_25 step4

lemma gap_5_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_26 step5

lemma gap_6_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_27 step6

lemma gap_7_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_28 step7

lemma gap_8_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_29 step8

lemma gap_9_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_30 step9

lemma gap_10_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((5 : Nat) : ℝ) + 1) / ((5 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_11_31 step10

lemma gap_0_22 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((37 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_22 step0

lemma gap_1_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_23 step1

lemma gap_2_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_24 step2

lemma gap_3_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_25 step3

lemma gap_4_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_26 step4

lemma gap_5_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_27 step5

lemma gap_6_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_28 step6

lemma gap_7_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_29 step7

lemma gap_8_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_30 step8

lemma gap_9_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((13 : Nat) : ℝ)) := by
  exact lt_trans gap_10_31 step9

lemma gap_0_23 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((41 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_23 step0

lemma gap_1_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_24 step1

lemma gap_2_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_25 step2

lemma gap_3_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_26 step3

lemma gap_4_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_27 step4

lemma gap_5_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_28 step5

lemma gap_6_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_29 step6

lemma gap_7_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_30 step7

lemma gap_8_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) := by
  exact lt_trans gap_9_31 step8

lemma gap_0_24 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((43 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_24 step0

lemma gap_1_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_25 step1

lemma gap_2_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_26 step2

lemma gap_3_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_27 step3

lemma gap_4_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_28 step4

lemma gap_5_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_29 step5

lemma gap_6_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_30 step6

lemma gap_7_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((4 : Nat) : ℝ) + 1) / ((4 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_8_31 step7

lemma gap_0_25 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((47 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_25 step0

lemma gap_1_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_26 step1

lemma gap_2_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_27 step2

lemma gap_3_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_28 step3

lemma gap_4_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_29 step4

lemma gap_5_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_30 step5

lemma gap_6_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((7 : Nat) : ℝ)) := by
  exact lt_trans gap_7_31 step6

lemma gap_0_26 : (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_26 step0

lemma gap_1_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_27 step1

lemma gap_2_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_28 step2

lemma gap_3_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_29 step3

lemma gap_4_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_30 step4

lemma gap_5_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_6_31 step5

lemma gap_0_27 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((53 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_27 step0

lemma gap_1_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_28 step1

lemma gap_2_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_29 step2

lemma gap_3_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_30 step3

lemma gap_4_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((3 : Nat) : ℝ) + 1) / ((3 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_5_31 step4

lemma gap_0_28 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((59 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_28 step0

lemma gap_1_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_29 step1

lemma gap_2_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_30 step2

lemma gap_3_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((5 : Nat) : ℝ)) := by
  exact lt_trans gap_4_31 step3

lemma gap_0_29 : (Real.log (((((8 : Nat) : ℝ) + 1) / ((8 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_29 step0

lemma gap_1_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_30 step1

lemma gap_2_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_3_31 step2

lemma gap_0_30 : (Real.log (((((2 : Nat) : ℝ) + 1) / ((2 : Nat) : ℝ))) / Real.log ((11 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_30 step0

lemma gap_1_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((3 : Nat) : ℝ)) := by
  exact lt_trans gap_2_31 step1

lemma gap_0_31 : (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((61 : Nat) : ℝ)) < (Real.log (((((1 : Nat) : ℝ) + 1) / ((1 : Nat) : ℝ))) / Real.log ((2 : Nat) : ℝ)) := by
  exact lt_trans gap_1_31 step0

lemma index_a1 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 1)
    (_hε : (1 / 6 : Real) ≤ ε)
    (_h : (p : Real) ^ ε = (((1 : Nat) : Real) + 1) / ((1 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl⟩)))))))))))))))))))))))))))))))

lemma index_a2 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 2)
    (hε : (1 / 6 : Real) ≤ ε)
    (h : (p : Real) ^ ε = (((2 : Nat) : Real) + 1) / ((2 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))

lemma index_a3 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 3)
    (hε : (1 / 6 : Real) ≤ ε)
    (h : (p : Real) ^ ε = (((3 : Nat) : Real) + 1) / ((3 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))
  · exact absurd hp (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))

lemma index_a4 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 4)
    (hε : (1 / 6 : Real) ≤ ε)
    (h : (p : Real) ^ ε = (((4 : Nat) : Real) + 1) / ((4 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))

lemma index_a5 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 5)
    (hε : (1 / 6 : Real) ≤ ε)
    (h : (p : Real) ^ ε = (((5 : Nat) : Real) + 1) / ((5 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))

lemma index_a6 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 6)
    (hε : (1 / 6 : Real) ≤ ε)
    (h : (p : Real) ^ ε = (((6 : Nat) : Real) + 1) / ((6 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))

lemma index_a7 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 7)
    (hε : (1 / 6 : Real) ≤ ε)
    (h : (p : Real) ^ ε = (((7 : Nat) : Real) + 1) / ((7 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))))))))
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))

lemma index_a8 {p a : Nat} {ε : Real} (hp : p.Prime) (hp61 : p ≤ 61) (ha : a = 8)
    (hε : (1 / 6 : Real) ≤ ε)
    (h : (p : Real) ^ ε = (((8 : Nat) : Real) + 1) / ((8 : Nat) : Real)) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  subst ha
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))))))))))))))))))))))
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))
  · exact absurd hp (by decide)
  · exact absurd h (no_equation_of_sixth (by decide) (by decide) hε (by norm_num))

lemma equation_shape {p a : Nat} {ε : Real} (hp : p.Prime) (ha : 0 < a)
    (hε : (1 / 6 : Real) ≤ ε) (h : (p : Real) ^ ε = ((a : Real) + 1) / a) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ (p = 5 ∧ a = 1) ∨ (p = 2 ∧ a = 3) ∨ (p = 3 ∧ a = 2) ∨ (p = 7 ∧ a = 1) ∨ (p = 2 ∧ a = 4) ∨ (p = 11 ∧ a = 1) ∨ (p = 13 ∧ a = 1) ∨ (p = 2 ∧ a = 5) ∨ (p = 3 ∧ a = 3) ∨ (p = 5 ∧ a = 2) ∨ (p = 17 ∧ a = 1) ∨ (p = 19 ∧ a = 1) ∨ (p = 2 ∧ a = 6) ∨ (p = 23 ∧ a = 1) ∨ (p = 7 ∧ a = 2) ∨ (p = 29 ∧ a = 1) ∨ (p = 3 ∧ a = 4) ∨ (p = 31 ∧ a = 1) ∨ (p = 2 ∧ a = 7) ∨ (p = 37 ∧ a = 1) ∨ (p = 41 ∧ a = 1) ∨ (p = 43 ∧ a = 1) ∨ (p = 47 ∧ a = 1) ∨ (p = 5 ∧ a = 3) ∨ (p = 53 ∧ a = 1) ∨ (p = 59 ∧ a = 1) ∨ (p = 2 ∧ a = 8) ∨ (p = 11 ∧ a = 2) ∨ (p = 61 ∧ a = 1) := by
  have hbnd := large_exponent_bounds hp ha hε h
  have ha1 : 1 ≤ a := ha
  have ha8 : a ≤ 8 := hbnd.2
  interval_cases a
  · exact index_a1 hp hbnd.1 rfl hε h
  · exact index_a2 hp hbnd.1 rfl hε h
  · exact index_a3 hp hbnd.1 rfl hε h
  · exact index_a4 hp hbnd.1 rfl hε h
  · exact index_a5 hp hbnd.1 rfl hε h
  · exact index_a6 hp hbnd.1 rfl hε h
  · exact index_a7 hp hbnd.1 rfl hε h
  · exact index_a8 hp hbnd.1 rfl hε h

lemma collision_of_lt {p q a b : Nat} {ε : Real}
    (hp : 1 < p) (hq : 1 < q) (ha : 0 < a) (hb : 0 < b)
    (hpa : (p : Real) ^ ε = ((a : Real) + 1) / a)
    (hqb : (q : Real) ^ ε = ((b : Real) + 1) / b)
    (hlt : (Real.log (((b : ℝ) + 1) / (b : ℝ)) / Real.log (q : ℝ)) < (Real.log (((a : ℝ) + 1) / (a : ℝ)) / Real.log (p : ℝ))) : False := by
  have hthp := thresh_eq_of_equation hp ha hpa
  have hthq := thresh_eq_of_equation hq hb hqb
  exact (ne_of_lt hlt) (hthq.symm.trans hthp)

lemma no_large_collision {p q a b : Nat} {ε : Real}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hε : (1 / 6 : Real) ≤ ε)
    (hpa : (p : Real) ^ ε = ((a : Real) + 1) / a) :
    (q : Real) ^ ε ≠ ((b : Real) + 1) / b := by
  intro hqb
  rcases equation_shape hp ha hε hpa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_1
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_2
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_3
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_4
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_0_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_1
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_2
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_3
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_4
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_1_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_2
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_2
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_3
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_4
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_2_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_3
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_3
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_3
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_4
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_3_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_4
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_4
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_4
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_4
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_4_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_5
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_5
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_5_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_6
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_6
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_6_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_7
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_7
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_7_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_8
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_8
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_8_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_9
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_9
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_9_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_10
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_10
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_10_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_11
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_11
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_11_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_12
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_12
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_12_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_13
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_13
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_13_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_14
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_14
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_14_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_15
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_15
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_15_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_16
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_16
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_16_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_17
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_17
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_17_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_18
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_18
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_18_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_19
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_19
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_19_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_20
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_20
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_20_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_21
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_21
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_21_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_22
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_22
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_22_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_23
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_23
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_23_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_24
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_24
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_24_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_24_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_24_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_24_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_24_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_24_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_24_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_25
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_24_25
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_25_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_25_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_25_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_25_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_25_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_25_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_24_26
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_25_26
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_26_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_26_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_26_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_26_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_26_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_24_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_25_27
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_26_27
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_27_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_27_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_27_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_27_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_24_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_25_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_26_28
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_27_28
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_28_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_28_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_28_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_24_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_25_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_26_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_27_29
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_28_29
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_29_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_29_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_24_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_25_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_26_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_27_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_28_30
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_29_30
    · exact hpq rfl
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hpa hqb gap_30_31

  · rcases equation_shape hq hb hε hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_0_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_1_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_2_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_3_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_4_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_5_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_6_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_7_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_8_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_9_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_10_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_11_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_12_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_13_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_14_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_15_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_16_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_17_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_18_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_19_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_20_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_21_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_22_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_23_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_24_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_25_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_26_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_27_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_28_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_29_31
    · exact collision_of_lt (by decide) (by decide) (by decide) (by decide) hqb hpa gap_30_31
    · exact hpq rfl

end OMA.N1_a000705_large

theorem OMA.solution : OMA.R_oeis_a000705_R1_H2_R2.H1 := by
  intro p q a b hp hq hpq ha hb ε _ hbig hpa
  exact OMA.N1_a000705_large.no_large_collision hp hq hpq ha hb hbig hpa
