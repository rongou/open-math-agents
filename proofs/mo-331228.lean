import OMAStatements.S_mo_331228
import Mathlib

-- Proof of inequality (2) of mo-331228 for every n ≥ 7.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Write h = H_n and x = H^L(C_n). Splitting the sum at k = (n + 1) / 2 gives
-- x ≥ H_k + H_(n+1-k) - 1. If x ≥ h + log 2 then exp x ≥ 2 exp h and log x ≥ log h ≥ 0, which gives
-- (2). For n ≥ 11 this follows from H_k ≥ H_6 = 49/20 and H_(2a) ≤ H_a + log 2 (from
-- 1/(j+1) ≤ log(j+1) - log j); n = 9 and 10 are checked exactly. For n = 7 and 8, h < e gives
-- log h ≤ 1, and exp(x - h) log x ≥ 2 follows from Taylor lower bounds for exp and the bound
-- exp d < 1/(1 - d).
namespace OMA.P_mo_331228

open OMA.S_mo_331228 Real Finset

theorem q0 (n : ℕ) : (harmonic n : ℝ) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
  unfold harmonic
  push_cast
  simp [one_div]

theorem q1 {m n : ℕ} (h : m ≤ n) : (harmonic m : ℝ) ≤ harmonic n := by
  rw [q0, q0]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => by positivity)

/-- `1 / (j + 1) ≤ log (j + 1) - log j` for `j ≥ 1`. -/
theorem q2 {j : ℝ} (hj : 1 ≤ j) : 1 / (j + 1) ≤ log (j + 1) - log j := by
  have hj0 : 0 < j := by linarith
  have h1 : 0 < j + 1 := by linarith
  have key := log_le_sub_one_of_pos (div_pos hj0 h1)
  rw [log_div hj0.ne' h1.ne'] at key
  have : j / (j + 1) - 1 = -(1 / (j + 1)) := by field_simp; ring
  linarith

theorem q3 (a : ℕ) (ha : 1 ≤ a) :
    ∀ t : ℕ, (harmonic (a + t) : ℝ) - harmonic a ≤ log ((a : ℝ) + t) - log a := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, harmonic_succ]
    push_cast
    have hat : (1 : ℝ) ≤ (a : ℝ) + t := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have : (0 : ℝ) ≤ t := by positivity
      linarith
    have step := q2 hat
    have e : ((a : ℝ) + t + 1)⁻¹ = 1 / ((a : ℝ) + t + 1) := by rw [one_div]
    rw [e, show ((a : ℝ) + ((t : ℝ) + 1)) = (a : ℝ) + t + 1 by ring]
    linarith

theorem q4 (a : ℕ) (ha : 1 ≤ a) : (harmonic (2 * a) : ℝ) ≤ harmonic a + log 2 := by
  have h := q3 a ha a
  rw [show a + a = 2 * a by ring] at h
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have : log ((a : ℝ) + a) - log a = log 2 := by
    rw [show (a : ℝ) + a = 2 * a by ring, log_mul (by norm_num) ha0.ne']
    ring
  linarith

/-- Splitting the Lee sum at `k`: `H^L(C_n) ≥ H_k + H_{n+1-k} - 1` for `k ≤ n`. -/
theorem q5 (n k : ℕ) (hk : k ≤ n) :
    (harmonic k : ℝ) + harmonic (n + 1 - k) - 1 ≤ leeHarmonic n := by
  unfold leeHarmonic
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have h1 : (harmonic k : ℝ) ≤ ∑ g ∈ range k, 1 / (((min g (n - g) : ℕ) : ℝ) + 1) := by
    rw [q0]
    apply Finset.sum_le_sum
    intro g _
    apply one_div_le_one_div_of_le (by positivity)
    have : ((min g (n - g) : ℕ) : ℝ) ≤ g := by exact_mod_cast min_le_left _ _
    linarith
  have h2 : (harmonic (n + 1 - k) : ℝ) - 1 ≤
      ∑ g ∈ Ico k n, 1 / (((min g (n - g) : ℕ) : ℝ) + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hb : ∀ t ∈ range (n - k), 1 / (((n - k - 1 - t : ℕ) : ℝ) + 2) ≤
        1 / (((min (k + t) (n - (k + t)) : ℕ) : ℝ) + 1) := by
      intro t ht
      rw [Finset.mem_range] at ht
      apply one_div_le_one_div_of_le (by positivity)
      have hm : min (k + t) (n - (k + t)) ≤ n - k - 1 - t + 1 := by
        have : n - (k + t) = n - k - 1 - t + 1 := by omega
        rw [this]
        exact min_le_right _ _
      have : ((min (k + t) (n - (k + t)) : ℕ) : ℝ) ≤ ((n - k - 1 - t + 1 : ℕ) : ℝ) := by
        exact_mod_cast hm
      push_cast at this ⊢
      linarith
    refine le_trans ?_ (Finset.sum_le_sum hb)
    rw [Finset.sum_range_reflect (fun t => 1 / ((t : ℝ) + 2)) (n - k)]
    rw [show n + 1 - k = (n - k) + 1 by omega, q0, Finset.sum_range_succ']
    have : ∀ t ∈ range (n - k), 1 / (((t + 1 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 2) := by
      intro t _
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl this]
    simp
  linarith

theorem q6 {h x : ℝ} (h1 : 1 ≤ h) (hx : h + log 2 ≤ x) :
    h + 2 * exp h * log h ≤ lagarias x := by
  unfold lagarias
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hhx : h ≤ x := by linarith
  have hlh : 0 ≤ log h := log_nonneg h1
  have hlx : log h ≤ log x := log_le_log (by linarith) hhx
  have hex : exp x = exp h * exp (x - h) := by rw [← exp_add]; ring_nf
  have h2 : (2 : ℝ) ≤ exp (x - h) := by
    have := exp_le_exp.mpr (show log 2 ≤ x - h by linarith)
    rwa [exp_log (by norm_num)] at this
  have hp := exp_pos h
  have : 2 * exp h * log h ≤ exp x * log x := by
    rw [hex]
    calc 2 * exp h * log h ≤ exp h * exp (x - h) * log h := by
          apply mul_le_mul_of_nonneg_right _ hlh; nlinarith
      _ ≤ exp h * exp (x - h) * log x := by
          apply mul_le_mul_of_nonneg_left hlx; positivity
  linarith

theorem q7 {h L x : ℝ} (h1 : 1 ≤ h) (hL : h ≤ L) (hLx : L ≤ x) (he1 : log h ≤ 1)
    (key : 2 ≤ exp (L - h) * log L) : h + 2 * exp h * log h ≤ lagarias x := by
  unfold lagarias
  have hlh : 0 ≤ log h := log_nonneg h1
  have hlL : 0 ≤ log L := log_nonneg (by linarith)
  have hlx : log L ≤ log x := log_le_log (by linarith) hLx
  have hxh : x - h ≥ L - h := by linarith
  have hex : exp x = exp h * exp (x - h) := by rw [← exp_add]; ring_nf
  have hE : exp (L - h) ≤ exp (x - h) := exp_le_exp.mpr hxh
  have hp := exp_pos h
  have hk2 : 2 ≤ exp (x - h) * log x := by
    calc (2 : ℝ) ≤ exp (L - h) * log L := key
      _ ≤ exp (x - h) * log x := by
          apply mul_le_mul hE hlx hlL (exp_pos _).le
  have : 2 * exp h * log h ≤ exp x * log x := by
    rw [hex]
    calc 2 * exp h * log h ≤ 2 * exp h := by nlinarith
      _ ≤ exp h * (exp (x - h) * log x) := by nlinarith
      _ = exp h * exp (x - h) * log x := by ring
  linarith

theorem q8 {h : ℝ} (h0 : 0 < h) (he : h ≤ 2.7182818283) : log h ≤ 1 := by
  rw [log_le_iff_le_exp h0]
  linarith [exp_one_gt_d9]

/-- `exp c < y` for `c = 1 + d`, `0 < d < 1`, from `e < 2.7182818286` and `exp d < 1 / (1 - d)`. -/
theorem q9 {d y : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hy : 2.7182818286 / (1 - d) ≤ y) :
    exp (1 + d) < y := by
  rw [exp_add]
  have h1 := exp_one_lt_d9
  have h2 := exp_bound_div_one_sub_of_interval' hd0 hd1
  have hpos : 0 < 1 - d := by linarith
  calc exp 1 * exp d < 2.7182818286 * (1 / (1 - d)) := by
        apply mul_lt_mul'' h1 h2 (exp_pos _).le (exp_pos _).le
    _ = 2.7182818286 / (1 - d) := by ring
    _ ≤ y := hy

theorem q10 : (harmonic 7 : ℝ) + 2 * exp (harmonic 7) * log (harmonic 7) ≤
    lagarias (leeHarmonic 7) := by
  have hL := q5 7 4 (by norm_num)
  have hh : (harmonic 7 : ℝ) = 363 / 140 := by
    rw [q0]; norm_num [Finset.sum_range_succ]
  have hk : (harmonic 4 : ℝ) + harmonic (7 + 1 - 4) - 1 = 19 / 6 := by
    norm_num [q0, Finset.sum_range_succ]
  rw [hk] at hL
  rw [hh]
  refine q7 (L := 19 / 6) (by norm_num) (by norm_num) hL
    (q8 (by norm_num) (by norm_num)) ?_
  have he : (1774 : ℝ) / 1000 ≤ exp (19 / 6 - 363 / 140) := by
    have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 19 / 6 - 363 / 140 by norm_num) 5
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hl : (114 : ℝ) / 100 < log (19 / 6) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := q9 (d := 14 / 100) (y := 19 / 6) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2
    norm_num
  nlinarith [exp_pos (19 / 6 - 363 / 140 : ℝ)]

theorem q11 : (harmonic 8 : ℝ) + 2 * exp (harmonic 8) * log (harmonic 8) ≤
    lagarias (leeHarmonic 8) := by
  have hL := q5 8 4 (by norm_num)
  have hh : (harmonic 8 : ℝ) = 761 / 280 := by
    rw [q0]; norm_num [Finset.sum_range_succ]
  have hk : (harmonic 4 : ℝ) + harmonic (8 + 1 - 4) - 1 = 101 / 30 := by
    norm_num [q0, Finset.sum_range_succ]
  rw [hk] at hL
  rw [hh]
  refine q7 (L := 101 / 30) (by norm_num) (by norm_num) hL
    (q8 (by norm_num) (by norm_num)) ?_
  have he : (1859 : ℝ) / 1000 ≤ exp (101 / 30 - 761 / 280) := by
    have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 101 / 30 - 761 / 280 by norm_num)
    refine le_trans ?_ this
    norm_num
  have hl : (11 : ℝ) / 10 < log (101 / 30) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := q9 (d := 1 / 10) (y := 101 / 30) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2
    norm_num
  nlinarith [exp_pos (101 / 30 - 761 / 280 : ℝ)]

theorem q12 (n : ℕ) (hn : 9 ≤ n) (hk : (harmonic n : ℝ) + log 2 ≤
    (harmonic ((n + 1) / 2) : ℝ) + harmonic (n + 1 - (n + 1) / 2) - 1) :
    (harmonic n : ℝ) + 2 * exp (harmonic n) * log (harmonic n) ≤ lagarias (leeHarmonic n) := by
  have hL := q5 n ((n + 1) / 2) (by omega)
  have h1 : (1 : ℝ) ≤ harmonic n := by
    have := q1 (show 1 ≤ n by omega)
    rw [show (harmonic 1 : ℝ) = 1 by norm_num [q0]] at this
    exact this
  exact q6 h1 (le_trans hk hL)

theorem q13 (n : ℕ) (hn : 11 ≤ n) : (harmonic n : ℝ) + log 2 ≤
    (harmonic ((n + 1) / 2) : ℝ) + harmonic (n + 1 - (n + 1) / 2) - 1 := by
  set k := (n + 1) / 2 with hkdef
  set a := n + 1 - k with hadef
  have hk6 : 6 ≤ k := by omega
  have ha1 : 1 ≤ a := by omega
  have hna : n ≤ 2 * a := by omega
  have hH6 : (49 : ℝ) / 20 ≤ harmonic k := by
    have := q1 hk6
    rw [show (harmonic 6 : ℝ) = 49 / 20 by norm_num [q0, Finset.sum_range_succ]] at this
    exact this
  have hn2a : (harmonic n : ℝ) ≤ harmonic (2 * a) := q1 hna
  have hd := q4 a ha1
  have hl2 := log_two_lt_d9
  linarith

end OMA.P_mo_331228

theorem OMA.solution : type_of% @OMA.S_mo_331228.main := by
  intro n hn
  rcases (show n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with h | h | h | h | h
  · subst h; exact OMA.P_mo_331228.q10
  · subst h; exact OMA.P_mo_331228.q11
  · subst h
    apply OMA.P_mo_331228.q12 9 (by norm_num)
    norm_num [OMA.P_mo_331228.q0, Finset.sum_range_succ]
    linarith [Real.log_two_lt_d9]
  · subst h
    apply OMA.P_mo_331228.q12 10 (by norm_num)
    norm_num [OMA.P_mo_331228.q0, Finset.sum_range_succ]
    linarith [Real.log_two_lt_d9]
  · exact OMA.P_mo_331228.q12 n (by omega) (OMA.P_mo_331228.q13 n h)
