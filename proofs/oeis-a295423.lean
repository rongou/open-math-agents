import OMAStatements.S_oeis_a295423
import Mathlib

open Real Chebyshev
open ArithmeticFunction

namespace OMA.Aux295423

def fA_g (k : ℕ) : ℤ := (k:ℤ) - ((k/2 : ℕ):ℤ) - ((k/3 : ℕ):ℤ) - ((k/5 : ℕ):ℤ) + ((k/30 : ℕ):ℤ)

theorem fA_g_red (q r : ℕ) : fA_g (r + 30 * q) = fA_g r := by
  unfold fA_g
  have h2 : (r + 30*q)/2 = r/2 + 15*q := by omega
  have h3 : (r + 30*q)/3 = r/3 + 10*q := by omega
  have h5 : (r + 30*q)/5 = r/5 + 6*q := by omega
  have h30 : (r + 30*q)/30 = r/30 + q := by omega
  rw [h2, h3, h5, h30]; push_cast; ring

theorem fA_g_bounds (k : ℕ) : 0 ≤ fA_g k ∧ fA_g k ≤ 1 := by
  have hk : k = k % 30 + 30 * (k / 30) := by omega
  rw [hk, fA_g_red]
  have : k % 30 < 30 := Nat.mod_lt _ (by norm_num)
  generalize k % 30 = r at this
  interval_cases r <;> simp [fA_g]

theorem fA_g_one (k : ℕ) (h1 : 1 ≤ k) (h5 : k ≤ 5) : fA_g k = 1 := by
  interval_cases k <;> simp [fA_g]

theorem fA_legendre (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ d ∈ Finset.Ioc 0 N, Λ d * (((N / d : ℕ)) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih]
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hsplit : ∀ d ∈ Finset.Ioc 0 N, Λ d * (((N+1) / d : ℕ) : ℝ)
        = Λ d * ((N / d : ℕ) : ℝ) + (if d ∣ N + 1 then Λ d else 0) := by
      intro d hd
      by_cases h : d ∣ N + 1
      · rw [Nat.succ_div_of_dvd h]; simp [h]; ring
      · rw [Nat.succ_div_of_not_dvd h]; simp [h]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiv : Real.log ((N+1 : ℕ) : ℝ) = ∑ d ∈ Finset.Ioc 0 (N+1), (if d ∣ N + 1 then Λ d else 0) := by
      rw [← vonMangoldt_sum, ← Finset.sum_filter]
      congr 1
    rw [hdiv, Finset.sum_Ioc_succ_top (by omega)]
    simp
    ring

theorem fA_legendre_ext (M L : ℕ) (h : M ≤ L) :
    Real.log (M.factorial : ℝ) = ∑ d ∈ Finset.Ioc 0 L, Λ d * (((M / d : ℕ)) : ℝ) := by
  rw [fA_legendre, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) h]
  have : ∑ d ∈ Finset.Ioc M L, Λ d * (((M / d : ℕ)) : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_Ioc] at hd
    rw [Nat.div_eq_of_lt (by omega)]; simp
  rw [this, add_zero]

noncomputable def fA_C (n : ℕ) : ℝ :=
  Real.log ((30*n).factorial : ℝ) - Real.log ((15*n).factorial : ℝ) - Real.log ((10*n).factorial : ℝ)
    - Real.log ((6*n).factorial : ℝ) + Real.log (n.factorial : ℝ)

theorem fA_C_eq (n : ℕ) :
    fA_C n = ∑ d ∈ Finset.Ioc 0 (30*n), Λ d * ((fA_g (30*n/d) : ℤ) : ℝ) := by
  unfold fA_C
  rw [fA_legendre_ext (30*n) (30*n) le_rfl, fA_legendre_ext (15*n) (30*n) (by omega),
    fA_legendre_ext (10*n) (30*n) (by omega), fA_legendre_ext (6*n) (30*n) (by omega),
    fA_legendre_ext n (30*n) (by omega)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have e2 : 15*n/d = 30*n/d/2 := by
    rw [Nat.div_div_eq_div_mul, show 30*n = 2*(15*n) by ring, show d*2 = 2*d by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  have e3 : 10*n/d = 30*n/d/3 := by
    rw [Nat.div_div_eq_div_mul, show 30*n = 3*(10*n) by ring, show d*3 = 3*d by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  have e5 : 6*n/d = 30*n/d/5 := by
    rw [Nat.div_div_eq_div_mul, show 30*n = 5*(6*n) by ring, show d*5 = 5*d by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  have e30 : n/d = 30*n/d/30 := by
    rw [Nat.div_div_eq_div_mul, show d*30 = 30*d by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  rw [e2, e3, e5, e30]
  simp only [fA_g, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  ring

theorem fA_psi_nat (m : ℕ) : ψ (m : ℝ) = ∑ d ∈ Finset.Ioc 0 m, Λ d := by
  simp [Chebyshev.psi]

theorem fA_C_le (n : ℕ) : fA_C n ≤ ψ ((30*n : ℕ) : ℝ) := by
  rw [fA_C_eq, fA_psi_nat]
  apply Finset.sum_le_sum
  intro d hd
  have h1 := (fA_g_bounds (30*n/d)).2
  have h1' : ((fA_g (30*n/d) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h1
  have := vonMangoldt_nonneg (n := d)
  nlinarith

theorem fA_C_ge (n : ℕ) : ψ ((30*n : ℕ) : ℝ) - ψ ((5*n : ℕ) : ℝ) ≤ fA_C n := by
  rw [fA_C_eq, fA_psi_nat, fA_psi_nat,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (5*n)) (by omega : 5*n ≤ 30*n), add_sub_cancel_left,
    ← Finset.sum_Ioc_consecutive (fun d => Λ d * ((fA_g (30*n/d) : ℤ) : ℝ))
      (Nat.zero_le (5*n)) (by omega : 5*n ≤ 30*n)]
  have hA : 0 ≤ ∑ d ∈ Finset.Ioc 0 (5*n), Λ d * ((fA_g (30*n/d) : ℤ) : ℝ) := by
    apply Finset.sum_nonneg
    intro d hd
    have h0 := (fA_g_bounds (30*n/d)).1
    have h0' : (0:ℝ) ≤ ((fA_g (30*n/d) : ℤ) : ℝ) := by exact_mod_cast h0
    exact mul_nonneg vonMangoldt_nonneg h0'
  have hB : ∑ d ∈ Finset.Ioc (5*n) (30*n), Λ d * ((fA_g (30*n/d) : ℤ) : ℝ)
      = ∑ d ∈ Finset.Ioc (5*n) (30*n), Λ d := by
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Finset.mem_Ioc] at hd
    have hlo : 1 ≤ 30*n/d := (Nat.one_le_div_iff (by omega)).2 hd.2
    have hhi : 30*n/d ≤ 5 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
    rw [fA_g_one _ hlo hhi]; simp
  linarith


theorem fA_Lstir (m : ℕ) : (m:ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h1 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

theorem fA_Ustir (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ (m:ℝ) * Real.log m - m + Real.log m / 2 + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hanti := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at hanti
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula] at hanti
  have hpos : (0:ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
  rw [Real.log_mul (by norm_num) hpos.ne', Real.log_div hpos.ne' (Real.exp_pos 1).ne',
    Real.log_exp] at hanti
  simp at hanti
  push_cast at hanti ⊢
  nlinarith [hanti]


noncomputable def KK : ℝ := 14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5

theorem fA_logkn (k : ℝ) (n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    Real.log (k * n) = Real.log k + Real.log n :=
  Real.log_mul (by positivity) (by positivity)

theorem fA_logs : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 ∧
    Real.log 15 = Real.log 3 + Real.log 5 ∧ Real.log 10 = Real.log 2 + Real.log 5 ∧
    Real.log 6 = Real.log 2 + Real.log 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (30:ℝ) = 2*3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (15:ℝ) = 3*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (10:ℝ) = 2*5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  · rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem psi_lower_30 (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * KK - 3 * Real.log (30 * n) - 3 ≤ ψ (30 * n) := by
  have hC := fA_C_le n
  have a1 := fA_Lstir (30*n)
  have a2 := fA_Ustir (15*n) (by omega)
  have a3 := fA_Ustir (10*n) (by omega)
  have a4 := fA_Ustir (6*n) (by omega)
  have a5 := fA_Lstir n
  unfold fA_C at hC
  push_cast at hC a1 a2 a3 a4 a5 ⊢
  have hn0 : 0 < n := by omega
  rw [fA_logkn 30 n (by norm_num) hn0] at a1 ⊢
  rw [fA_logkn 15 n (by norm_num) hn0] at a2
  rw [fA_logkn 10 n (by norm_num) hn0] at a3
  rw [fA_logkn 6 n (by norm_num) hn0] at a4
  obtain ⟨l30, l15, l10, l6⟩ := fA_logs
  rw [l30] at a1 ⊢
  rw [l15] at a2
  rw [l10] at a3
  rw [l6] at a4
  have p2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have p3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have p5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have pn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  unfold KK
  linarith

theorem psi_diff_upper_30 (n : ℕ) (hn : 1 ≤ n) :
    ψ (30 * n) - ψ (5 * n) ≤ (n:ℝ) * KK + 2 * Real.log (30 * n) + 2 := by
  have hC := fA_C_ge n
  have a1 := fA_Ustir (30*n) (by omega)
  have a2 := fA_Lstir (15*n)
  have a3 := fA_Lstir (10*n)
  have a4 := fA_Lstir (6*n)
  have a5 := fA_Ustir n hn
  unfold fA_C at hC
  push_cast at hC a1 a2 a3 a4 a5 ⊢
  have hn0 : 0 < n := by omega
  rw [fA_logkn 30 n (by norm_num) hn0] at a1 ⊢
  rw [fA_logkn 15 n (by norm_num) hn0] at a2
  rw [fA_logkn 10 n (by norm_num) hn0] at a3
  rw [fA_logkn 6 n (by norm_num) hn0] at a4
  obtain ⟨l30, l15, l10, l6⟩ := fA_logs
  rw [l30] at a1 ⊢
  rw [l15] at a2
  rw [l10] at a3
  rw [l6] at a4
  have p2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have p3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have p5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have pn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  unfold KK
  linarith

end OMA.Aux295423

open Real Chebyshev
namespace OMA.Aux295423
theorem fB_KK_bounds : 25 ≤ KK ∧ KK ≤ 33 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3a : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h3b : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h5a : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have h5b : Real.log 5 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  unfold KK
  constructor <;> nlinarith

/-- upper bound by induction, with a fixed bound parameter M. -/
theorem fB_psi_upper (M : ℕ) (hM : 1 ≤ M) : ∀ n : ℕ, n ≤ M →
    ψ (30 * n) ≤ 6 / 5 * KK * n + (2 * Real.log (30 * M) + 2 + KK) * (Nat.clog 6 n + 1) + 200 := by
  obtain ⟨hKa, hKb⟩ := fB_KK_bounds
  have hLM : 0 ≤ Real.log (30 * M) := Real.log_nonneg (by
    have : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnM
    have hc0 : (0:ℝ) ≤ (Nat.clog 6 n : ℝ) := by positivity
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp only [Nat.cast_zero, mul_zero]
        rw [psi_eq_zero_of_lt_two (by norm_num)]
        nlinarith
      · have h1 := psi_le_const_mul_self (x := 30 * ((1:ℕ):ℝ)) (by positivity)
        have h4 : Real.log 4 < 2 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          have := Real.log_two_lt_d9; linarith
        rw [Nat.clog_one_right]
        simp only [Nat.cast_one, Nat.cast_zero, mul_one, zero_add] at h1 ⊢
        linarith
    · set m := (n + 5) / 6 with hm
      have hm1 : 1 ≤ m := by omega
      have hmn : m < n := by omega
      have h6 : n ≤ 6 * m := by omega
      have hcl : Nat.clog 6 n = Nat.clog 6 m + 1 := by
        rw [Nat.clog_of_one_lt (by norm_num) (by omega), show n + 6 - 1 = n + 5 by omega]
      have ihm := ih m hmn (by omega)
      have hd := psi_diff_upper_30 n (by omega)
      have hmono : ψ (5 * (n:ℝ)) ≤ ψ (30 * (m:ℝ)) := by
        apply psi_mono
        have : (n:ℝ) ≤ 6 * m := by exact_mod_cast h6
        linarith
      have hmr : (m:ℝ) * 6 ≤ n + 5 := by
        have : m * 6 ≤ n + 5 := by omega
        exact_mod_cast this
      have hlog : Real.log (30 * n) ≤ Real.log (30 * M) := by
        apply Real.log_le_log
        · have : (2:ℝ) ≤ n := by exact_mod_cast h
          linarith
        · have : (n:ℝ) ≤ M := by exact_mod_cast hnM
          linarith
      rw [hcl]
      push_cast
      have hc1 : (0:ℝ) ≤ (Nat.clog 6 m : ℝ) := by positivity
      nlinarith

theorem fB_theta_prime (N : ℕ) (hN : 1 ≤ N) (h : θ (N:ℝ) < θ (4 * (N:ℝ) / 3)) :
    ∃ p, p.Prime ∧ N < p ∧ 3 * p < 4 * N := by
  by_contra hne
  push Not at hne
  apply absurd h
  rw [not_lt]
  unfold theta
  rw [Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨hp0, hpx⟩, hpp⟩ := hp
    refine ⟨⟨hp0, ?_⟩, hpp⟩
    by_contra hlt
    push Not at hlt
    have h1 := hne p hpp hlt
    have h2 : (p:ℝ) ≤ 4 * N / 3 :=
      le_trans (Nat.cast_le.mpr hpx) (Nat.floor_le (by positivity))
    have h3 : 3 * p ≤ 4 * N := by
      have : ((3 * p : ℕ) : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h4 : 3 * p = 4 * N := le_antisymm h3 h1
    have h5 : 2 ∣ 3 * p := ⟨2 * N, by omega⟩
    have h6 : 2 ∣ p := ((Nat.Prime.dvd_mul Nat.prime_two).mp h5).resolve_left (by norm_num)
    have h7 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h6
    omega
  · intro i hi _
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hi
    exact Real.log_nonneg (by exact_mod_cast hi.1.1)

theorem fB_clog_le (n : ℕ) (hn : 1 < n) : (Nat.clog 6 n : ℝ) ≤ Real.log n + 1 := by
  have h := Nat.pow_pred_clog_lt_self (b := 6) (by norm_num) hn
  have hl6 : 1 ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have h2 : ((Nat.clog 6 n).pred : ℝ) * Real.log 6 < Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_lt_log (by positivity)
    exact_mod_cast h
  have h3 : Nat.clog 6 n ≤ (Nat.clog 6 n).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
  have h4 : (Nat.clog 6 n : ℝ) ≤ ((Nat.clog 6 n).pred : ℝ) + 1 := by exact_mod_cast h3
  have h5 : (0:ℝ) ≤ ((Nat.clog 6 n).pred : ℝ) := by positivity
  nlinarith

theorem prime_four_thirds_large (N : ℕ) (hN : 10 ^ 7 ≤ N) :
    ∃ p, p.Prime ∧ N < p ∧ 3 * p < 4 * N := by
  apply fB_theta_prime N (by omega)
  obtain ⟨hKa, hKb⟩ := fB_KK_bounds
  set X : ℝ := (N:ℝ) with hXdef
  have hX : (10000000:ℝ) ≤ X := by
    rw [hXdef]; exact_mod_cast (show 10000000 ≤ N by omega)
  -- upper side
  set n1 := (N + 29) / 30 with hn1
  have hn1a : 1 < n1 := by omega
  have hn1c : (n1:ℝ) * 30 ≤ X + 29 := by
    rw [hXdef]; exact_mod_cast (show n1 * 30 ≤ N + 29 by omega)
  have hn1d : X ≤ 30 * (n1:ℝ) := by
    rw [hXdef]; exact_mod_cast (show N ≤ 30 * n1 by omega)
  have hn1e : 30 * (n1:ℝ) ≤ 2 * X := by
    rw [hXdef]; exact_mod_cast (show 30 * n1 ≤ 2 * N by omega)
  have hup := fB_psi_upper n1 (by omega) n1 le_rfl
  have hψN : ψ X ≤ ψ (30 * n1) := psi_mono hn1d
  have hθN : θ X ≤ ψ X := theta_le_psi X
  -- lower side
  set n2 := 4 * N / 90 with hn2
  have hn2a : 1 ≤ n2 := by omega
  have hn2c : 4 * X ≤ (n2:ℝ) * 90 + 89 := by
    rw [hXdef]; exact_mod_cast (show 4 * N ≤ n2 * 90 + 89 by omega)
  have hn2d' : (n2:ℝ) * 90 ≤ 4 * X := by
    rw [hXdef]; exact_mod_cast (show n2 * 90 ≤ 4 * N by omega)
  have hn2d : 30 * (n2:ℝ) ≤ 4 * X / 3 := by linarith
  have hlow := psi_lower_30 n2 hn2a
  have hψy : ψ (30 * n2) ≤ ψ (4 * X / 3) := psi_mono hn2d
  have hy1 : (1:ℝ) ≤ 4 * X / 3 := by linarith
  have hθy := psi_sub_theta_le hy1
  -- logs
  set L := Real.log (2 * X) with hL
  have hlog2 : Real.log (30 * n2) ≤ L := by
    apply Real.log_le_log (by positivity); linarith
  have hlogy : Real.log (4 * X / 3) ≤ L := Real.log_le_log (by positivity) (by linarith)
  have hlogy0 : 0 ≤ Real.log (4 * X / 3) := Real.log_nonneg hy1
  have hlog1 : Real.log (30 * n1) ≤ L := Real.log_le_log (by positivity) hn1e
  have hlogn1 : Real.log n1 ≤ L := Real.log_le_log (by positivity) (by linarith)
  have hcl := fB_clog_le n1 hn1a
  have hsq : √(4 * X / 3) ≤ √(2 * X) := Real.sqrt_le_sqrt (by linarith)
  -- u substitution
  set u := (2 * X) ^ ((1:ℝ) / 6) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu6 : u ^ 6 = 2 * X := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hLu : L ≤ 6 * u := by
    have := Real.log_le_rpow_div (x := 2 * X) (ε := 1 / 6) (by positivity) (by norm_num)
    rw [← hu] at this
    have e : u / (1 / 6) = 6 * u := by ring
    rw [hL]; linarith
  have hS : √(2 * X) = u ^ 3 := by
    rw [← hu6, show u ^ 6 = (u ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hu16 : 16 ≤ u := by
    by_contra hc
    push Not at hc
    have : u ^ 6 < 16 ^ 6 := pow_lt_pow_left₀ hc hu0 (by norm_num)
    norm_num at this
    linarith
  -- products
  set P := 2 * √(4 * X / 3) * Real.log (4 * X / 3) with hP
  have hP1 : P ≤ 12 * u ^ 4 := by
    have := mul_le_mul hsq (hlogy.trans hLu) hlogy0 (Real.sqrt_nonneg _)
    rw [hS] at this
    calc P = 2 * (√(4 * X / 3) * Real.log (4 * X / 3)) := by rw [hP]; ring
      _ ≤ 2 * (u ^ 3 * (6 * u)) := by linarith
      _ = 12 * u ^ 4 := by ring
  set Q := (2 * Real.log (30 * n1) + 2 + KK) * ((Nat.clog 6 n1 : ℝ) + 1) with hQ
  have hP2 : Q ≤ 72 * u ^ 2 + 234 * u + 70 := by
    have := mul_le_mul (a := 2 * Real.log (30 * n1) + 2 + KK) (b := 12 * u + 35)
      (c := (Nat.clog 6 n1 : ℝ) + 1) (d := 6 * u + 2) (by linarith) (by linarith) (by positivity) (by linarith)
    calc Q = (2 * Real.log (30 * n1) + 2 + KK) * ((Nat.clog 6 n1 : ℝ) + 1) := hQ
      _ ≤ (12 * u + 35) * (6 * u + 2) := this
      _ = 72 * u ^ 2 + 234 * u + 70 := by ring
  set A := KK * (n1:ℝ) with hA
  set B := KK * (n2:ℝ) with hB
  have hup' : ψ (30 * (n1:ℝ)) ≤ 6 / 5 * A + Q + 200 := by
    have e : 6 / 5 * KK * (n1:ℝ) = 6 / 5 * A := by rw [hA]; ring
    linarith
  have hlow' : B - 3 * Real.log (30 * n2) - 3 ≤ ψ (30 * (n2:ℝ)) := by
    have e : (n2:ℝ) * KK = B := by rw [hB]; ring
    linarith
  have hBA : KK * X / 225 - 11 / 5 * KK ≤ B - 6 / 5 * A := by
    have h1 : (n2:ℝ) - 6 / 5 * n1 - (X / 225 - 11 / 5) ≥ 0 := by linarith
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ KK) h1
    have e : KK * ((n2:ℝ) - 6 / 5 * n1 - (X / 225 - 11 / 5)) =
      (B - 6 / 5 * A) - (KK * X / 225 - 11 / 5 * KK) := by rw [hA, hB]; ring
    linarith
  have hK25 : 25 * X / 225 - 55 ≤ KK * X / 225 - 11 / 5 * KK := by
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ KK - 25) (by linarith : (0:ℝ) ≤ X / 225 - 11 / 5)
    have e : (KK - 25) * (X / 225 - 11 / 5) = (KK * X / 225 - 11 / 5 * KK) - (25 * X / 225 - 55) := by
      ring
    linarith
  have hu2 : 256 ≤ u ^ 2 := by
    have := mul_le_mul hu16 hu16 (by norm_num) hu0
    calc (256:ℝ) = 16 * 16 := by norm_num
      _ ≤ u * u := this
      _ = u ^ 2 := by ring
  have hq1 : 256 * u ^ 4 ≤ u ^ 6 := by
    have := mul_le_mul_of_nonneg_right hu2 (pow_nonneg hu0 4)
    calc 256 * u ^ 4 ≤ u ^ 2 * u ^ 4 := this
      _ = u ^ 6 := by ring
  have hq2 : 256 * u ^ 2 ≤ u ^ 4 := by
    have := mul_le_mul_of_nonneg_right hu2 (pow_nonneg hu0 2)
    calc 256 * u ^ 2 ≤ u ^ 2 * u ^ 2 := this
      _ = u ^ 4 := by ring
  have hq3 : 16 * u ≤ u ^ 2 := by
    have := mul_le_mul_of_nonneg_right hu16 hu0
    calc 16 * u ≤ u * u := this
      _ = u ^ 2 := by ring
  linarith only [hθN, hψN, hup', hlow', hψy, hθy, hP1, hP2, hBA, hK25, hu6, hq1, hq2, hq3, hu16,
    hlog2, hLu]
end OMA.Aux295423

namespace OMA.Aux295423
theorem fM_key (N : ℕ) : ∀ p q : ℕ, p.Prime → q ≤ N → N < p → 3 * p < 4 * q →
    ∃ p, p.Prime ∧ N < p ∧ 3 * p < 4 * N :=
  fun p q hp hq hN h => ⟨p, hp, hN, by omega⟩

theorem prime_four_thirds (N : ℕ) (hN : 9 ≤ N) :
    ∃ p, p.Prime ∧ N < p ∧ 3 * p < 4 * N := by
  have key := fM_key N
  by_cases h11 : N < 11
  · exact key 11 9 (by norm_num) (by omega) h11 (by norm_num)
  by_cases h13 : N < 13
  · exact key 13 11 (by norm_num) (by omega) h13 (by norm_num)
  by_cases h17 : N < 17
  · exact key 17 13 (by norm_num) (by omega) h17 (by norm_num)
  by_cases h19 : N < 19
  · exact key 19 17 (by norm_num) (by omega) h19 (by norm_num)
  by_cases h23 : N < 23
  · exact key 23 19 (by norm_num) (by omega) h23 (by norm_num)
  by_cases h29 : N < 29
  · exact key 29 23 (by norm_num) (by omega) h29 (by norm_num)
  by_cases h37 : N < 37
  · exact key 37 29 (by norm_num) (by omega) h37 (by norm_num)
  by_cases h47 : N < 47
  · exact key 47 37 (by norm_num) (by omega) h47 (by norm_num)
  by_cases h61 : N < 61
  · exact key 61 47 (by norm_num) (by omega) h61 (by norm_num)
  by_cases h79 : N < 79
  · exact key 79 61 (by norm_num) (by omega) h79 (by norm_num)
  by_cases h103 : N < 103
  · exact key 103 79 (by norm_num) (by omega) h103 (by norm_num)
  by_cases h137 : N < 137
  · exact key 137 103 (by norm_num) (by omega) h137 (by norm_num)
  by_cases h181 : N < 181
  · exact key 181 137 (by norm_num) (by omega) h181 (by norm_num)
  by_cases h241 : N < 241
  · exact key 241 181 (by norm_num) (by omega) h241 (by norm_num)
  by_cases h317 : N < 317
  · exact key 317 241 (by norm_num) (by omega) h317 (by norm_num)
  by_cases h421 : N < 421
  · exact key 421 317 (by norm_num) (by omega) h421 (by norm_num)
  by_cases h557 : N < 557
  · exact key 557 421 (by norm_num) (by omega) h557 (by norm_num)
  by_cases h739 : N < 739
  · exact key 739 557 (by norm_num) (by omega) h739 (by norm_num)
  by_cases h983 : N < 983
  · exact key 983 739 (by norm_num) (by omega) h983 (by norm_num)
  by_cases h1307 : N < 1307
  · exact key 1307 983 (by norm_num) (by omega) h1307 (by norm_num)
  by_cases h1741 : N < 1741
  · exact key 1741 1307 (by norm_num) (by omega) h1741 (by norm_num)
  by_cases h2311 : N < 2311
  · exact key 2311 1741 (by norm_num) (by omega) h2311 (by norm_num)
  by_cases h3079 : N < 3079
  · exact key 3079 2311 (by norm_num) (by omega) h3079 (by norm_num)
  by_cases h4099 : N < 4099
  · exact key 4099 3079 (by norm_num) (by omega) h4099 (by norm_num)
  by_cases h5449 : N < 5449
  · exact key 5449 4099 (by norm_num) (by omega) h5449 (by norm_num)
  by_cases h7253 : N < 7253
  · exact key 7253 5449 (by norm_num) (by omega) h7253 (by norm_num)
  by_cases h9661 : N < 9661
  · exact key 9661 7253 (by norm_num) (by omega) h9661 (by norm_num)
  by_cases h12853 : N < 12853
  · exact key 12853 9661 (by norm_num) (by omega) h12853 (by norm_num)
  by_cases h17137 : N < 17137
  · exact key 17137 12853 (by norm_num) (by omega) h17137 (by norm_num)
  by_cases h22817 : N < 22817
  · exact key 22817 17137 (by norm_num) (by omega) h22817 (by norm_num)
  by_cases h30403 : N < 30403
  · exact key 30403 22817 (by norm_num) (by omega) h30403 (by norm_num)
  by_cases h40531 : N < 40531
  · exact key 40531 30403 (by norm_num) (by omega) h40531 (by norm_num)
  by_cases h54037 : N < 54037
  · exact key 54037 40531 (by norm_num) (by omega) h54037 (by norm_num)
  by_cases h72047 : N < 72047
  · exact key 72047 54037 (by norm_num) (by omega) h72047 (by norm_num)
  by_cases h96059 : N < 96059
  · exact key 96059 72047 (by norm_num) (by omega) h96059 (by norm_num)
  by_cases h128053 : N < 128053
  · exact key 128053 96059 (by norm_num) (by omega) h128053 (by norm_num)
  by_cases h170711 : N < 170711
  · exact key 170711 128053 (by norm_num) (by omega) h170711 (by norm_num)
  by_cases h227611 : N < 227611
  · exact key 227611 170711 (by norm_num) (by omega) h227611 (by norm_num)
  by_cases h303473 : N < 303473
  · exact key 303473 227611 (by norm_num) (by omega) h303473 (by norm_num)
  by_cases h404597 : N < 404597
  · exact key 404597 303473 (by norm_num) (by omega) h404597 (by norm_num)
  by_cases h539449 : N < 539449
  · exact key 539449 404597 (by norm_num) (by omega) h539449 (by norm_num)
  by_cases h719239 : N < 719239
  · exact key 719239 539449 (by norm_num) (by omega) h719239 (by norm_num)
  by_cases h958973 : N < 958973
  · exact key 958973 719239 (by norm_num) (by omega) h958973 (by norm_num)
  by_cases h1278623 : N < 1278623
  · exact key 1278623 958973 (by norm_num) (by omega) h1278623 (by norm_num)
  by_cases h1704809 : N < 1704809
  · exact key 1704809 1278623 (by norm_num) (by omega) h1704809 (by norm_num)
  by_cases h2273077 : N < 2273077
  · exact key 2273077 1704809 (by norm_num) (by omega) h2273077 (by norm_num)
  by_cases h3030767 : N < 3030767
  · exact key 3030767 2273077 (by norm_num) (by omega) h3030767 (by norm_num)
  by_cases h4041007 : N < 4041007
  · exact key 4041007 3030767 (by norm_num) (by omega) h4041007 (by norm_num)
  by_cases h5388007 : N < 5388007
  · exact key 5388007 4041007 (by norm_num) (by omega) h5388007 (by norm_num)
  by_cases h7183987 : N < 7183987
  · exact key 7183987 5388007 (by norm_num) (by omega) h7183987 (by norm_num)
  by_cases h9578627 : N < 9578627
  · exact key 9578627 7183987 (by norm_num) (by omega) h9578627 (by norm_num)
  by_cases h12771497 : N < 12771497
  · exact key 12771497 9578627 (by norm_num) (by omega) h12771497 (by norm_num)
  exact prime_four_thirds_large N (by omega)

end OMA.Aux295423

namespace OMA.Aux295423
open OMA.S_oeis_a295423

theorem fM_odd_div (a y : ℕ) (ha : Odd a) (hy : y ∣ a) (hlt : y < a) : 2 * y < a := by
  obtain ⟨k, rfl⟩ := hy
  have hk2 : k ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr ha) ⟨y, by ring⟩
  have hk1 : k ≠ 1 := by rintro rfl; omega
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have : 3 ≤ k := by omega
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h; simp at hlt
    · exact h
  nlinarith

theorem fM_odd_div_ge3 (a y : ℕ) (ha : Odd a) (hy : y ∣ a) (h1 : y ≠ 1) : 3 ≤ y := by
  have hyo : Odd y := Odd.of_dvd_nat ha hy
  have : y ≠ 0 := by rintro rfl; exact absurd hyo (by decide)
  have : y ≠ 2 := by rintro rfl; exact absurd hyo (by decide)
  omega

theorem fM_dvd_cases (a p d : ℕ) (hp : p.Prime) (hd : d ∣ a * p) :
    d ∣ a ∨ ∃ y, y ∣ a ∧ d = y * p := by
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hp).mp hz with rfl | rfl
  · left; simpa using hy
  · right; exact ⟨y, hy, rfl⟩

theorem fM_shape (a p : ℕ) (ha : Odd a) (hp : p.Prime) (hap : a < p) (hpa : p < 2 * a) :
    CentralBlock a p ∧ blockArea a p = a + p := by
  have ha0 : 0 < a := ha.pos
  have hn0 : a * p ≠ 0 := (Nat.mul_pos ha0 hp.pos).ne'
  refine ⟨⟨ha0, hap.le, ?_, ?_, ?_⟩, ?_⟩
  · intro d hd hlt
    rw [Nat.mem_divisors] at hd
    rcases fM_dvd_cases a p d hp hd.1 with h | ⟨y, hy, rfl⟩
    · exact fM_odd_div a d ha h hlt
    · have : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_dvd_iff] at hy; omega)
      nlinarith
  · intro d hd hlt
    rw [Nat.mem_divisors] at hd
    rcases fM_dvd_cases a p d hp hd.1 with h | ⟨y, hy, rfl⟩
    · have := Nat.le_of_dvd ha0 h; omega
    · have hy1 : y ≠ 1 := by rintro rfl; simp at hlt
      have := fM_odd_div_ge3 a y ha hy hy1
      nlinarith
  · intro d hd hl hh
    refine ⟨p, Nat.mem_divisors.mpr ⟨dvd_mul_left p a, hn0⟩, hh, by omega, le_rfl⟩
  · unfold blockArea
    have hfil : (a * p).divisors.filter (fun d => a ≤ d ∧ d ≤ p) = {a, p} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, -⟩, hl, hh⟩
        rcases fM_dvd_cases a p d hp hd with h | ⟨y, hy, rfl⟩
        · left; have := Nat.le_of_dvd ha0 h; omega
        · right
          have : y ≤ 1 := by
            by_contra hc
            have : 2 ≤ y := by omega
            nlinarith [hp.pos]
          have : y ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hy; omega
          have : y = 1 := by omega
          subst this; simp
      · rintro (rfl | rfl)
        · exact ⟨⟨dvd_mul_right _ _, hn0⟩, le_rfl, hap.le⟩
        · exact ⟨⟨dvd_mul_left _ _, hn0⟩, hap.le, le_rfl⟩
    rw [hfil, Finset.sum_pair (by omega)]

theorem fM_small_occurs : Occurs 8 ∧ Occurs 12 ∧ Occurs 16 := by
  refine ⟨⟨3, 5, ?_, ?_⟩, ⟨1, 6, ?_, ?_⟩, ⟨7, 9, ?_, ?_⟩⟩ <;>
    first | (unfold blockArea; decide) | (unfold CentralBlock; decide)

end OMA.Aux295423

namespace OMA.Aux295423
open OMA.S_oeis_a295423

instance fM_dec (l h : ℕ) : Decidable (CentralBlock l h) := by
  unfold CentralBlock; infer_instance

theorem fM_neg_aux : ∀ h, h < 15 → ∀ l, l < h + 1 → CentralBlock l h →
    blockArea l h ≠ 2 ∧ blockArea l h ≠ 4 ∧ blockArea l h ≠ 6 ∧ blockArea l h ≠ 10 ∧
      blockArea l h ≠ 14 := by
  unfold blockArea
  decide

end OMA.Aux295423

namespace OMA.Aux295423
open OMA.S_oeis_a295423

theorem fM_area_ge (l h : ℕ) (hc : CentralBlock l h) : h ≤ blockArea l h := by
  obtain ⟨hl, hlh, -⟩ := hc
  unfold blockArea
  have hmem : h ∈ (l*h).divisors.filter (fun d => l ≤ d ∧ d ≤ h) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_mul_left _ _, (Nat.mul_pos hl (by omega)).ne'⟩, hlh, le_rfl⟩
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem

theorem fM_not_occurs (s : ℕ) (hs : s ∈ ([2, 4, 6, 10, 14] : List ℕ)) : ¬ Occurs s := by
  rintro ⟨l, h, hc, ha⟩
  have h1 := fM_area_ge l h hc
  have h2 := hc.2.1
  have hs' : s ≤ 14 := by simp at hs; omega
  have := fM_neg_aux h (by omega) l (by omega) hc
  simp at hs
  omega

theorem fM_occurs (s : ℕ) (hs0 : 0 < s) (he : Even s)
    (hs : s ∉ ([2, 4, 6, 10, 14] : List ℕ)) : Occurs s := by
  obtain ⟨k, rfl⟩ := he
  by_cases hk : 9 ≤ k
  · obtain ⟨p, hp, h1, h2⟩ := prime_four_thirds k hk
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hpo : Odd p := hp.odd_of_ne_two hp2
    have hao : Odd (k + k - p) := by
      obtain ⟨j, hj⟩ := hpo
      exact ⟨k - j - 1, by omega⟩
    obtain ⟨hc, harea⟩ := fM_shape (k + k - p) p hao hp (by omega) (by omega)
    exact ⟨k + k - p, p, hc, by rw [harea]; omega⟩
  · have hsm := fM_small_occurs
    simp at hs
    have : k = 4 ∨ k = 6 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl
    · exact hsm.1
    · exact hsm.2.1
    · exact hsm.2.2

end OMA.Aux295423

theorem OMA.solution : type_of% @OMA.S_oeis_a295423.main := by
  intro s hs0 he
  exact ⟨fun h hm => OMA.Aux295423.fM_not_occurs s hm h,
    fun h => OMA.Aux295423.fM_occurs s hs0 he h⟩
