import OMAReductions.R_Erdos699_erdos_699_R3_H1_R1
import Mathlib

-- Reduction Erdos699.erdos_699.R3.H1.R1.H2.R1 of step Erdos699.erdos_699.R3.H1.R1.H2
-- Credit: @goldjoshua81-dev

/-!
# A prime in `(N, 12 N / 11]` for `N ≥ 8000`: four pieces

Write `ψ N = ∑_{n ≤ N} Λ n`. Below `2 ^ 44` a chain of certified primes, each less than `12/11` times the
previous one, covers every window (`H1`). Above `2 ^ 44` it is enough to know
`0.958015 N - 4427 √N ≤ ψ N ≤ 1.042454 N + 5915 √N` for all `N` (`E699Q4W.nagura12_large`, proved below:
if `(N, 12 N / 11]` had no prime, `θ` would be constant there and the two bounds collide).
These bounds come from 9 bootstrap rounds of Chebyshev weight systems on the divisors of 13860, each round
using the bounds of the previous one; they are cut into three pieces of three rounds:
* `H2`: the bounds after round 2;
* `H3`: the bounds after round 2 imply those after round 5;
* `H4`: the bounds after round 5 imply those after round 8.

Credit: @goldjoshua81-dev. Chebyshev-weight machinery adapted from @TheLittleOne1234
(proofs/OeisA110835.conjecture.R2.H1.lean).
-/

/- from B3Base -/
section
/-! Chebyshev-weight machinery adapted from TheLittleOne1234's proof OeisA110835.conjecture.R2.H1 (open-math-agents main). -/
open Real Finset ArithmeticFunction

namespace E699Q4W

/-- `T N = log N!`. -/
private noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
private noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
private def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
private noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

end E699Q4W

namespace E699Q4W

/-- `g y = y log y - y`. -/
private noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
private noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end E699Q4W

namespace E699Q4W

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

end E699Q4W

namespace E699Q4W

end E699Q4W

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace E699Q4W

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
private abbrev Weights := List (ℕ × ℤ)

private def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

private noncomputable def CW : Weights → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T (N / p.1) + CW W N

theorem CW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW W N = ∑ n ∈ Ioc 0 N, Λ n * (fW W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW, fW]
  | cons p W ih =>
    rw [CW, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- Runs: a list of triples `(α, β, w)`, meaning `w · 1[α ≤ t < β]`. -/
private abbrev Runs := List (ℕ × ℕ × ℕ)

private def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

private noncomputable def SR : Runs → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S (N / r.1) - S (N / r.2.1)) + SR R N

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

theorem SR_eq (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n * (hR R (N / n) : ℝ) = SR R N := by
  induction R with
  | nil => simp [hR, SR]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR, ← ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)),
      ← run_sum r.1 r.2.1 N hr.1 hr.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR, Int.cast_add]
    split_ifs <;> push_cast <;> ring

/-- Lower-bound structure: if `fW + hR ≤ Q` pointwise, then `CW + SR ≤ Q ψ`. -/
theorem lower_struct (W : Weights) (R : Runs) (Q : ℕ) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q) (N : ℕ) :
    CW W N + SR R N ≤ Q * S N := by
  rw [CW_eq W hW, ← SR_eq R hR1, ← Finset.sum_add_distrib, S, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (fW W (N / n) : ℝ) + (hR R (N / n) : ℝ) ≤ Q := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- Upper-bound structure: if `hR ≤ fW` pointwise, then `SR ≤ CW`. -/
theorem upper_struct (W : Weights) (R : Runs) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR R k ≤ fW W k) (N : ℕ) :
    SR R N ≤ CW W N := by
  rw [CW_eq W hW, ← SR_eq R hR1]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (hR R (N / n) : ℝ) ≤ (fW W (N / n) : ℝ) := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-! ### Periodicity: pointwise conditions from finitely many checks -/

theorem fW_add (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW W (P + k) = fW W P + fW W k := by
  induction W with
  | nil => simp [fW]
  | cons p W ih =>
    simp only [fW]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      Nat.add_div_of_dvd_right (hP p (by simp))]
    push_cast; ring

theorem fW_periodic (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0) (k : ℕ) :
    fW W k = fW W (k % P) := by
  have key : ∀ q r, fW W (P * q + r) = fW W r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show P * (q + 1) + r = P + (P * q + r) by ring, fW_add W P hP, h0, zero_add, ih]
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact key _ _

theorem hR_eq_zero (R : Runs) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR R k = 0 := by
  induction R with
  | nil => simp [hR]
  | cons r R ih =>
    simp only [hR]
    rw [ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))]
    have := hB r (by simp)
    rw [if_neg (by omega)]; simp

/-- Lower pointwise condition from a finite certificate. -/
theorem lower_pt (W : Weights) (R : Runs) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0)
    (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → fW W k + hR R k ≤ Q)
    (hper : ∀ k < P, fW W k ≤ Q) : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, add_zero, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

/-- Upper pointwise condition from a finite certificate. -/
theorem upper_pt (W : Weights) (R : Runs) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → hR R k ≤ fW W k)
    (hper : ∀ k < P, 0 ≤ fW W k) : ∀ k, 1 ≤ k → hR R k ≤ fW W k := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

end E699Q4W

namespace E699Q4W

private noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

private noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

private noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

private noncomputable def absW : Weights → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW W

theorem gW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW W N = N * (Real.log N - 1) * meanW W + N * KW W := by
  induction W with
  | nil => simp [gW, meanW, KW]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW, meanW, KW]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g, Real.log_div hN.ne' hd.ne']
    field_simp
    ring

theorem CW_ge (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW W N - absW W * (Real.log N + 1) ≤ CW W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem CW_le (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW W N ≤ gW W N + absW W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem meanW_mul (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW W = fW W P := by
  induction W with
  | nil => simp [meanW, fW]
  | cons p W ih =>
    simp only [meanW, fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

/-- With mean zero (`fW W P = 0`), the weighted sum is `K_W · N` up to `O(log N)`. -/
theorem CW_bounds (W : Weights) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW W * N - absW W * (Real.log N + 1) ≤ CW W N ∧
    CW W N ≤ KW W * N + absW W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW W = 0 := by
    have := meanW_mul W P hP hW0
    rw [h0] at this
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    simpa [hP'] using this
  have hg := gW_eq W hW0 N (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW_ge W hW N hN
  have b := CW_le W hW N hN
  constructor <;> nlinarith

end E699Q4W

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace E699Q4W

theorem log_le_sqrt' (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 7359 / 10000 * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have he : (271813 / 100000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hs hepos)
  rw [Real.log_div hs.ne' hepos.ne', Real.log_exp] at h
  have h2 : Real.sqrt N / Real.exp 1 ≤ Real.sqrt N / (271813 / 100000) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  have h3 : Real.log (Real.sqrt N) ≤ Real.sqrt N / (271813 / 100000) := by linarith
  have h4 : Real.log N = 2 * Real.log (Real.sqrt N) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; push_cast; ring
  rw [h4]; linarith

theorem log_pow_ratio (p a b : ℕ) (hp : 0 < p) :
    1 - (2 : ℝ) ^ b / (p : ℝ) ^ a ≤ a * Real.log p - b * Real.log 2 ∧
    a * Real.log p - b * Real.log 2 ≤ (p : ℝ) ^ a / 2 ^ b - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : (0 : ℝ) < (p : ℝ) ^ a / 2 ^ b := by positivity
  have hl : Real.log ((p : ℝ) ^ a / 2 ^ b) = a * Real.log p - b * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hr
    rw [hl, inv_div] at this; exact this
  · have := Real.log_le_sub_one_of_pos hr
    rw [hl] at this; exact this

theorem log3_lo : (1098612247 : ℝ) / 1000000000 ≤ Real.log 3 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log3_hi : Real.log 3 ≤ (1098612331 : ℝ) / 1000000000 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log5_lo : (201179719 : ℝ) / 125000000 ≤ Real.log 5 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log5_hi : Real.log 5 ≤ (201179759 : ℝ) / 125000000 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log7_lo : (389181887 : ℝ) / 200000000 ≤ Real.log 7 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log7_hi : Real.log 7 ≤ (97295543 : ℝ) / 50000000 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log2_lo' : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_hi' : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

theorem log_6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_10 : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_14 : Real.log 14 = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_21 : Real.log 21 = Real.log 3 + Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_35 : Real.log 35 = Real.log 5 + Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

end E699Q4W

namespace E699Q4W

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end E699Q4W

namespace E699Q4W

/-- Generic prime chain with ratio `u / v`. -/
private def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

end E699Q4W

namespace E699Q4W

/-! ## Generic bootstrap rounds (Grok Bot) -/

private def LB (L e : ℝ) : Prop := ∀ N : ℕ, L * N - e * Real.sqrt N ≤ S N
private def UB (U e : ℝ) : Prop := ∀ N : ℕ, S N ≤ U * N + e * Real.sqrt N

private def rt (a : ℕ) : ℕ := Nat.sqrt (a * 1000000)
private noncomputable def rr (a : ℕ) : ℝ := 1000 / (rt a : ℝ)

theorem rt_pos (a : ℕ) (ha : 1 ≤ a) : 0 < rt a := by
  unfold rt
  exact Nat.sqrt_pos.2 (by omega)

theorem rr_nonneg (a : ℕ) : 0 ≤ rr a := by unfold rr; positivity

theorem sqrt_div_le (N a : ℕ) (ha : 1 ≤ a) :
    Real.sqrt ((N / a : ℕ) : ℝ) ≤ rr a * Real.sqrt N := by
  apply sqrt_le_mul _ _ _ (rr_nonneg a)
  have h1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := floor_le N a
  have hrt : rt a * rt a ≤ a * 1000000 := Nat.sqrt_le (a * 1000000)
  have hrt0 : (0 : ℝ) < rt a := by exact_mod_cast rt_pos a ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hrtR : (rt a : ℝ) * rt a ≤ a * 1000000 := by exact_mod_cast hrt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) / a ≤ rr a ^ 2 * N := by
    unfold rr
    rw [div_le_iff₀ ha0]
    rw [show ((1000 : ℝ) / (rt a : ℝ)) ^ 2 * N * a = (1000000 * a) * N / ((rt a) * (rt a)) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private noncomputable def gainR (L U : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L / r.1 - U / r.2.1) + gainR L U R

private noncomputable def errR (L eL eU : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L + eL * rr r.1 + eU * rr r.2.1) + errR L eL eU R

theorem SR_ge (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) {L U eL eU : ℝ}
    (hL0 : 0 ≤ L) (hU0 : 0 ≤ U) (heL : 0 ≤ eL) (heU : 0 ≤ eU)
    (hLB : LB L eL) (hUB : UB U eU) (N : ℕ) (hN : 1 ≤ N) :
    gainR L U R * N - errR L eL eU R * Real.sqrt N ≤ SR R N := by
  induction R with
  | nil => simp [gainR, errR, SR]
  | cons r R ih =>
    have ih' := ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq))
    have hr := hR1 r (by simp)
    simp only [gainR, errR, SR]
    have ha := hLB (N / r.1)
    have hb := hUB (N / r.2.1)
    have g1 := cast_div_gt N r.1
    have f2 := floor_le N r.2.1
    have q1 := sqrt_div_le N r.1 hr.1
    have q2 := sqrt_div_le N r.2.1 (le_trans hr.1 hr.2)
    have hs1 := one_le_sqrt_nat N hN
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    have hw : (0 : ℝ) ≤ r.2.2 := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) < r.1 := by exact_mod_cast hr.1
    have hb0 : (0 : ℝ) < r.2.1 := by exact_mod_cast (le_trans hr.1 hr.2)
    have e1 : L * ((N : ℝ) / r.1) - L ≤ L * ((N / r.1 : ℕ) : ℝ) := by nlinarith
    have e2 : U * ((N / r.2.1 : ℕ) : ℝ) ≤ U * ((N : ℝ) / r.2.1) := mul_le_mul_of_nonneg_left f2 hU0
    have e3 : eL * Real.sqrt ((N / r.1 : ℕ) : ℝ) ≤ eL * (rr r.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q1 heL
    have e4 : eU * Real.sqrt ((N / r.2.1 : ℕ) : ℝ) ≤ eU * (rr r.2.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q2 heU
    have e5 : L ≤ L * Real.sqrt N := by nlinarith
    have key : (L / r.1 - U / r.2.1) * N - (L + eL * rr r.1 + eU * rr r.2.1) * Real.sqrt N ≤
        S (N / r.1) - S (N / r.2.1) := by
      have : L / r.1 * N = L * ((N : ℝ) / r.1) := by ring
      have : U / r.2.1 * N = U * ((N : ℝ) / r.2.1) := by ring
      nlinarith
    have := mul_le_mul_of_nonneg_left key hw
    nlinarith

theorem absW_nonneg (W : Weights) : 0 ≤ absW W := by
  induction W with
  | nil => simp [absW]
  | cons p W ih => simp only [absW]; positivity

theorem lower_round (W : Weights) (R : Runs) (Q P : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q)
    {K A G E L1 e1 : ℝ} (hK : K ≤ KW W) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hL1 : Q * L1 ≤ K + G) (he1 : A * (7359 / 10000 + 1) + E ≤ Q * e1) :
    LB L1 e1 := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hs := lower_struct W R Q hW0 hR1 hpt N
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).1
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmain : (Q : ℝ) * (L1 * N - e1 * Real.sqrt N) ≤ Q * S N := by
    have hL1N : (Q : ℝ) * L1 * N ≤ (K + G) * N := mul_le_mul_of_nonneg_right hL1 hN0
    have he1N : (A * (7359 / 10000 + 1) + E) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

theorem upper_round (W : Weights) (R : Runs) (Q P b0 : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hb0 : 2 ≤ b0)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR ((1, b0, Q) :: R) k ≤ fW W k)
    {K A G E U1 e1 : ℝ} (hK : KW W ≤ K) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hU1 : K - G + Q * U1 / b0 ≤ Q * U1) (he1 : A * (7359 / 10000 + 1) + E + Q * e1 * rr b0 ≤ Q * e1)
    (he0 : 0 ≤ e1) (hU0 : 0 ≤ U1) :
    UB U1 e1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hR1' : ∀ r ∈ ((1, b0, Q) :: R : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_rfl, by simp; omega⟩
    · exact hR1 r hr
  have hs := upper_struct W ((1, b0, Q) :: R) hW0 hR1' hpt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).2
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hih := ih (N / b0) (Nat.div_lt_self hN (by omega))
  have f0 := floor_le N b0
  have q0 := sqrt_div_le N b0 (by omega)
  have hb0R : (0 : ℝ) < b0 := by exact_mod_cast (show 0 < b0 by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have t1 : U1 * ((N / b0 : ℕ) : ℝ) ≤ U1 * ((N : ℝ) / b0) := mul_le_mul_of_nonneg_left f0 hU0
  have t2 : e1 * Real.sqrt ((N / b0 : ℕ) : ℝ) ≤ e1 * (rr b0 * Real.sqrt N) :=
    mul_le_mul_of_nonneg_left q0 he0
  have hU1N : (K - G + Q * U1 / b0) * N ≤ Q * U1 * N := mul_le_mul_of_nonneg_right hU1 hN0
  have he1N : (A * (7359 / 10000 + 1) + E + Q * e1 * rr b0) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
    mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
  have hdiv : (Q : ℝ) * U1 / b0 * N = Q * (U1 * ((N : ℝ) / b0)) := by
    field_simp
  have hmain : (Q : ℝ) * S N ≤ Q * (U1 * N + e1 * Real.sqrt N) := by
    push_cast at hs
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

end E699Q4W
end

/- from B3Win (nagura12_large) -/
section
namespace E699Q4W
open Real

theorem nagura12_large (hL : LB ((191603 : ℝ) / 200000) 4427) (hU : UB ((521227 : ℝ) / 500000) 5915)
    (N : ℕ) (hN : 17592186044416 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 12 * N / 11 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hLM := hL M
  have hUN := hU N
  have hN0 : (17592186044416 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (4194304 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMge : (12 * N - 10 : ℝ) / 11 ≤ M := by
    have : 12 * N ≤ 11 * M + 10 := by omega
    have : (12 : ℝ) * N ≤ 11 * M + 10 := by exact_mod_cast this
    linarith
  have hMle : (M : ℝ) ≤ 12 / 11 * N := by
    have : 11 * M ≤ 12 * N := by omega
    have : (11 : ℝ) * M ≤ 12 * N := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((26112 : ℝ) / 25000) * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 4194304 = 22 * Real.log 2 := by
    rw [show (4194304 : ℝ) = 2 ^ 22 by norm_num, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ Real.log 4194304 + (s / 4194304 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 4194304 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 30 + s / 2097152 := by
    linarith [log2_hi']
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((26112 : ℝ) / 25000) * s) * (30 + s / 2097152) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hsqM0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  have hSN : S N ≤ (521227 : ℝ) / 500000 * s ^ 2 + 5915 * s := by rw [← hsN]; exact hUN
  have hSM : (191603 : ℝ) / 200000 * M - 4427 * ((26112 : ℝ) / 25000 * s) ≤ S M := by
    nlinarith
  have hkey : S M ≤ S N + 2 * ((((26112 : ℝ) / 25000) * s) * (30 + s / 2097152)) := by
    have : Chebyshev.theta (M : ℝ) = Chebyshev.theta (N : ℝ) := hth
    linarith
  have hMs : (12 * s ^ 2 - 10 : ℝ) / 11 ≤ M := by rw [← hsN]; exact hMge
  have hss : 4194304 * s ≤ s * s := by nlinarith
  nlinarith

end E699Q4W
end

namespace OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1

/-- The window below `2 ^ 44`. -/
def H1 : Prop := ∀ N : ℕ, 8000 ≤ N → N < 17592186044416 → ∃ p : ℕ, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N

/-- Chebyshev bounds after round 2. -/
def H2 : Prop :=
  (∀ N : ℕ, (476721 : ℝ) / 500000 * N - 704 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (32603 : ℝ) / 31250 * N + 995 * Real.sqrt N)

/-- Rounds 3 to 5. -/
def H3 : Prop :=
  ((∀ N : ℕ, (476721 : ℝ) / 500000 * N - 704 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (32603 : ℝ) / 31250 * N + 995 * Real.sqrt N)) →
    (∀ N : ℕ, (956797 : ℝ) / 1000000 * N - 2057 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (130333 : ℝ) / 125000 * N + 2804 * Real.sqrt N)

/-- Rounds 6 to 8. -/
def H4 : Prop :=
  ((∀ N : ℕ, (956797 : ℝ) / 1000000 * N - 2057 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (130333 : ℝ) / 125000 * N + 2804 * Real.sqrt N)) →
    (∀ N : ℕ, (191603 : ℝ) / 200000 * N - 4427 * Real.sqrt N ≤ ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) ∧
      (∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n ≤ (521227 : ℝ) / 500000 * N + 5915 * Real.sqrt N)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos699_erdos_699_R3_H1_R1.H2 := by
  intro k1 k2 k3 k4 N hN
  by_cases h : N < 17592186044416
  · exact k1 N hN h
  · obtain ⟨hl, hu⟩ := k4 (k3 k2)
    exact E699Q4W.nagura12_large (fun M => hl M) (fun M => hu M) N (by omega)

end OMA.R_Erdos699_erdos_699_R3_H1_R1_H2_R1
