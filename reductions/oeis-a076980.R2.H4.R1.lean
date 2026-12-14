import OMAReductions.R_oeis_a076980_R2
-- Credit: @Ethant35

/-!
# Primes immediately below Leyland numbers

The shifted-edge problem asks whether a prime gap ending at a prime
q = v - 1 can contain another Leyland value u strictly after p + 1.
Theorem obstruction excludes the full range through v = 2^30 and
eliminates all comparable representations unconditionally.

H1 concerns only one endpoint at a time. H2 concerns no primes. For
ordered crossing pairs (a,b), (x,y) with a < x ≤ y < b, H2 needs just
one exponent b, computable from a, x and y. The core estimate is that
a^b ≤ 5 x^y / 4 forces the reverse power b^a to be at most y^x / 2.
Thus it suffices to consider a^b strictly between x^y + y^x / 4
and x^y + y^x. Even exact coincidences of dominant powers are removed.
When b and y share a divisor, the required range shrinks further.
-/

/-! Nagura's interval theorem. Adapted from the formalization by @TheLittleOne1234
in proofs/OeisA110835.conjecture.R2.H1.lean, via proofs/oeis-a102237.lean and
@RoaringRagnar in proofs/oeis-a291545.lean. The analytic functions are local
to lemmas here. The finite range uses List.IsChain. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a291545.lean#L4-L521 (via LTS Wiki)

namespace OMA.R_oeis_a076980_R2_H4_R1

namespace Intervals

open Real Finset ArithmeticFunction

set_option maxHeartbeats 4000000 in
theorem weightBounds :
  let T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)
  let S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n
  let C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)
  (∀ N : ℕ, C N ≤ S N) ∧
  (∀ N : ℕ, S N - S (N / 6) ≤ C N) ∧
  (∀ N : ℕ, (S N - S (N / 6)) + (S (N / 7) - S (N / 10)) ≤ C N) := by
  intro T S C
  have divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
      m.divisors = (Ioc 0 m).filter (· ∣ m) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h, hm⟩

  /- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
  have T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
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

  have T_div (N d : ℕ) (hd : 0 < d) :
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

  /- Chebyshev's weight function. -/
  let fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
    + ((k / 30 : ℕ) : ℤ)

  have fC_nonneg (k : ℕ) : 0 ≤ fC k := by unfold fC; omega
  have fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
  have fC_eq_one_a (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 5) : fC k = 1 := by unfold fC; omega
  have fC_eq_one_b (k : ℕ) (h1 : 7 ≤ k) (h2 : k ≤ 9) : fC k = 1 := by unfold fC; omega

  have fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
      - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
    unfold fC
    rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
  have C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
    unfold C
    rw [T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
      T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [fC_cast]
    simp only [Nat.div_div_eq_div_mul]
    ring

  have C_le_S (N : ℕ) : C N ≤ S N := by
    rw [C_eq]
    unfold S
    apply Finset.sum_le_sum
    intro n _
    have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
    have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
    nlinarith

  have sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
      ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
    (Finset.sum_Ioc_consecutive f hab hbc).symm

  have S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
    unfold S
    rw [sum_split 0 a b (Nat.zero_le a) hab]; ring

  /- The telescoping comparison used for the upper bounds. -/
  have S_upper_aux (N : ℕ) : (S N - S (N / 6)) + (S (N / 7) - S (N / 10)) ≤ C N := by
    have h10_7 : N / 10 ≤ N / 7 := Nat.div_le_div_left (by norm_num) (by norm_num)
    have h7_6 : N / 7 ≤ N / 6 := Nat.div_le_div_left (by norm_num) (by norm_num)
    have h6 : N / 6 ≤ N := Nat.div_le_self N 6
    rw [S_sub _ _ h6, S_sub _ _ h10_7, C_eq, sum_split 0 (N / 10) N (Nat.zero_le _) (h10_7.trans (h7_6.trans h6)),
      sum_split (N / 10) (N / 7) N h10_7 (h7_6.trans h6), sum_split (N / 7) (N / 6) N h7_6 h6]
    have hA : 0 ≤ ∑ n ∈ Ioc 0 (N / 10), Λ n * (fC (N / n) : ℝ) :=
      Finset.sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (by exact_mod_cast fC_nonneg _)
    have hC : 0 ≤ ∑ n ∈ Ioc (N / 7) (N / 6), Λ n * (fC (N / n) : ℝ) :=
      Finset.sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (by exact_mod_cast fC_nonneg _)
    have hB : ∑ n ∈ Ioc (N / 10) (N / 7), Λ n * (fC (N / n) : ℝ) = ∑ n ∈ Ioc (N / 10) (N / 7), Λ n := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
      have k1 : 7 ≤ N / n := (Nat.le_div_iff_mul_le hn0).mpr (by
        have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hn.2; linarith)
      have k2 : N / n < 10 := (Nat.div_lt_iff_lt_mul hn0).mpr (by
        have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)).mp hn.1; linarith)
      rw [fC_eq_one_b _ k1 (by omega)]; simp
    have hD : ∑ n ∈ Ioc (N / 6) N, Λ n * (fC (N / n) : ℝ) = ∑ n ∈ Ioc (N / 6) N, Λ n := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
      have k1 : 1 ≤ N / n := Nat.div_pos hn.2 hn0
      have k2 : N / n < 6 := (Nat.div_lt_iff_lt_mul hn0).mpr (by
        have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 6)).mp hn.1; linarith)
      rw [fC_eq_one_a _ k1 (by omega)]; simp
    rw [hB, hD]
    linarith

  have S_upper_aux1 (N : ℕ) : S N - S (N / 6) ≤ C N := by
    have := S_upper_aux N
    have : 0 ≤ S (N / 7) - S (N / 10) := by
      rw [S_sub _ _ (Nat.div_le_div_left (by norm_num) (by norm_num))]
      exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    linarith
  exact ⟨C_le_S, S_upper_aux1, S_upper_aux⟩

set_option maxHeartbeats 4000000 in
theorem factorialBounds :
  let T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)
  let C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)
  let A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  (∀ N : ℕ, 1 ≤ N → A * N - 5 / 2 * Real.log N - 3 ≤ C N) ∧
  (∀ N : ℕ, 1 ≤ N → C N ≤ A * N + 4 * Real.log N + 2) := by
  intro T C A
  /- `g y = y log y - y`. -/
  let g (y : ℝ) : ℝ := y * Real.log y - y

  /- Tangent-line inequality for the convex function `g`. -/
  have g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
    unfold g
    rcases hb.eq_or_lt with rfl | hb
    · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
    · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
      rw [Real.log_div hb.ne' ha.ne', inv_div] at h
      have h2 : b * (1 - a / b) = b - a := by field_simp
      have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
      nlinarith

  have g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
    have := g_tangent (a := 1) one_pos hy
    simp [g] at this ⊢; linarith

  have T_zero : T 0 = 0 := by simp [T]

  have T_ge (M : ℕ) : g M ≤ T M := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [g, T]
    · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
      have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
      unfold g T; linarith

  have T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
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

  have log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

  have T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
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

  have T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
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

  have g_comb (N : ℝ) (hN : 0 < N) :
      g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
    have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    unfold g A
    rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
      Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
    ring

  have C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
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

  have C_le (N : ℕ) (hN : 1 ≤ N) : C N ≤ A * N + 4 * Real.log N + 2 := by
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    have e := g_comb N h0
    have a1 := T_le N hN
    have a2 := T_div_ge N 2 hN (by norm_num)
    have a3 := T_div_ge N 3 hN (by norm_num)
    have a5 := T_div_ge N 5 hN (by norm_num)
    have a30 := T_div_le N 30 hN (by norm_num)
    push_cast at a2 a3 a5 a30
    unfold C
    linarith
  exact ⟨C_ge, C_le⟩

set_option maxHeartbeats 6000000 in
theorem nagura_large : ∀ N : ℕ, 9000000 ≤ N → ∃ p, p.Prime ∧ N < p ∧ 5 * p ≤ 6 * N := by
  let T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)
  let S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n
  let C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)
  let A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5
  obtain ⟨C_le_S, S_upper_aux1, S_upper_aux⟩ := weightBounds
  obtain ⟨C_ge, C_le⟩ := factorialBounds
  change ∀ N, C N ≤ S N at C_le_S
  change ∀ N, S N - S (N / 6) ≤ C N at S_upper_aux1
  change ∀ N, (S N - S (N / 6)) + (S (N / 7) - S (N / 10)) ≤ C N at S_upper_aux
  change ∀ N : ℕ, 1 ≤ N → A * N - 5 / 2 * Real.log N - 3 ≤ C N at C_ge
  change ∀ N : ℕ, 1 ≤ N → C N ≤ A * N + 4 * Real.log N + 2 at C_le
  have psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
    simp [Chebyshev.psi, S]

  have S_nonneg (N : ℕ) : 0 ≤ S N :=
    Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  have log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

  /- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
  have S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [S]
    · exact (C_ge N hN).trans (C_le_S N)
  have log2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have log2_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)

  have log3_ge : 19 / 12 * Real.log 2 ≤ Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ 19) ≤ Real.log ((3 : ℝ) ^ 12) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

  have log3_le : Real.log 3 ≤ 65 / 41 * Real.log 2 := by
    have h : Real.log ((3 : ℝ) ^ 41) ≤ Real.log ((2 : ℝ) ^ 65) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

  have log5_ge : 65 / 28 * Real.log 2 ≤ Real.log 5 := by
    have h : Real.log ((2 : ℝ) ^ 65) ≤ Real.log ((5 : ℝ) ^ 28) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

  have log5_le : Real.log 5 ≤ 7 / 3 * Real.log 2 := by
    have h : Real.log ((5 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 7) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

  have A_ge : (0.92 : ℝ) ≤ A := by
    unfold A; nlinarith [log2_gt, log3_ge, log5_ge]

  have A_le : A ≤ (0.93 : ℝ) := by
    unfold A; nlinarith [log2_lt, log3_le, log5_le, log2_gt]

  have A_nonneg : 0 ≤ A := le_trans (by norm_num) A_ge

  have sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
      Real.sqrt m ≤ k * Real.sqrt N := by
    rcases le_or_gt 0 N with hN | hN
    · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
        rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
      exact Real.sqrt_le_sqrt h
    · have : m ≤ 0 := by nlinarith [sq_nonneg k]
      rw [Real.sqrt_eq_zero'.mpr this]
      exact mul_nonneg hk (Real.sqrt_nonneg _)

  have log_le_two_sqrt (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 2 * (Real.sqrt N - 1) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
    have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
    have := Real.log_le_sub_one_of_pos hs
    calc Real.log N = Real.log (Real.sqrt N ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (Real.sqrt N) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * (Real.sqrt N - 1) := by linarith

  have cast_div_le' (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

  have cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor ((N : ℝ) / d)
    rwa [Nat.floor_div_eq_div] at this

  /- Chebyshev's upper bound, explicit: `ψ(N) ≤ (6/5) A N + 14 √N`. -/
  have S_le_U1 (N : ℕ) : S N ≤ 6 / 5 * A * N + 14 * Real.sqrt N := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [S]
    have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
    have hc := C_le N hN
    have hs := S_upper_aux1 N
    have hm : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
      have := cast_div_le' N 6; push_cast at this; exact this
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hsq : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ 41 / 100 * Real.sqrt N :=
      sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
    have hlog := log_le_two_sqrt N hN
    have hA := mul_le_mul_of_nonneg_left hm A_nonneg
    nlinarith [Real.sqrt_nonneg (N : ℝ)]

  /- Bootstrapped upper bound: `ψ(N) ≤ (1026/875) A N + 30 √N`, and `1026/875 < 6/5`. -/
  have S_le_U2 (N : ℕ) : S N ≤ 1026 / 875 * A * N + 30 * Real.sqrt N := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [S]
    have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
    have hl7 := S_ge (N / 7)
    have hu10 := S_le_U1 (N / 10)
    have hc := C_le N hN
    have hs := S_upper_aux N
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
      have := cast_div_le' N 6; push_cast at this; exact this
    have m7 : (N : ℝ) / 7 - 1 < ((N / 7 : ℕ) : ℝ) := by
      have := cast_div_gt N 7; push_cast at this; exact this
    have m10 : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := by
      have := cast_div_le' N 10; push_cast at this; exact this
    have sq6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ 41 / 100 * Real.sqrt N :=
      sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
    have sq10 : Real.sqrt ((N / 10 : ℕ) : ℝ) ≤ 317 / 1000 * Real.sqrt N :=
      sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
    have l7 : Real.log ((N / 7 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 7)
    have hlog := log_le_two_sqrt N hN
    have a6 := mul_le_mul_of_nonneg_left m6 A_nonneg
    have a7 := mul_le_mul_of_nonneg_left m7.le A_nonneg
    have a10 := mul_le_mul_of_nonneg_left m10 A_nonneg
    have hAle := A_le
    nlinarith [Real.sqrt_nonneg (N : ℝ)]

  have theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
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
      push Not at hc
      exact absurd hpM (not_le.mpr (h p hp hc))
    · rintro ⟨⟨h0, hpN⟩, hp⟩
      exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩
  intro N hN
  by_contra hcon
  push Not at hcon
  set M := 6 * N / 5 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hL := S_ge M
  have hU := S_le_U2 N
  -- real-number bookkeeping
  have hN0 : (9000000 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs3 : (3000 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMle : (M : ℝ) ≤ 6 / 5 * N := by
    have : 5 * M ≤ 6 * N := by omega
    have : (5 : ℝ) * M ≤ 6 * N := by exact_mod_cast this
    linarith
  have hMge : (6 * N - 4 : ℝ) / 5 ≤ M := by
    have : 6 * N ≤ 5 * M + 4 := by omega
    have : (6 : ℝ) * N ≤ 5 * M + 4 := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ 10955 / 10000 * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  -- log M ≤ log 2 + 2 log s ≤ 0.7 + 2 (log 3000 + s/3000 - 1)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlog3000 : Real.log 3000 ≤ 12 * Real.log 2 := by
    have h : Real.log (3000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 12) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at h
  have hlogs : Real.log s ≤ Real.log 3000 + (s / 3000 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 3000 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 1534 / 100 + s / 1500 := by
    have := log2_lt
    nlinarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (10955 / 10000 * s) * (1534 / 100 + s / 1500) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hAM := mul_le_mul_of_nonneg_left hMge A_nonneg
  have hA := A_ge
  have hAN : 0.92 * (N : ℝ) ≤ A * N := mul_le_mul_of_nonneg_right hA (by linarith)
  have hss : 3000 * s ≤ s * s := by nlinarith
  rw [hsN] at hAN hAM hU
  nlinarith

theorem chain_cover (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) →
    List.IsChain (fun a b : ℕ => 5 * b ≤ 6 * a) (a :: l) →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    rw [List.isChain_cons_cons] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, by omega⟩
    · push Not at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

set_option maxHeartbeats 1500000 in
theorem nagura (x : ℕ) (hx : 25 ≤ x) : ∃ p, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x := by
  rcases lt_or_ge x 9000000 with h | h
  · let primeChain : List ℕ := [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089, 1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009, 5056781, 6068137, 7281751, 8738101, 10485721]
    have hpr : ∀ p ∈ primeChain, p.Prime := by
      simp only [primeChain, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true]
      norm_num
    have hch : List.IsChain (fun a b : ℕ => 5 * b ≤ 6 * a) (25 :: primeChain) := by
      simp only [primeChain, List.isChain_cons_cons, List.isChain_singleton, and_true]
      norm_num
    exact chain_cover primeChain 25 hpr hch x hx ⟨10485721, by simp [primeChain], by omega⟩
  · exact nagura_large x h

end Intervals

open OMA.S_oeis_a076980

lemma ordered {v : ℕ} (hv : IsLeyland v) (h : 3 < v) :
    ∃ x y : ℕ, 2 ≤ x ∧ x ≤ y ∧ v = x^y + y^x := by
  rcases hv with h3 | ⟨x,y,hx,hy,e⟩
  · omega
  rcases le_total x y with hl | hl
  · exact ⟨x,y,hx,hl,e⟩
  · exact ⟨y,x,hy,hl,e.trans (Nat.add_comm ..)⟩

/- For each possible prime endpoint below the cutoff we certify an empty
interval of Leyland values. Other endpoints have a small proper divisor. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma small_table {m : ℕ} (hm : IsLeyland m) (hb : m ≤ 2^30) :
    ((m ≤ 3 ∨ 7 ≤ m) ∧ (m ≤ 18 ∨ 31 ≤ m) ∧ (m ≤ 32 ∨ 53 ≤ m) ∧
    (m ≤ 332 ∨ 367 ≤ m) ∧ (m ≤ 948 ∨ 1123 ≤ m) ∧
    (m ≤ 18788 ∨ 20411 ≤ m) ∧ (m ≤ 1941764 ∨ 2012173 ≤ m)) ∧
    (m = 3 ∨ m = 8 ∨ m = 32 ∨ m = 54 ∨ m = 368 ∨ m = 1124 ∨ m = 20412 ∨
      m = 2012174 ∨ ∃ d ∈ [2,3,5,7,11,13,17,23,31,59,61,179],
        1 < d ∧ d < m-1 ∧ (m-1) % d = 0) := by
  rcases le_or_gt m 3 with h | h
  · have := (OMA.R_oeis_a076980_R2.leyland_small (m := m) (by omega)).mp hm
    have : m = 3 := by omega
    subst m
    decide
  obtain ⟨x,y,hx,hxy,rfl⟩ := ordered hm h
  have hx10 : x < 11 := by
    by_contra! hh
    have f := (Nat.pow_le_pow_left hh 11).trans
      (Nat.pow_le_pow_right (by omega : 0 < x) (hh.trans hxy))
    norm_num at f hb
    omega
  have hy30 : y < 31 := by
    by_contra! hh
    have f := (Nat.pow_le_pow_left hx 31).trans
      (Nat.pow_le_pow_right (by omega : 0 < x) hh)
    norm_num at f hb
    omega
  have tab : ∀ i ∈ List.range 11, ∀ j ∈ List.range 31, 2 ≤ i → i ≤ j →
      let m := i^j + j^i
      m ≤ 2^30 →
      ((m ≤ 3 ∨ 7 ≤ m) ∧ (m ≤ 18 ∨ 31 ≤ m) ∧ (m ≤ 32 ∨ 53 ≤ m) ∧
      (m ≤ 332 ∨ 367 ≤ m) ∧ (m ≤ 948 ∨ 1123 ≤ m) ∧
      (m ≤ 18788 ∨ 20411 ≤ m) ∧ (m ≤ 1941764 ∨ 2012173 ≤ m)) ∧
      (m = 3 ∨ m = 8 ∨ m = 32 ∨ m = 54 ∨ m = 368 ∨ m = 1124 ∨ m = 20412 ∨
        m = 2012174 ∨ ∃ d ∈ [2,3,5,7,11,13,17,23,31,59,61,179],
          1 < d ∧ d < m-1 ∧ (m-1) % d = 0) := by decide +kernel
  exact tab x (List.mem_range.mpr hx10) y (List.mem_range.mpr hy30) hx hxy hb

lemma small_edges {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (clearGap : ∀ z, p < z → z < q → ¬ Nat.Prime z)
    (hu : IsLeyland u) (hv : IsLeyland v) (hpu : p+2 ≤ u) (huq : u < q)
    (e : v = q+1) (hb : v ≤ 2^30) : False := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7⟩ := (small_table hu (by omega)).1
  have hp2 := hp.two_le
  rcases (small_table hv hb).2 with t|t|t|t|t|t|t|t|⟨d,_,hd,hlt,hmod⟩
  · omega
  · omega
  · exact clearGap 17 (by omega) (by omega) (by norm_num)
  · exact clearGap 31 (by omega) (by omega) (by norm_num)
  · exact clearGap 331 (by omega) (by omega) (by norm_num)
  · exact clearGap 947 (by omega) (by omega) (by norm_num)
  · exact clearGap 18787 (by omega) (by omega) (by norm_num)
  · exact clearGap 1941763 (by omega) (by omega) (by norm_num)
  · rw [show v - 1 = q by omega] at hmod hlt
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hmod) with hd | hd <;> omega

/- Elementary estimates for the two powers in an ordered Leyland sum. -/
lemma increment {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    (n+1)^a ≤ 3*n^a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (ha.trans han)
  have hs : (n : ℝ) + 1 ≤ Real.exp (1 / (n : ℝ)) * n := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / (n : ℝ))) hn.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hn.ne', add_comm] at h
  have he : Real.exp (1 / (n : ℝ)) ^ a ≤ 3 := by
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr ?_).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hn).mpr (by exact_mod_cast han)
  have h := (pow_le_pow_left₀ (by positivity) hs a)
  rw [mul_pow] at h
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n : ℝ)^a))

lemma lead {a x : ℕ} (ha : 3 ≤ a) (hax : a ≤ x) : x^a ≤ a^x := by
  induction x, hax using Nat.le_induction with
  | base => exact le_rfl
  | succ x hx ih =>
    rw [pow_succ]
    rw [Nat.mul_comm (a^x)]
    exact (increment (by omega) hx).trans (Nat.mul_le_mul ha ih)

lemma dominant {x y : ℕ} (hx : 2 ≤ x) (hy : 10 ≤ y) (hxy : x ≤ y) : y^x ≤ x^y := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    induction y, hy using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith [ih (by omega)]
  · exact lead h hxy

lemma lead_factor {a x : ℕ} (ha : 3 ≤ a) (hax : a < x) :
    5*x^a ≤ 4*a^x := by
  induction x, hax using Nat.le_induction with
  | base =>
    rcases eq_or_lt_of_le ha with h | h
    · subst a
      decide
    change 5*(a+1)^a ≤ 4*a^(a+1)
    have h1 := increment (show 1 ≤ a by omega) le_rfl
    rw [pow_succ]
    have hu := Nat.mul_le_mul_right (a^a) (show 4 ≤ a by omega)
    rw [Nat.mul_comm (a^a)]
    omega
  | succ x hx ih =>
    have h := increment (show 1 ≤ a by omega) (show a ≤ x by omega)
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (a^x) ha]

lemma product_bound {a b x y : ℕ} (ha : 3 ≤ a) (hax : a < x) (hxy : x ≤ y)
    (h : 4*a^b ≤ 5*x^y) : a*b ≤ x*y := by
  have r : (a : ℝ)^b ≤ 5/4 * (x : ℝ)^y := by
    have h' : 4*(a : ℝ)^b ≤ 5*(x : ℝ)^y := by exact_mod_cast h
    linarith
  have t : 5/4 * (x : ℝ)^a ≤ (a : ℝ)^x := by
    have h' : 5*(x : ℝ)^a ≤ 4*(a : ℝ)^x := by exact_mod_cast lead_factor ha hax
    linarith
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < a)).mp
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ = ((a : ℝ)^b)^a := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (5/4 * (x : ℝ)^y)^a := pow_le_pow_left₀ (by positivity) r _
    _ = (5/4 : ℝ)^a * ((x : ℝ)^a)^y := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm y]
    _ ≤ (5/4 : ℝ)^y * ((x : ℝ)^a)^y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = (5/4 * (x : ℝ)^a)^y := (mul_pow ..).symm
    _ ≤ ((a : ℝ)^x)^y := pow_le_pow_left₀ (by positivity) t _
    _ = (a : ℝ)^(x*y) := (pow_mul ..).symm

lemma reverse_scale {a x y : ℕ} (ha : 1 ≤ a) (hax : a < x) (hy : 6 ≤ y) :
    2 * x^a * y^a ≤ a^a * y^x := by
  induction x, hax using Nat.le_induction with
  | base =>
    change 2 * (a+1)^a * y^a ≤ a^a * y^(a+1)
    have h := increment ha le_rfl
    rw [pow_succ]
    calc
      _ ≤ 6 * a^a * y^a := Nat.mul_le_mul_right _ (by omega)
      _ ≤ y * a^a * y^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy)
      _ = _ := by ring
  | succ x hx ih =>
    have h := increment ha (show a ≤ x by omega)
    calc
      _ ≤ 3 * (2 * x^a * y^a) := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ y * (a^a * y^x) := Nat.mul_le_mul (by omega) ih
      _ = _ := by rw [pow_succ]; ring

lemma quadratic_scale {x y : ℕ} (hx : 4 ≤ x) (hxy : x ≤ y) (hy : 10 ≤ y) :
    2*(x*y)^2 ≤ y^x := by
  rw [mul_pow, ← mul_assoc]
  induction x, hx using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_right (y^2) (show 2*4^2 ≤ y^2 by nlinarith)]
  | succ x hx ih =>
    have h := increment (show 1 ≤ 2 by decide) (show 2 ≤ x by omega)
    calc
      _ ≤ 3 * (2 * x^2 * y^2) := by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ y * y^x := Nat.mul_le_mul (by omega) (ih (by omega))
      _ = _ := by rw [pow_succ, Nat.mul_comm]

lemma quadratic_le {x y : ℕ} (hx : 3 ≤ x) (hxy : x ≤ y) (hy : 10 ≤ y) :
    (x*y)^2 ≤ y^x := by
  rcases eq_or_lt_of_le hx with e | h
  · subst x
    rw [mul_pow, pow_succ y 2, Nat.mul_comm (y^2)]
    exact Nat.mul_le_mul_right _ (by omega)
  · have := quadratic_scale h hxy hy
    omega

lemma reverse_power {a b x y : ℕ} (ha : 2 ≤ a) (hax : a < x)
    (hxy : x ≤ y) (hy : 10 ≤ y) (h : 4*a^b ≤ 5*x^y) :
    2*b^a ≤ y^x := by
  rcases eq_or_lt_of_le ha with e | h3
  · subst a
    have hb : 2^b ≤ (2*x)^y := by
      rw [mul_pow]
      have hk := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ y by omega)
      have : 2*x^y ≤ 2^y*x^y := Nat.mul_le_mul_right _ hk
      omega
    by_cases hx : x = 3
    · subst x
      have hk : 4*2^b ≤ 4*4^y := by
        have hs : 5*3^y ≤ 4*4^y := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
          rw [pow_succ, pow_succ]
          have := Nat.pow_le_pow_left (by decide : 3 ≤ 4) j
          omega
        exact h.trans hs
      have hb2 : b ≤ 2*y := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
        rw [pow_mul]
        change 2^b ≤ 4^y
        omega)
      calc
        _ ≤ 2*(2*y)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb2 2)
        _ = 8*y^2 := by ring
        _ ≤ y*y^2 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    · have hx4 : 4 ≤ x := by omega
      have dbl : 2*x ≤ 2^x := by
        clear h hxy hb hx hax
        induction x, hx4 using Nat.le_induction with
        | base => decide
        | succ x hx ih => rw [pow_succ]; omega
      have hb2 : b ≤ x*y := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (by rw [pow_mul]; exact hb.trans (Nat.pow_le_pow_left dbl _))
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb2 2)).trans (quadratic_scale hx4 hxy hy)
  · have hab := product_bound h3 hax hxy h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^a by positivity)
    calc
      _ = 2*(a*b)^a := by rw [mul_pow]; ring
      _ ≤ 2*(x*y)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
      _ = 2*x^a*y^a := by rw [mul_pow, mul_assoc]
      _ ≤ _ := reverse_scale (by omega) hax (by omega)

/- The larger summand at least doubles when either coordinate is raised.
For the base step this uses that the exponent is at least the base. -/
lemma double_base {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : 2*a^b ≤ (a+1)^b := by
  have aux (n : ℕ) : (a+n)*a^n ≤ a*(a+1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = ((a+n+1)*a)*a^n := by rw [pow_succ]; ring
        _ ≤ ((a+n)*(a+1))*a^n := Nat.mul_le_mul_right _ (by nlinarith)
        _ = ((a+n)*a^n)*(a+1) := by ring
        _ ≤ (a*(a+1)^n)*(a+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ, mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  calc
    _ = (a+a)*a^b := by ring
    _ ≤ (a+b)*a^b := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := aux b

lemma monotone_pair {a b x y : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hax : a ≤ x) (hby : b ≤ y) : a^b + b^a ≤ x^y + y^x := by
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  exact Nat.add_le_add
    ((Nat.pow_le_pow_left hax _).trans (Nat.pow_le_pow_right hx hby))
    ((Nat.pow_le_pow_left hby _).trans (Nat.pow_le_pow_right hy hax))

lemma comparable {a b x y : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : 10 ≤ b)
    (hax : a ≤ x) (hby : b ≤ y) (h : a^b+b^a < x^y+y^x) :
    3*(a^b+b^a) ≤ 2*(x^y+y^x) := by
  have hl := dominant ha hb hab
  have h1 : b^a ≤ y^x :=
    (Nat.pow_le_pow_left hby _).trans (Nat.pow_le_pow_right (by omega) hax)
  have h2 : 2*a^b ≤ x^y := by
    rcases eq_or_lt_of_le hax with he | he
    · subst x
      have hlt : b < y := by
        by_contra! h'
        have : b = y := by omega
        subst b
        omega
      calc
        _ ≤ a * a^b := Nat.mul_le_mul_right _ ha
        _ = a^(b+1) := by rw [pow_succ, Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hlt
    · exact (double_base ha hab).trans
        ((Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by omega) hby))
  omega

lemma ten_le_exponent {x y : ℕ} (hxy : x ≤ y) (h : 2 * 9^9 < x^y+y^x) :
    10 ≤ y := by
  by_contra! hy
  have bound {i j : ℕ} (hi : i ≤ 9) (hj : j ≤ 9) : i^j ≤ 9^9 :=
    (Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right (by decide) hj)
  have := bound (show x ≤ 9 by omega) (show y ≤ 9 by omega)
  have := bound (show y ≤ 9 by omega) (show x ≤ 9 by omega)
  omega

lemma must_cross {a b x y : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hb : 10 ≤ b) (hlt : a^b+b^a < x^y+y^x)
    (hnear : 5*(x^y+y^x) < 6*(a^b+b^a)) :
    (a < x ∧ y < b) ∨ (x < a ∧ b < y) := by
  have h1 : ¬ (a ≤ x ∧ b ≤ y) := by
    rintro ⟨h1,h2⟩
    have := comparable ha hab hb h1 h2 hlt
    omega
  have h2 : ¬ (x ≤ a ∧ y ≤ b) := by
    rintro ⟨h1,h2⟩
    exact hlt.not_ge (monotone_pair hx hxy h1 h2)
  omega

/- In the narrow window only one exponent is possible at a given base. -/
lemma exponent_unique {a b x y : ℕ} (ha : 2 ≤ a) (hax : a < x)
    (hxy : x ≤ y) (hy : 10 ≤ y)
    (lo : x^y < a^b) (hi : a^b < x^y+y^x) : b = Nat.log a (x^y+y^x-1) := by
  have hdom := dominant (by omega) hy hxy
  have hu : x^y+y^x-1 < a^(b+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (a^b) ha
    omega
  have hpos : 0 < a^b := by positivity
  exact Nat.le_antisymm (Nat.le_log_of_pow_le ha (by omega))
    (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hu))

/- A common exponent d forces a gap of at least the (d-1)st power
of the smaller root, and hence its square dominates the smaller power. -/
lemma common_power {a b x y : ℕ} (hx : 2 ≤ x) (hy : 10 ≤ y)
    (h : ¬ b.Coprime y) (lo : x^y < a^b) (hi : a^b < x^y+y^x) :
    x^y < (y^x)^2 := by
  have hg := Nat.gcd_pos_of_pos_right b (show 0 < y by omega)
  change ¬ b.gcd y = 1 at h
  obtain ⟨s,hs⟩ := Nat.gcd_dvd_left b y
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right b y
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  have hp : 1 ≤ j := by omega
  rw [hj] at hs ht
  let A := x^t
  let B := a^s
  have e : x^y = A^(j+1) := by rw [ht, Nat.mul_comm, pow_mul]
  have f : a^b = B^(j+1) := by rw [hs, Nat.mul_comm, pow_mul]
  rw [e, f] at lo hi
  have hab : A < B := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) lo
  have gap : A^(j+1) + A^j ≤ B^(j+1) := calc
    _ = A^j * (A+1) := by rw [pow_succ, Nat.mul_add, mul_one]
    _ ≤ B^j * B := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
    _ = _ := (pow_succ ..).symm
  have hAj : A^j < y^x := by omega
  have hpos : 0 < A := pow_pos (by omega) _
  calc
    _ = A^(j+1) := e
    _ ≤ A^(j*2) := Nat.pow_le_pow_right hpos (by omega)
    _ = (A^j)^2 := pow_mul ..
    _ < _ := Nat.pow_lt_pow_left hAj (by decide)

/- Noncoprime exponents can therefore occur only near the diagonal. -/
lemma long_exponent {x y : ℕ} (hx : 3 ≤ x) (hxy : 5*x ≤ y) : (y^x)^2 ≤ x^y := by
  induction y, hxy using Nat.le_induction with
  | base =>
    have hx' : 25 ≤ x^3 := by
      have := Nat.pow_le_pow_left hx 3
      omega
    have h : (5*x)^2 ≤ x^5 := by
      rw [mul_pow, show 5 = 3+2 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ hx'
    calc
      _ = ((5*x)^2)^x := by rw [← pow_mul, ← pow_mul, Nat.mul_comm x 2]
      _ ≤ (x^5)^x := Nat.pow_le_pow_left h _
      _ = _ := (pow_mul ..).symm
  | succ y hy ih =>
    have h := increment (show 1 ≤ x*2 by omega) (show x*2 ≤ y by omega)
    rw [← pow_mul] at ih ⊢
    calc
      _ ≤ 3*y^(x*2) := h
      _ ≤ x*x^y := Nat.mul_le_mul hx ih
      _ = _ := by rw [pow_succ, Nat.mul_comm]

/-- A one-sided prime bound at a sparse set of endpoints. No second
Leyland value is involved. The width is polynomial in the parameters. -/
def H1 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → x ≤ y → 2^30 < x^y+y^x →
    let q := x^y+y^x-1
    q.Prime → ∃ r : ℕ, r.Prime ∧ r < q ∧ 4*(q-r) ≤ (x*y)^2

/-- A prime-free Diophantine problem in three variables. Only the last
power below the sum can matter, and only in the last three quarters of
the interval from the dominant power to the full sum. -/
def H2 : Prop :=
  ∀ a x y : ℕ, 2 ≤ a → a < x → x ≤ y → 10 ≤ y →
    let w := x^y + y^x
    let b := Nat.log a (w-1)
    4*x^y + y^x < 4*a^b → a^b < w →
    (b.Coprime y ∨ (y < 5*x ∧ x^y < (y^x)^2)) →
    let t := a^b + b^a
    (t+1 < w → 4*t + (x*y)^2 ≤ 4*w) ∧
    (w+1 < t → 4*w + (a*b)^2 ≤ 4*t)

/- The scale is sharp for general ordered pairs: if n = 2^k and
b = 1+k*n then the sums at (n,n) and (2,b) differ by exactly b^2.
Such gaps preclude a uniform multiplicative separation theorem. -/
lemma binary_diagonal (k : ℕ) :
    let n := 2^k
    let b := 1+k*n
    4*(n^n+n^n)+(2*b)^2 = 4*(2^b+b^2) := by
  intro n b
  have h : 2^b = 2*n^n := by
    dsimp [b, n]
    rw [pow_add, pow_mul, pow_one]
  rw [h]
  ring

lemma edge_scale {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : 10 ≤ b) :
    (a*b)^2 ≤ 4*b^a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    rw [mul_pow]
    exact le_rfl
  · have := quadratic_le h hab hb
    omega

lemma crossed_separation (hsep : H2) {a b x y : ℕ} (ha : 2 ≤ a)
    (hax : a < x) (hxy : x ≤ y) (hyb : y < b) (hy : 10 ≤ y) :
    (a^b+b^a+1 < x^y+y^x → 4*(a^b+b^a) + (x*y)^2 ≤ 4*(x^y+y^x)) ∧
    (x^y+y^x+1 < a^b+b^a → 4*(x^y+y^x) + (a*b)^2 ≤ 4*(a^b+b^a)) := by
  have hd := dominant (show 2 ≤ x by omega) hy hxy
  have hx : 3 ≤ x := by omega
  by_cases hh : x^y+y^x ≤ a^b
  · have := edge_scale ha (show a ≤ b by omega) (by omega)
    omega
  by_cases hl : 4*a^b ≤ 4*x^y+y^x
  · have hr := reverse_power ha hax hxy hy (show 4*a^b ≤ 5*x^y by omega)
    have := quadratic_le hx hxy hy
    omega
  have lo : x^y < a^b := by omega
  have hi : a^b < x^y+y^x := by omega
  have hc : b.Coprime y ∨ (y < 5*x ∧ x^y < (y^x)^2) := by
    by_cases hg : b.Coprime y
    · exact Or.inl hg
    have hg' := common_power (by omega) hy hg lo hi
    exact Or.inr ⟨lt_of_not_ge fun h => hg'.not_ge (long_exponent hx h), hg'⟩
  have e := exponent_unique ha hax hxy hy lo hi
  subst b
  exact hsep a x y ha hax hxy hy (by omega) hi hc

/-- Unconditional localization. Small endpoints, widely separated values
and comparable pairs are all excluded without either hypothesis. -/
theorem obstruction {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (clearGap : ∀ z, p < z → z < q → ¬ Nat.Prime z)
    (hu : IsLeyland u) (hv : IsLeyland v) (hpu : p+2 ≤ u) (huq : u < q)
    (e : v = q+1) :
    2^30 < v ∧ 5*v < 6*u ∧
    ∃ a b x y : ℕ, 2 ≤ a ∧ a ≤ b ∧ 10 ≤ b ∧ 2 ≤ x ∧ x ≤ y ∧ 10 ≤ y ∧
      u = a^b + b^a ∧ v = x^y + y^x ∧ ((a < x ∧ y < b) ∨ (x < a ∧ b < y)) := by
  have hvbig : 2^30 < v := lt_of_not_ge (small_edges hp hq clearGap hu hv hpu huq e)
  have hp25 : 25 ≤ p := by
    by_contra! hp'
    exact clearGap 29 (by omega) (by omega) (by norm_num)
  obtain ⟨r,hr,hpr,hrp⟩ := Intervals.nagura p hp25
  have hqr : q ≤ r := le_of_not_gt fun h => clearGap r hpr h hr
  have hclose : 5*v < 6*u := by omega
  obtain ⟨a,b,ha,hab,eu⟩ := ordered hu (by omega)
  obtain ⟨x,y,hx,hxy,ev⟩ := ordered hv (by omega)
  have hb := ten_le_exponent hab (by omega)
  have hy := ten_le_exponent hxy (by omega)
  exact ⟨hvbig,hclose,a,b,x,y,ha,hab,hb,hx,hxy,hy,eu,ev,
    must_cross ha hab hx hxy hb (by omega) (by omega)⟩

theorem main : H1 → H2 → OMA.R_oeis_a076980_R2.H4 := by
  intro hprime hsep p q hp hq _ clearGap v hv e
  rintro ⟨u,hu,hpu,huq⟩
  obtain ⟨hbig,_,a,b,x,y,ha,hab,hb,hx,hxy,hy,eu,ev,hcross⟩ :=
    obstruction hp hq clearGap hu hv hpu huq e
  have hdist : 4*u + (x*y)^2 ≤ 4*v := by
    rcases hcross with ⟨hax,hyb⟩ | ⟨hxa,hby⟩
    · rw [eu, ev]
      exact (crossed_separation hsep ha hax hxy hyb hy).1 (by omega)
    · rw [eu, ev]
      exact (crossed_separation hsep hx hxa hab hby hb).2 (by omega)
  have he : x^y+y^x-1 = q := by omega
  have h := hprime x y hx hxy (by omega)
  dsimp only at h
  rw [he] at h
  obtain ⟨r,hr,hrq,hsmall⟩ := h hq
  exact clearGap r (by omega) hrq hr

end OMA.R_oeis_a076980_R2_H4_R1
