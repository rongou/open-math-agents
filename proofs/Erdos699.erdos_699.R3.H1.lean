import OMAReductions.R_Erdos699_erdos_699_R3

/-!
# Proof of `Erdos699.erdos_699.R3.H1`: Erdős Problem 699 in the range `3 * i < j ≤ 4 * i`

We prove that for all `n i j : ℕ` with `1 ≤ i`, `3 * i < j`, `j ≤ 4 * i`, and `j ≤ n / 2`,
there exists a prime `p ≥ i` dividing `Nat.gcd (n.choose i) (n.choose j)`.

Outline:
1. One Chebyshev bootstrap round on divisors of `60060 = 2^2 * 3 * 5 * 7 * 11 * 13`, starting
   from `E699N3.LB_L1` and `E699N3.UB_U1`, gives `0.960234 N - 736 √N ≤ ψ(N) ≤ 1.03761 N + 1501 √N`.
2. A 233-prime Lucas-certified chain up to `2^40` plus those Chebyshev bounds gives a prime
   in `(N, 13 N / 12]` for all `N ≥ 50000`, closing `i ≥ 12000` and `n ≤ 13 i` via `E699B3.window`.
3. For `i ≥ 12000` and `n > 13 i`, the midpoint inequality plus `E699N3.log_primorial_le` and
   `E699B3.prime_bound27'` yields a contradiction (`log (32 / 9) > 1.2685 > 1.105552`).
4. For `1 ≤ i < 12000`, a Pocklington-certified sparse prime chain up to `3579703` together with
   a kernel-checked witness table for `i ≤ 36` (`n ≤ 1625`) closes all remaining cases.
-/

namespace E699H1
open Real Finset ArithmeticFunction

/- ## 1. Self-contained Chebyshev weight bootstrap engine -/

private noncomputable def T4 (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)
private noncomputable def S4 (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n
private noncomputable def g4 (y : ℝ) : ℝ := y * Real.log y - y

private theorem psi_eq_S4 (N : ℕ) : Chebyshev.psi (N : ℝ) = S4 N := by
  simp [Chebyshev.psi, S4]

private theorem T4_eq (N : ℕ) : T4 N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T4]
  | succ N ih =>
    have h1 : T4 (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T4 N := by
      simp only [T4, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← E699N3.divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

private theorem T4_div (N d : ℕ) (_hd : 0 < d) :
    T4 (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T4_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    rw [← hc, Nat.div_eq_of_lt (hn' hn.1)]
    simp

private theorem S4_sub (a b : ℕ) (hab : a ≤ b) : S4 b - S4 a = ∑ n ∈ Ioc a b, Λ n := by
  unfold S4
  have h := Finset.sum_Ioc_consecutive (f := fun n => Λ n) (Nat.zero_le a) hab
  linarith

private theorem g4_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g4 a + Real.log a * (b - a) ≤ g4 b := by
  unfold g4
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

private theorem g4_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g4 y := by
  have := g4_tangent (a := 1) one_pos hy
  simp [g4] at this ⊢; linarith

private theorem T4_zero : T4 0 = 0 := by simp [T4]

private theorem T4_ge (M : ℕ) : g4 M ≤ T4 M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g4, T4]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g4 T4; linarith

private theorem T4_le (M : ℕ) (hM : 1 ≤ M) : T4 M ≤ g4 M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g4 T4
  push_cast at h ⊢
  linarith

private theorem T4_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g4 ((N : ℝ) / d) - Real.log N ≤ T4 (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g4_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T4_ge (N / d)
  linarith

private theorem T4_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T4 (N / d) ≤ g4 ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T4_zero]
    have := g4_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g4_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := E699N3.log_nat_mono (Nat.div_le_self N d)
    have h1 := T4_le (N / d) hpos
    nlinarith

private abbrev Weights4 := List (ℕ × ℤ)
private abbrev Runs4 := List (ℕ × ℕ × ℕ)

private def fW4 : Weights4 → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW4 W k

private noncomputable def CW4 : Weights4 → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T4 (N / p.1) + CW4 W N

private def hR4 : Runs4 → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR4 R k

private noncomputable def SR4 : Runs4 → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S4 (N / r.1) - S4 (N / r.2.1)) + SR4 R N

private noncomputable def gW4 : Weights4 → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g4 (N / p.1) + gW4 W N

private noncomputable def meanW4 : Weights4 → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW4 W

private noncomputable def KW4 : Weights4 → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW4 W

private noncomputable def absW4 : Weights4 → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW4 W

private theorem CW4_eq (W : Weights4) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW4 W N = ∑ n ∈ Ioc 0 N, Λ n * (fW4 W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW4, fW4]
  | cons p W ih =>
    rw [CW4, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T4_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW4, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

private theorem run_sum4 (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S4 (N / α) - S4 (N / β) := by
  rw [S4_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hn0, _⟩, hα, hβ⟩
    refine ⟨?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
  · rintro ⟨hβ, hα⟩
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hβ
    have hnN : n ≤ N := le_trans hα (Nat.div_le_self N α)
    refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hn0).mpr (by have := (Nat.le_div_iff_mul_le (by omega)).mp hα; linarith)
    · exact (Nat.div_lt_iff_lt_mul hn0).mpr (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hβ; linarith)

private theorem SR4_eq (R : Runs4) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    SR4 R N = ∑ n ∈ Ioc 0 N, Λ n * (hR4 R (N / n) : ℝ) := by
  induction R with
  | nil => simp [SR4, hR4]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR4, ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)), ← run_sum4 r.1 r.2.1 N hr.1 hr.2,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR4, Int.cast_add]
    split_ifs
    · simp; ring
    · simp

private theorem lower_struct4 (W : Weights4) (R : Runs4) (Q : ℕ)
    (hW : ∀ p ∈ W, 0 < p.1) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1)
    (hpt : ∀ k, 1 ≤ k → fW4 W k + hR4 R k ≤ Q) (N : ℕ) :
    CW4 W N + SR4 R N ≤ (Q : ℝ) * S4 N := by
  rw [CW4_eq W hW N, SR4_eq R hR1 N, S4, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have hk : 1 ≤ N / n := Nat.div_pos hn.2 hn.1
  have hle : (fW4 W (N / n) : ℝ) + (hR4 R (N / n) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hpt (N / n) hk
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private theorem upper_struct4 (W : Weights4) (R : Runs4)
    (hW : ∀ p ∈ W, 0 < p.1) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1)
    (hpt : ∀ k, 1 ≤ k → hR4 R k ≤ fW4 W k) (N : ℕ) :
    SR4 R N ≤ CW4 W N := by
  rw [CW4_eq W hW N, SR4_eq R hR1 N]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have hk : 1 ≤ N / n := Nat.div_pos hn.2 hn.1
  have hle : (hR4 R (N / n) : ℝ) ≤ (fW4 W (N / n) : ℝ) := by exact_mod_cast hpt (N / n) hk
  exact mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg

private theorem fW4_add (W : Weights4) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW4 W (k + P) = fW4 W k + fW4 W P := by
  induction W with
  | nil => simp [fW4]
  | cons p W ih =>
    have hd := hP p (by simp)
    have ih' := ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
    simp only [fW4, Nat.add_div_of_dvd_left hd, Nat.cast_add]
    linarith

private theorem fW4_periodic (W : Weights4) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW4 W P = 0) (k : ℕ) :
    fW4 W k = fW4 W (k % P) := by
  have hmul : ∀ m : ℕ, fW4 W (k % P + m * P) = fW4 W (k % P) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, fW4_add W P hP, h0, add_zero, ih]
  have := hmul (k / P)
  rwa [Nat.mul_comm, Nat.mod_add_div] at this

private theorem hR4_eq_zero (R : Runs4) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR4 R k = 0 := by
  induction R with
  | nil => simp [hR4]
  | cons r R ih =>
    have hr := hB r (by simp)
    simp only [hR4, ih (fun q hq => hB q (List.mem_cons_of_mem _ hq)), add_zero, ite_eq_right_iff]
    intro h; omega

private theorem lower_pt4 (W : Weights4) (R : Runs4) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW4 W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B)
    (hsm : ∀ k < B, 1 ≤ k → fW4 W k + hR4 R k ≤ Q) (hper : ∀ k < P, fW4 W k ≤ Q) :
    ∀ k, 1 ≤ k → fW4 W k + hR4 R k ≤ Q := by
  intro k hk
  by_cases hlt : k < B
  · exact hsm k hlt hk
  · rw [hR4_eq_zero R B hB k (by omega), add_zero, fW4_periodic W P hP h0 k]
    exact hper (k % P) (Nat.mod_lt k hP0)

private theorem upper_pt4 (W : Weights4) (R : Runs4) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW4 W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B)
    (hsm : ∀ k < B, 1 ≤ k → hR4 R k ≤ fW4 W k) (hper : ∀ k < P, 0 ≤ fW4 W k) :
    ∀ k, 1 ≤ k → hR4 R k ≤ fW4 W k := by
  intro k hk
  by_cases hlt : k < B
  · exact hsm k hlt hk
  · rw [hR4_eq_zero R B hB k (by omega), fW4_periodic W P hP h0 k]
    exact hper (k % P) (Nat.mod_lt k hP0)

private theorem gW4_eq (W : Weights4) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW4 W N = N * (Real.log N - 1) * meanW4 W + N * KW4 W := by
  induction W with
  | nil => simp [gW4, meanW4, KW4]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW4, meanW4, KW4]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g4, Real.log_div hN.ne' hd.ne']
    field_simp; ring

private theorem CW4_ge (W : Weights4) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW4 W N - absW4 W * (Real.log N + 1) ≤ CW4 W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW4, absW4, CW4]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW4, absW4, CW4]
    have h1 := T4_div_ge N p.1 hN (hW p (by simp))
    have h2 := T4_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]; nlinarith
    · rw [abs_of_neg hc]; nlinarith

private theorem CW4_le (W : Weights4) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW4 W N ≤ gW4 W N + absW4 W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW4, absW4, CW4]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW4, absW4, CW4]
    have h1 := T4_div_ge N p.1 hN (hW p (by simp))
    have h2 := T4_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]; nlinarith
    · rw [abs_of_neg hc]; nlinarith

private theorem meanW4_mul (W : Weights4) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW4 W = fW4 W P := by
  induction W with
  | nil => simp [meanW4, fW4]
  | cons p W ih =>
    simp only [meanW4, fW4, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

private theorem CW4_bounds (W : Weights4) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW4 W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW4 W * N - absW4 W * (Real.log N + 1) ≤ CW4 W N ∧
    CW4 W N ≤ KW4 W * N + absW4 W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW4 W = 0 := by
    have h1 := meanW4_mul W P hP hW0
    rw [h0, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hP0.ne')
  have hg := gW4_eq W hW0 (N : ℝ) (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW4_ge W hW N hN
  have b := CW4_le W hW N hN
  constructor <;> nlinarith

private def LB4 (L e : ℝ) : Prop := ∀ N : ℕ, L * N - e * Real.sqrt N ≤ S4 N
private def UB4 (U e : ℝ) : Prop := ∀ N : ℕ, S4 N ≤ U * N + e * Real.sqrt N

private def rt4 (a : ℕ) : ℕ := Nat.sqrt (a * 1000000)
private noncomputable def rr4 (a : ℕ) : ℝ := 1000 / (rt4 a : ℝ)

private theorem rt4_pos (a : ℕ) (ha : 1 ≤ a) : 0 < rt4 a := by
  unfold rt4; exact Nat.sqrt_pos.2 (by omega)

private theorem rr4_nonneg (a : ℕ) : 0 ≤ rr4 a := by unfold rr4; positivity

private theorem sqrt_div_le4 (N a : ℕ) (ha : 1 ≤ a) :
    Real.sqrt ((N / a : ℕ) : ℝ) ≤ rr4 a * Real.sqrt N := by
  apply E699N3.sqrt_le_mul _ _ _ (rr4_nonneg a)
  have h1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := E699N3.floor_le N a
  have hrt : rt4 a * rt4 a ≤ a * 1000000 := Nat.sqrt_le (a * 1000000)
  have hrt0 : (0 : ℝ) < rt4 a := by exact_mod_cast rt4_pos a ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hrtR : (rt4 a : ℝ) * rt4 a ≤ a * 1000000 := by exact_mod_cast hrt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) / a ≤ rr4 a ^ 2 * N := by
    unfold rr4
    rw [div_le_iff₀ ha0]
    rw [show ((1000 : ℝ) / (rt4 a : ℝ)) ^ 2 * N * a = (1000000 * a) * N / ((rt4 a) * (rt4 a)) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private noncomputable def gainR4 (L U : ℝ) : Runs4 → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L / r.1 - U / r.2.1) + gainR4 L U R

private noncomputable def errR4 (L eL eU : ℝ) : Runs4 → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L + eL * rr4 r.1 + eU * rr4 r.2.1) + errR4 L eL eU R

private theorem SR4_ge (R : Runs4) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) {L U eL eU : ℝ}
    (hL0 : 0 ≤ L) (hU0 : 0 ≤ U) (heL : 0 ≤ eL) (heU : 0 ≤ eU)
    (hLB : LB4 L eL) (hUB : UB4 U eU) (N : ℕ) (hN : 1 ≤ N) :
    gainR4 L U R * N - errR4 L eL eU R * Real.sqrt N ≤ SR4 R N := by
  induction R with
  | nil => simp [gainR4, errR4, SR4]
  | cons r R ih =>
    have ih' := ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq))
    have hr := hR1 r (by simp)
    simp only [gainR4, errR4, SR4]
    have ha := hLB (N / r.1)
    have hb := hUB (N / r.2.1)
    have g1 := E699N3.cast_div_gt N r.1
    have f2 := E699N3.floor_le N r.2.1
    have q1 := sqrt_div_le4 N r.1 hr.1
    have q2 := sqrt_div_le4 N r.2.1 (le_trans hr.1 hr.2)
    have hs1 := E699N3.one_le_sqrt_nat N hN
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    have hw : (0 : ℝ) ≤ r.2.2 := Nat.cast_nonneg _
    have e1 : L * ((N : ℝ) / r.1) - L ≤ L * ((N / r.1 : ℕ) : ℝ) := by nlinarith
    have e2 : U * ((N / r.2.1 : ℕ) : ℝ) ≤ U * ((N : ℝ) / r.2.1) := mul_le_mul_of_nonneg_left f2 hU0
    have e3 : eL * Real.sqrt ((N / r.1 : ℕ) : ℝ) ≤ eL * (rr4 r.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q1 heL
    have e4 : eU * Real.sqrt ((N / r.2.1 : ℕ) : ℝ) ≤ eU * (rr4 r.2.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q2 heU
    have e5 : L ≤ L * Real.sqrt N := by nlinarith
    have key : (L / r.1 - U / r.2.1) * N - (L + eL * rr4 r.1 + eU * rr4 r.2.1) * Real.sqrt N ≤
        S4 (N / r.1) - S4 (N / r.2.1) := by
      have : L / r.1 * N = L * ((N : ℝ) / r.1) := by ring
      have : U / r.2.1 * N = U * ((N : ℝ) / r.2.1) := by ring
      nlinarith
    have := mul_le_mul_of_nonneg_left key hw
    nlinarith

private theorem absW4_nonneg (W : Weights4) : 0 ≤ absW4 W := by
  induction W with
  | nil => simp [absW4]
  | cons p W ih => simp only [absW4]; positivity

private theorem lower_round4 (W : Weights4) (R : Runs4) (Q P : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW4 W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW4 W k + hR4 R k ≤ Q)
    {K A G E L1 e1 : ℝ} (hK : K ≤ KW4 W) (hA : absW4 W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR4 R N)
    (hL1 : Q * L1 ≤ K + G) (he1 : A * (7359 / 10000 + 1) + E ≤ Q * e1) :
    LB4 L1 e1 := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S4]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hs := lower_struct4 W R Q hW0 hR1 hpt N
  have hc := (CW4_bounds W P hP0 hP hW h0 N hN).1
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := E699N3.log_le_sqrt' N hN
  have hs1 := E699N3.one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW4_nonneg W
  have hA' : absW4 W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW4 W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) := mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL1N := mul_le_mul_of_nonneg_right hL1 hN0
  have he1N := mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg (N : ℝ))
  have hmain : (Q : ℝ) * (L1 * N - e1 * Real.sqrt N) ≤ (Q : ℝ) * S4 N := by nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

private theorem upper_round4 (W : Weights4) (R : Runs4) (Q P b0 : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hb0 : 2 ≤ b0)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW4 W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR4 ((1, b0, Q) :: R) k ≤ fW4 W k)
    {K A G E U1 e1 : ℝ} (hK : KW4 W ≤ K) (hA : absW4 W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR4 R N)
    (hU1 : K - G + Q * U1 / b0 ≤ Q * U1) (he1 : A * (7359 / 10000 + 1) + E + Q * e1 * rr4 b0 ≤ Q * e1)
    (he0 : 0 ≤ e1) (hU0 : 0 ≤ U1) :
    UB4 U1 e1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S4]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hR1' : ∀ r ∈ ((1, b0, Q) :: R : Runs4), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_rfl, by simp; omega⟩
    · exact hR1 r hr
  have hs := upper_struct4 W ((1, b0, Q) :: R) hW0 hR1' hpt N
  simp only [SR4, Nat.div_one] at hs
  have hc := (CW4_bounds W P hP0 hP hW h0 N hN).2
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := E699N3.log_le_sqrt' N hN
  have hs1 := E699N3.one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW4_nonneg W
  have hA' : absW4 W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW4 W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) := mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hih := ih (N / b0) (Nat.div_lt_self hN (by omega))
  have f0 := E699N3.floor_le N b0
  have q0 := sqrt_div_le4 N b0 (by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have t1 : U1 * ((N / b0 : ℕ) : ℝ) ≤ U1 * ((N : ℝ) / b0) := mul_le_mul_of_nonneg_left f0 hU0
  have t2 : e1 * Real.sqrt ((N / b0 : ℕ) : ℝ) ≤ e1 * (rr4 b0 * Real.sqrt N) :=
    mul_le_mul_of_nonneg_left q0 he0
  have hU1N : (K - G + Q * U1 / b0) * N ≤ Q * U1 * N := mul_le_mul_of_nonneg_right hU1 hN0
  have he1N : (A * (7359 / 10000 + 1) + E + Q * e1 * rr4 b0) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
    mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
  have hdiv : (Q : ℝ) * U1 / b0 * N = Q * (U1 * ((N : ℝ) / b0)) := by ring
  have hmain : (Q : ℝ) * S4 N ≤ (Q : ℝ) * (U1 * N + e1 * Real.sqrt N) := by nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

private def evN4 : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: L, k => p.2 * (k / p.1) + evN4 L k

private def posW4 (L : List (ℕ × ℕ)) : Weights4 := L.map (fun p => (p.1, (p.2 : ℤ)))
private def negW4 (L : List (ℕ × ℕ)) : Weights4 := L.map (fun p => (p.1, -(p.2 : ℤ)))
private def mkW4 (A B : List (ℕ × ℕ)) : Weights4 := posW4 A ++ negW4 B

private def sumN4 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: L => p.2 + sumN4 L

private theorem fW4_append (A B : Weights4) (k : ℕ) : fW4 (A ++ B) k = fW4 A k + fW4 B k := by
  induction A with
  | nil => simp [fW4]
  | cons p A ih => simp only [List.cons_append, fW4, ih]; ring

private theorem fW4_posW4 (L : List (ℕ × ℕ)) (k : ℕ) : fW4 (posW4 L) k = (evN4 L k : ℤ) := by
  induction L with
  | nil => simp [posW4, fW4, evN4]
  | cons p L ih =>
    rw [posW4, List.map_cons, fW4, evN4, ← posW4, ih]
    push_cast; ring

private theorem fW4_negW4 (L : List (ℕ × ℕ)) (k : ℕ) : fW4 (negW4 L) k = -(evN4 L k : ℤ) := by
  induction L with
  | nil => simp [negW4, fW4, evN4]
  | cons p L ih =>
    rw [negW4, List.map_cons, fW4, evN4, ← negW4, ih]
    push_cast; ring

private theorem fW4_mkW4 (A B : List (ℕ × ℕ)) (k : ℕ) : fW4 (mkW4 A B) k = (evN4 A k : ℤ) - evN4 B k := by
  rw [mkW4, fW4_append, fW4_posW4, fW4_negW4]; ring

private theorem absW4_append (A B : Weights4) : absW4 (A ++ B) = absW4 A + absW4 B := by
  induction A with
  | nil => simp [absW4]
  | cons p A ih => simp only [List.cons_append, absW4, ih]; ring

private theorem absW4_posW4 (L : List (ℕ × ℕ)) : absW4 (posW4 L) = (sumN4 L : ℝ) := by
  induction L with
  | nil => simp [posW4, absW4, sumN4]
  | cons p L ih =>
    rw [posW4, List.map_cons, absW4, sumN4, ← posW4, ih]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg p.2)]
    push_cast; rfl

private theorem absW4_negW4 (L : List (ℕ × ℕ)) : absW4 (negW4 L) = (sumN4 L : ℝ) := by
  induction L with
  | nil => simp [negW4, absW4, sumN4]
  | cons p L ih =>
    rw [negW4, List.map_cons, absW4, sumN4, ← negW4, ih]
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg p.2)]
    push_cast; rfl

private theorem absW4_mkW4 (A B : List (ℕ × ℕ)) : absW4 (mkW4 A B) = (sumN4 A + sumN4 B : ℕ) := by
  rw [mkW4, absW4_append, absW4_posW4, absW4_negW4]; push_cast; rfl

private theorem evN4_append (A B : List (ℕ × ℕ)) (k : ℕ) : evN4 (A ++ B) k = evN4 A k + evN4 B k := by
  induction A with
  | nil => simp [evN4]
  | cons p A ih => simp only [List.cons_append, evN4, ih]; omega

private theorem evN4_map_two_even (L : List (ℕ × ℕ)) (t : ℕ) :
    evN4 (L.map (fun p => (2 * p.1, p.2))) (2 * t) = evN4 L t := by
  induction L with
  | nil => simp [evN4]
  | cons p L ih =>
    simp only [List.map_cons, evN4, ih]
    rw [Nat.mul_div_mul_left t p.1 (by decide : 0 < 2)]

private theorem evN4_map_two_odd (L : List (ℕ × ℕ)) (t : ℕ) :
    evN4 (L.map (fun p => (2 * p.1, p.2))) (2 * t + 1) = evN4 L t := by
  induction L with
  | nil => simp [evN4]
  | cons p L ih =>
    simp only [List.map_cons, evN4, ih]
    rw [← Nat.div_div_eq_div_mul, show (2 * t + 1) / 2 = t by omega]

private theorem div_reflect_dvd {P d k : ℕ} (hd0 : 0 < d) (hd : d ∣ P) (hk : k < P) :
    (P - 1 - k) / d + k / d = (P - 1) / d := by
  obtain ⟨m, rfl⟩ := hd
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hk
    · exact hm
  have h1 : (d * m - 1) / d = m - 1 := by
    have : d * m - 1 = d * (m - 1) + (d - 1) := by
      have hdm : d ≤ d * m := Nat.le_mul_of_pos_right d hm
      have h1dm : 1 ≤ d * m := le_trans hd0 hdm
      zify [h1dm, hm, hd0]; ring
    rw [this, Nat.mul_add_div hd0, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
  have hq : k / d < m := (Nat.div_lt_iff_lt_mul hd0).mpr (by rw [mul_comm]; exact hk)
  have hr : k % d < d := Nat.mod_lt k hd0
  have h2 : d * m - 1 - k = d * (m - 1 - k / d) + (d - 1 - k % d) := by
    have hdiv := Nat.div_add_mod k d
    have hdm : k < d * m := hk
    zify [hdm.le, hm, hq, hr, hd0]
    have hdivZ : (d : ℤ) * (k / d : ℕ) + (k % d : ℕ) = (k : ℤ) := by exact_mod_cast hdiv
    have hm1 : ((m - 1 - k / d : ℕ) : ℤ) = (m : ℤ) - 1 - (k / d : ℕ) := by omega
    have hd1 : ((d - 1 - k % d : ℕ) : ℤ) = (d : ℤ) - 1 - (k % d : ℕ) := by omega
    have hsub1 : ((d * m - 1 - k : ℕ) : ℤ) = (d : ℤ) * (m : ℤ) - 1 - (k : ℤ) := by omega
    rw [hm1, hd1, hsub1]; linarith
  rw [h1, h2, Nat.mul_add_div hd0, Nat.div_eq_of_lt (by omega : d - 1 - k % d < d), add_zero]
  omega

private theorem evN4_reflect (L : List (ℕ × ℕ)) (P : ℕ) (hL : ∀ p ∈ L, 0 < p.1 ∧ p.1 ∣ P)
    (k : ℕ) (hk : k < P) : evN4 L (P - 1 - k) + evN4 L k = evN4 L (P - 1) := by
  induction L with
  | nil => simp [evN4]
  | cons p L ih =>
    have hp := hL p (by simp)
    have ih' := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have hd := div_reflect_dvd hp.1 hp.2 hk
    simp only [evN4]
    calc p.2 * ((P - 1 - k) / p.1) + evN4 L (P - 1 - k) + (p.2 * (k / p.1) + evN4 L k)
        = p.2 * ((P - 1 - k) / p.1 + k / p.1) + (evN4 L (P - 1 - k) + evN4 L k) := by ring
      _ = p.2 * ((P - 1) / p.1) + evN4 L (P - 1) := by rw [hd, ih']

private def loopAll4 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, a => f a && loopAll4 f n (a + 1)

private theorem loopAll4_sound (f : ℕ → Bool) : ∀ (n a : ℕ), loopAll4 f n a = true → ∀ k, a ≤ k → k < a + n → f k = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, a, h, k, h1, h2 => by
    simp only [loopAll4, Bool.and_eq_true] at h
    by_cases hk : k = a
    · subst hk; exact h.1
    · exact loopAll4_sound f n (a + 1) h.2 k (by omega) (by omega)

/- ## 2. Import `LB_L1`, `UB_U1` from `E699N3` and prove `log 13` bounds -/

private theorem LB_L1' : LB4 ((950833 : ℝ) / 1000000) 339 := by
  intro N; rw [← psi_eq_S4, E699N3.psi_nat]; simpa only [div_one] using E699N3.LB_L1 N

private theorem UB_U1' : UB4 ((65269 : ℝ) / 62500) 539 := by
  intro N; rw [← psi_eq_S4, E699N3.psi_nat]; simpa only [div_one] using E699N3.UB_U1 N

private theorem log13_eq : 2 * Real.log 13 = 7 * Real.log 2 + Real.log 3 + Real.log 11 - 2 * Real.log 5 + Real.log (4225 / 4224) := by
  have h1 : Real.log ((13 : ℝ) ^ 2 * 5 ^ 2) = 2 * Real.log 13 + 2 * Real.log 5 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  have h2 : Real.log ((2 : ℝ) ^ 7 * 3 * 11) = 7 * Real.log 2 + Real.log 3 + Real.log 11 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have h3 : Real.log (4225 / 4224 : ℝ) = Real.log ((13 : ℝ) ^ 2 * 5 ^ 2) - Real.log ((2 : ℝ) ^ 7 * 3 * 11) := by
    rw [show (4225 : ℝ) = (13 : ℝ) ^ 2 * 5 ^ 2 by norm_num, show (4224 : ℝ) = (2 : ℝ) ^ 7 * 3 * 11 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  rw [h1, h2] at h3
  linarith

private theorem log13_lo : (2564948959 : ℝ) / 1000000000 ≤ Real.log 13 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4225 / 4224 by norm_num)
  norm_num at h
  linarith [log13_eq, E699N3.log2_lo', E699N3.log3_lo, E699N3.log5_hi, E699N3.log11_lo]

private theorem log13_hi : Real.log 13 ≤ (2564949756 : ℝ) / 1000000000 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4225 / 4224 by norm_num)
  norm_num at h
  linarith [log13_eq, E699N3.log2_hi', E699N3.log3_hi, E699N3.log5_lo, E699N3.log11_hi]

private theorem log_smooth6 (a b c d e f : ℕ) :
    Real.log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f) =
    a * Real.log 2 + b * Real.log 3 + c * Real.log 5 + d * Real.log 7 + e * Real.log 11 + f * Real.log 13 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow]

private theorem lg6_4 : Real.log (4 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 0 0 0 0 0]
  push_cast; ring
private theorem lg6_6 : Real.log (6 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (6 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 1 1 0 0 0 0]
  push_cast; ring
private theorem lg6_10 : Real.log (10 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (10 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 1 0 1 0 0 0]
  push_cast; ring
private theorem lg6_12 : Real.log (12 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 1 0 0 0 0]
  push_cast; ring
private theorem lg6_14 : Real.log (14 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (14 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 1 0 0 1 0 0]
  push_cast; ring
private theorem lg6_15 : Real.log (15 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (15 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 0 1 1 0 0 0]
  push_cast; ring
private theorem lg6_20 : Real.log (20 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 0 1 0 0 0]
  push_cast; ring
private theorem lg6_21 : Real.log (21 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (21 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 0 1 0 1 0 0]
  push_cast; ring
private theorem lg6_22 : Real.log (22 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (22 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 0 0 0 1 0]
  push_cast; ring
private theorem lg6_26 : Real.log (26 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (26 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 0 0 0 0 1]
  push_cast; ring
private theorem lg6_28 : Real.log (28 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 0 0 1 0 0]
  push_cast; ring
private theorem lg6_30 : Real.log (30 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (30 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 1 1 1 0 0 0]
  push_cast; ring
private theorem lg6_33 : Real.log (33 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (33 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 0 1 0 0 1 0]
  push_cast; ring
private theorem lg6_35 : Real.log (35 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (35 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 0 0 1 1 0 0]
  push_cast; ring
private theorem lg6_39 : Real.log (39 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (39 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 0 1 0 0 0 1]
  push_cast; ring
private theorem lg6_42 : Real.log (42 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (42 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 1 1 0 1 0 0]
  push_cast; ring
private theorem lg6_44 : Real.log (44 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (44 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 0 0 0 1 0]
  push_cast; ring
private theorem lg6_52 : Real.log (52 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (52 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 0 0 0 0 1]
  push_cast; ring
private theorem lg6_55 : Real.log (55 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (55 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 0 0 1 0 1 0]
  push_cast; ring
private theorem lg6_60 : Real.log (60 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 1 1 0 0 0]
  push_cast; ring
private theorem lg6_65 : Real.log (65 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (65 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 0 0 1 0 0 1]
  push_cast; ring
private theorem lg6_66 : Real.log (66 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (66 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 1 0 0 1 0]
  push_cast; ring
private theorem lg6_70 : Real.log (70 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (70 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 1 0 1 1 0 0]
  push_cast; ring
private theorem lg6_77 : Real.log (77 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (77 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 0 0 0 1 1 0]
  push_cast; ring
private theorem lg6_78 : Real.log (78 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (78 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 1 0 0 0 1]
  push_cast; ring
private theorem lg6_84 : Real.log (84 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (84 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 1 0 1 0 0]
  push_cast; ring
private theorem lg6_91 : Real.log (91 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (91 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 0 0 0 1 0 1]
  push_cast; ring
private theorem lg6_105 : Real.log (105 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (105 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 0 1 1 1 0 0]
  push_cast; ring
private theorem lg6_110 : Real.log (110 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (110 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 0 1 0 1 0]
  push_cast; ring
private theorem lg6_130 : Real.log (130 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (130 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 0 1 0 0 1]
  push_cast; ring
private theorem lg6_132 : Real.log (132 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (132 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 1 0 0 1 0]
  push_cast; ring
private theorem lg6_140 : Real.log (140 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (140 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 0 1 1 0 0]
  push_cast; ring
private theorem lg6_143 : Real.log (143 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (143 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 0 0 0 1 1]
  push_cast; ring
private theorem lg6_154 : Real.log (154 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (154 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 0 0 1 1 0]
  push_cast; ring
private theorem lg6_156 : Real.log (156 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (156 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 1 0 0 0 1]
  push_cast; ring
private theorem lg6_165 : Real.log (165 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (165 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 0 1 1 0 1 0]
  push_cast; ring
private theorem lg6_182 : Real.log (182 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (182 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 0 0 1 0 1]
  push_cast; ring
private theorem lg6_195 : Real.log (195 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (195 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 0 1 1 0 0 1]
  push_cast; ring
private theorem lg6_210 : Real.log (210 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (210 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 1 1 1 1 0 0]
  push_cast; ring
private theorem lg6_220 : Real.log (220 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (220 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 0 1 0 1 0]
  push_cast; ring
private theorem lg6_231 : Real.log (231 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (231 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 0 1 0 1 1 0]
  push_cast; ring
private theorem lg6_260 : Real.log (260 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (260 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 0 1 0 0 1]
  push_cast; ring
private theorem lg6_273 : Real.log (273 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (273 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 0 1 0 1 0 1]
  push_cast; ring
private theorem lg6_286 : Real.log (286 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (286 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 0 0 0 1 1]
  push_cast; ring
private theorem lg6_308 : Real.log (308 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (308 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 0 0 1 1 0]
  push_cast; ring
private theorem lg6_330 : Real.log (330 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (330 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 1 1 0 1 0]
  push_cast; ring
private theorem lg6_364 : Real.log (364 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (364 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 0 0 1 0 1]
  push_cast; ring
private theorem lg6_385 : Real.log (385 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (385 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 0 0 1 1 1 0]
  push_cast; ring
private theorem lg6_390 : Real.log (390 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (390 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 1 1 0 0 1]
  push_cast; ring
private theorem lg6_420 : Real.log (420 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (420 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 0 by norm_num, log_smooth6 2 1 1 1 0 0]
  push_cast; ring
private theorem lg6_429 : Real.log (429 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (429 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 1 0 0 1 1]
  push_cast; ring
private theorem lg6_455 : Real.log (455 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (455 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 0 0 1 1 0 1]
  push_cast; ring
private theorem lg6_462 : Real.log (462 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (462 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 1 0 1 1 0]
  push_cast; ring
private theorem lg6_546 : Real.log (546 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (546 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 1 0 1 0 1]
  push_cast; ring
private theorem lg6_572 : Real.log (572 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (572 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 0 0 0 1 1]
  push_cast; ring
private theorem lg6_660 : Real.log (660 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (660 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 1 1 0 1 0]
  push_cast; ring
private theorem lg6_715 : Real.log (715 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (715 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 0 1 0 1 1]
  push_cast; ring
private theorem lg6_770 : Real.log (770 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (770 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 0 1 1 1 0]
  push_cast; ring
private theorem lg6_780 : Real.log (780 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (780 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 1 1 0 0 1]
  push_cast; ring
private theorem lg6_858 : Real.log (858 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (858 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 1 0 0 1 1]
  push_cast; ring
private theorem lg6_910 : Real.log (910 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (910 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 0 1 1 0 1]
  push_cast; ring
private theorem lg6_924 : Real.log (924 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (924 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 1 0 1 1 0]
  push_cast; ring
private theorem lg6_1001 : Real.log (1001 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (1001 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 0 0 1 1 1]
  push_cast; ring
private theorem lg6_1092 : Real.log (1092 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (1092 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 1 0 1 0 1]
  push_cast; ring
private theorem lg6_1155 : Real.log (1155 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (1155 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 0 1 1 1 1 0]
  push_cast; ring
private theorem lg6_1365 : Real.log (1365 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (1365 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 0 1 1 1 0 1]
  push_cast; ring
private theorem lg6_1430 : Real.log (1430 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (1430 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 0 1 0 1 1]
  push_cast; ring
private theorem lg6_1540 : Real.log (1540 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (1540 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 0 1 1 1 0]
  push_cast; ring
private theorem lg6_1716 : Real.log (1716 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (1716 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 1 0 0 1 1]
  push_cast; ring
private theorem lg6_1820 : Real.log (1820 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (1820 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 0 1 1 0 1]
  push_cast; ring
private theorem lg6_2002 : Real.log (2002 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (2002 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 0 0 1 1 1]
  push_cast; ring
private theorem lg6_2145 : Real.log (2145 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (2145 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 1 1 0 1 1]
  push_cast; ring
private theorem lg6_2310 : Real.log (2310 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (2310 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 1 1 1 1 1 0]
  push_cast; ring
private theorem lg6_2730 : Real.log (2730 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (2730 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 1 1 1 1 0 1]
  push_cast; ring
private theorem lg6_2860 : Real.log (2860 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (2860 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 0 1 0 1 1]
  push_cast; ring
private theorem lg6_3003 : Real.log (3003 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (3003 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 1 0 1 1 1]
  push_cast; ring
private theorem lg6_4004 : Real.log (4004 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (4004 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 0 0 1 1 1]
  push_cast; ring
private theorem lg6_4290 : Real.log (4290 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (4290 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 1 1 0 1 1]
  push_cast; ring
private theorem lg6_4620 : Real.log (4620 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 0 * Real.log 13 := by
  rw [show (4620 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 0 by norm_num, log_smooth6 2 1 1 1 1 0]
  push_cast; ring
private theorem lg6_5005 : Real.log (5005 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (5005 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 0 1 1 1 1]
  push_cast; ring
private theorem lg6_5460 : Real.log (5460 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (5460 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 * 13 ^ 1 by norm_num, log_smooth6 2 1 1 1 0 1]
  push_cast; ring
private theorem lg6_6006 : Real.log (6006 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (6006 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 1 0 1 1 1]
  push_cast; ring
private theorem lg6_8580 : Real.log (8580 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (8580 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 1 1 0 1 1]
  push_cast; ring
private theorem lg6_10010 : Real.log (10010 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (10010 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 0 1 1 1 1]
  push_cast; ring
private theorem lg6_12012 : Real.log (12012 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (12012 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 1 0 1 1 1]
  push_cast; ring
private theorem lg6_15015 : Real.log (15015 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (15015 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 0 1 1 1 1 1]
  push_cast; ring
private theorem lg6_20020 : Real.log (20020 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (20020 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 0 1 1 1 1]
  push_cast; ring
private theorem lg6_30030 : Real.log (30030 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (30030 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 1 1 1 1 1 1]
  push_cast; ring
private theorem lg6_60060 : Real.log (60060 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 + 1 * Real.log 13 := by
  rw [show (60060 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 * 13 ^ 1 by norm_num, log_smooth6 2 1 1 1 1 1]
  push_cast; ring

private theorem rt4_1 : rt4 1 = 1000 := by decide +kernel
private theorem rt4_14 : rt4 14 = 3741 := by decide +kernel
private theorem rt4_15 : rt4 15 = 3872 := by decide +kernel
private theorem rt4_17 : rt4 17 = 4123 := by decide +kernel
private theorem rt4_19 : rt4 19 = 4358 := by decide +kernel
private theorem rt4_20 : rt4 20 = 4472 := by decide +kernel
private theorem rt4_23 : rt4 23 = 4795 := by decide +kernel
private theorem rt4_26 : rt4 26 = 5099 := by decide +kernel
private theorem rt4_28 : rt4 28 = 5291 := by decide +kernel
private theorem rt4_31 : rt4 31 = 5567 := by decide +kernel
private theorem rt4_33 : rt4 33 = 5744 := by decide +kernel
private theorem rt4_35 : rt4 35 = 5916 := by decide +kernel
private theorem rt4_40 : rt4 40 = 6324 := by decide +kernel
private theorem rt4_41 : rt4 41 = 6403 := by decide +kernel
private theorem rt4_43 : rt4 43 = 6557 := by decide +kernel
private theorem rt4_47 : rt4 47 = 6855 := by decide +kernel
private theorem rt4_52 : rt4 52 = 7211 := by decide +kernel
private theorem rt4_55 : rt4 55 = 7416 := by decide +kernel
private theorem rt4_56 : rt4 56 = 7483 := by decide +kernel

/- ## 3. One-round Chebyshev bootstrap on divisors of `60060`: `LB_L2` and `UB_U2` -/

private def L2_pe : List (ℕ × ℕ) := [(3, 19996), (5, 19996), (11, 687), (13, 19996), (14, 1781), (22, 17528), (30, 8123), (70, 26339), (77, 11186), (78, 11685), (105, 33962), (130, 42023), (165, 14279), (182, 22651), (195, 28494), (231, 15153), (273, 47085), (330, 9998), (429, 44553), (455, 45679), (715, 12592), (1001, 43304), (1430, 5312), (2002, 11185), (2310, 46116), (2730, 62863), (4290, 29025), (6006, 66612), (10010, 25651), (15015, 137066), (30030, 32213)]
private def L2_po : List (ℕ × ℕ) := [(1, 19996), (15, 1781), (21, 19996), (33, 15559), (39, 19996), (55, 19996), (65, 19996), (77, 6342), (91, 14341), (143, 19995), (385, 2500), (1155, 33806), (1365, 16340), (2145, 36524), (3003, 92044), (5005, 25057)]
private def L2_ne : List (ℕ × ℕ) := [(1, 19996), (7, 1781), (10, 8123), (15, 21777), (21, 18215), (26, 19996), (33, 16246), (35, 18215), (39, 19996), (55, 687), (65, 34587), (66, 4718), (91, 30775), (110, 4468), (143, 22464), (154, 3000), (210, 33118), (286, 20371), (385, 5562), (390, 25838), (462, 10498), (546, 38336), (770, 19184), (858, 8499), (910, 41616), (1155, 14310), (1365, 84702), (2145, 64331), (3003, 96575), (5005, 70392)]
private def L2_no : List (ℕ × ℕ) := [(3, 19996), (5, 19996), (7, 19996), (11, 19996), (13, 19996), (105, 1781), (165, 19121), (195, 1781), (231, 14466), (273, 27151), (429, 30150), (455, 6218), (715, 19996), (1001, 43648), (15015, 11185)]
private def L2_p : List (ℕ × ℕ) := L2_pe.map (fun p => (2 * p.1, p.2)) ++ L2_po
private def L2_n : List (ℕ × ℕ) := L2_ne.map (fun p => (2 * p.1, p.2)) ++ L2_no
private def WL2 : Weights4 := mkW4 L2_p L2_n
private def RL2 : Runs4 := [(14, 17, 1780), (14, 19, 19995), (15, 17, 18215), (20, 23, 687), (20, 41, 7436), (33, 41, 4436)]

private theorem WL2_pos : ∀ p ∈ WL2, 1 ≤ p.1 := by decide +kernel
private theorem WL2_dvd : ∀ p ∈ WL2, p.1 ∣ 60060 := by decide +kernel
private theorem WL2_mean : fW4 WL2 60060 = 0 := by rw [WL2, fW4_mkW4]; decide +kernel
private theorem RL2_ok : ∀ r ∈ RL2, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
private theorem RL2_B : ∀ r ∈ RL2, r.2.1 ≤ 41 := by decide +kernel
private theorem L2_p_ok : ∀ p ∈ L2_p, 0 < p.1 ∧ p.1 ∣ 60060 := by decide +kernel
private theorem L2_n_ok : ∀ p ∈ L2_n, 0 < p.1 ∧ p.1 ∣ 60060 := by decide +kernel
private theorem L2_pmax_eq : evN4 L2_p 60059 = 1865281157 := by decide +kernel
private theorem L2_nmax_eq : evN4 L2_n 60059 = 1865504706 := by decide +kernel

private def evL2pe (t : ℕ) : ℕ := 19996 * (t / 3) + 19996 * (t / 5) + 687 * (t / 11) + 19996 * (t / 13) + 1781 * (t / 14) + 17528 * (t / 22) + 8123 * (t / 30) + 26339 * (t / 70) + 11186 * (t / 77) + 11685 * (t / 78) + 33962 * (t / 105) + 42023 * (t / 130) + 14279 * (t / 165) + 22651 * (t / 182) + 28494 * (t / 195) + 15153 * (t / 231) + 47085 * (t / 273) + 9998 * (t / 330) + 44553 * (t / 429) + 45679 * (t / 455) + 12592 * (t / 715) + 43304 * (t / 1001) + 5312 * (t / 1430) + 11185 * (t / 2002) + 46116 * (t / 2310) + 62863 * (t / 2730) + 29025 * (t / 4290) + 66612 * (t / 6006) + 25651 * (t / 10010) + 137066 * (t / 15015) + 32213 * (t / 30030)
private def evL2po (k : ℕ) : ℕ := 19996 * k + 1781 * (k / 15) + 19996 * (k / 21) + 15559 * (k / 33) + 19996 * (k / 39) + 19996 * (k / 55) + 19996 * (k / 65) + 6342 * (k / 77) + 14341 * (k / 91) + 19995 * (k / 143) + 2500 * (k / 385) + 33806 * (k / 1155) + 16340 * (k / 1365) + 36524 * (k / 2145) + 92044 * (k / 3003) + 25057 * (k / 5005)
private def evL2ne (t : ℕ) : ℕ := 19996 * t + 1781 * (t / 7) + 8123 * (t / 10) + 21777 * (t / 15) + 18215 * (t / 21) + 19996 * (t / 26) + 16246 * (t / 33) + 18215 * (t / 35) + 19996 * (t / 39) + 687 * (t / 55) + 34587 * (t / 65) + 4718 * (t / 66) + 30775 * (t / 91) + 4468 * (t / 110) + 22464 * (t / 143) + 3000 * (t / 154) + 33118 * (t / 210) + 20371 * (t / 286) + 5562 * (t / 385) + 25838 * (t / 390) + 10498 * (t / 462) + 38336 * (t / 546) + 19184 * (t / 770) + 8499 * (t / 858) + 41616 * (t / 910) + 14310 * (t / 1155) + 84702 * (t / 1365) + 64331 * (t / 2145) + 96575 * (t / 3003) + 70392 * (t / 5005)
private def evL2no (k : ℕ) : ℕ := 19996 * (k / 3) + 19996 * (k / 5) + 19996 * (k / 7) + 19996 * (k / 11) + 19996 * (k / 13) + 1781 * (k / 105) + 19121 * (k / 165) + 1781 * (k / 195) + 14466 * (k / 231) + 27151 * (k / 273) + 30150 * (k / 429) + 6218 * (k / 455) + 19996 * (k / 715) + 43648 * (k / 1001) + 11185 * (k / 15015)
private theorem evL2pe_eq (t : ℕ) : evN4 L2_pe t = evL2pe t := by simp only [L2_pe, evN4, evL2pe, add_zero]; ring
private theorem evL2po_eq (k : ℕ) : evN4 L2_po k = evL2po k := by simp only [L2_po, evN4, evL2po, Nat.div_one, add_zero]; ring
private theorem evL2ne_eq (t : ℕ) : evN4 L2_ne t = evL2ne t := by simp only [L2_ne, evN4, evL2ne, Nat.div_one, add_zero]; ring
private theorem evL2no_eq (k : ℕ) : evN4 L2_no k = evL2no k := by simp only [L2_no, evN4, evL2no, add_zero]; ring

private def chkL2 (t : ℕ) : Bool :=
  let pe := evL2pe t
  let ne := evL2ne t
  let k0 := 2 * t
  let p0 := pe + evL2po k0
  let n0 := ne + evL2no k0
  let k1 := k0 + 1
  let p1 := pe + evL2po k1
  let n1 := ne + evL2no k1
  Nat.ble p0 (19997 + n0) && Nat.ble (1865281157 + n0) (1865524703 + p0) &&
  Nat.ble p1 (19997 + n1) && Nat.ble (1865281157 + n1) (1865524703 + p1)

private theorem L2_c0 : loopAll4 chkL2 1001 0 = true := by decide +kernel
private theorem L2_c1 : loopAll4 chkL2 1001 1001 = true := by decide +kernel
private theorem L2_c2 : loopAll4 chkL2 1001 2002 = true := by decide +kernel
private theorem L2_c3 : loopAll4 chkL2 1001 3003 = true := by decide +kernel
private theorem L2_c4 : loopAll4 chkL2 1001 4004 = true := by decide +kernel
private theorem L2_c5 : loopAll4 chkL2 1001 5005 = true := by decide +kernel
private theorem L2_c6 : loopAll4 chkL2 1001 6006 = true := by decide +kernel
private theorem L2_c7 : loopAll4 chkL2 1001 7007 = true := by decide +kernel
private theorem L2_c8 : loopAll4 chkL2 1001 8008 = true := by decide +kernel
private theorem L2_c9 : loopAll4 chkL2 1001 9009 = true := by decide +kernel
private theorem L2_c10 : loopAll4 chkL2 1001 10010 = true := by decide +kernel
private theorem L2_c11 : loopAll4 chkL2 1001 11011 = true := by decide +kernel
private theorem L2_c12 : loopAll4 chkL2 1001 12012 = true := by decide +kernel
private theorem L2_c13 : loopAll4 chkL2 1001 13013 = true := by decide +kernel
private theorem L2_c14 : loopAll4 chkL2 1001 14014 = true := by decide +kernel

private theorem L2_half (k : ℕ) (hk : k < 30030) :
    evN4 L2_p k ≤ 19997 + evN4 L2_n k ∧ 1865281157 + evN4 L2_n k ≤ 1865524703 + evN4 L2_p k := by
  set t := k / 2
  have ht : t < 15015 := by omega
  have hchk : chkL2 t = true := by
    by_cases h0 : t < 1001
    · exact loopAll4_sound chkL2 1001 0 L2_c0 t (by omega) (by omega)
    by_cases h1 : t < 2002
    · exact loopAll4_sound chkL2 1001 1001 L2_c1 t (by omega) (by omega)
    by_cases h2 : t < 3003
    · exact loopAll4_sound chkL2 1001 2002 L2_c2 t (by omega) (by omega)
    by_cases h3 : t < 4004
    · exact loopAll4_sound chkL2 1001 3003 L2_c3 t (by omega) (by omega)
    by_cases h4 : t < 5005
    · exact loopAll4_sound chkL2 1001 4004 L2_c4 t (by omega) (by omega)
    by_cases h5 : t < 6006
    · exact loopAll4_sound chkL2 1001 5005 L2_c5 t (by omega) (by omega)
    by_cases h6 : t < 7007
    · exact loopAll4_sound chkL2 1001 6006 L2_c6 t (by omega) (by omega)
    by_cases h7 : t < 8008
    · exact loopAll4_sound chkL2 1001 7007 L2_c7 t (by omega) (by omega)
    by_cases h8 : t < 9009
    · exact loopAll4_sound chkL2 1001 8008 L2_c8 t (by omega) (by omega)
    by_cases h9 : t < 10010
    · exact loopAll4_sound chkL2 1001 9009 L2_c9 t (by omega) (by omega)
    by_cases h10 : t < 11011
    · exact loopAll4_sound chkL2 1001 10010 L2_c10 t (by omega) (by omega)
    by_cases h11 : t < 12012
    · exact loopAll4_sound chkL2 1001 11011 L2_c11 t (by omega) (by omega)
    by_cases h12 : t < 13013
    · exact loopAll4_sound chkL2 1001 12012 L2_c12 t (by omega) (by omega)
    by_cases h13 : t < 14014
    · exact loopAll4_sound chkL2 1001 13013 L2_c13 t (by omega) (by omega)
    exact loopAll4_sound chkL2 1001 14014 L2_c14 t (by omega) (by omega)
  simp only [chkL2, Bool.and_eq_true, Nat.ble_eq] at hchk
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hkeq : k = 2 * t := by omega
    rw [hkeq]
    have hp : evN4 L2_p (2 * t) = evL2pe t + evL2po (2 * t) := by
      rw [L2_p, evN4_append, evN4_map_two_even, evL2pe_eq, evL2po_eq]
    have hn : evN4 L2_n (2 * t) = evL2ne t + evL2no (2 * t) := by
      rw [L2_n, evN4_append, evN4_map_two_even, evL2ne_eq, evL2no_eq]
    rw [hp, hn]; exact ⟨hchk.1.1.1, hchk.1.1.2⟩
  · have hkeq : k = 2 * t + 1 := by omega
    rw [hkeq]
    have hp : evN4 L2_p (2 * t + 1) = evL2pe t + evL2po (2 * t + 1) := by
      rw [L2_p, evN4_append, evN4_map_two_odd, evL2pe_eq, evL2po_eq]
    have hn : evN4 L2_n (2 * t + 1) = evL2ne t + evL2no (2 * t + 1) := by
      rw [L2_n, evN4_append, evN4_map_two_odd, evL2ne_eq, evL2no_eq]
    rw [hp, hn]; exact ⟨hchk.1.2, hchk.2⟩

private theorem L2_per : ∀ k < 60060, fW4 WL2 k ≤ 19997 := by
  intro k hk
  rw [WL2, fW4_mkW4]
  by_cases hlt : k < 30030
  · have h := (L2_half k hlt).1; omega
  · set k' := 60059 - k
    have hk' : k' < 30030 := by omega
    have h := (L2_half k' hk').2
    have hp := evN4_reflect L2_p 60060 L2_p_ok k' (by omega)
    have hn := evN4_reflect L2_n 60060 L2_n_ok k' (by omega)
    rw [show 60060 - 1 = 60059 by rfl, show 60059 - k' = k by omega, L2_pmax_eq] at hp
    rw [show 60060 - 1 = 60059 by rfl, show 60059 - k' = k by omega, L2_nmax_eq] at hn
    omega

private theorem L2_small : ∀ k < 41, 1 ≤ k → fW4 WL2 k + hR4 RL2 k ≤ 19997 := by decide +kernel
private theorem L2_pt : ∀ k, 1 ≤ k → fW4 WL2 k + hR4 RL2 k ≤ 19997 :=
  lower_pt4 WL2 RL2 19997 60060 41 (by norm_num) WL2_dvd WL2_mean RL2_B L2_small L2_per

set_option maxRecDepth 40000 in
private theorem L2_KW : ((18715161633266 : ℝ) / 1000000000) ≤ KW4 WL2 := by
  simp only [WL2, L2_p, L2_n, L2_pe, L2_po, L2_ne, L2_no, mkW4, posW4, negW4, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW4]
  norm_num only
  simp only [Real.log_one, lg6_6, lg6_10, lg6_14, lg6_15, lg6_20, lg6_21, lg6_22, lg6_26, lg6_28, lg6_30, lg6_33, lg6_39, lg6_42, lg6_44, lg6_52, lg6_55, lg6_60, lg6_65, lg6_66, lg6_70, lg6_77, lg6_78, lg6_91, lg6_105, lg6_110, lg6_130, lg6_132, lg6_140, lg6_143, lg6_154, lg6_156, lg6_165, lg6_182, lg6_195, lg6_210, lg6_220, lg6_231, lg6_260, lg6_273, lg6_286, lg6_308, lg6_330, lg6_364, lg6_385, lg6_390, lg6_420, lg6_429, lg6_455, lg6_462, lg6_546, lg6_572, lg6_660, lg6_715, lg6_770, lg6_780, lg6_858, lg6_910, lg6_924, lg6_1001, lg6_1092, lg6_1155, lg6_1365, lg6_1430, lg6_1540, lg6_1716, lg6_1820, lg6_2002, lg6_2145, lg6_2310, lg6_2730, lg6_2860, lg6_3003, lg6_4004, lg6_4290, lg6_4620, lg6_5005, lg6_5460, lg6_6006, lg6_8580, lg6_10010, lg6_12012, lg6_15015, lg6_20020, lg6_30030, lg6_60060]
  linarith [E699N3.log2_lo', E699N3.log2_hi', E699N3.log3_lo, E699N3.log3_hi, E699N3.log5_lo, E699N3.log5_hi, E699N3.log7_lo, E699N3.log7_hi, E699N3.log11_lo, E699N3.log11_hi, log13_lo, log13_hi]

private theorem L2_abs : absW4 WL2 ≤ 2331255 := by
  rw [WL2, absW4_mkW4]; norm_num [sumN4, L2_p, L2_n, L2_pe, L2_po, L2_ne, L2_no]

private theorem LB_L2 : LB4 ((960234 : ℝ) / 1000000) (736 : ℝ) :=
  lower_round4 WL2 RL2 19997 60060 (by norm_num) (by norm_num) WL2_pos WL2_dvd WL2_mean RL2_ok L2_pt
    (G := gainR4 ((950833 : ℝ) / 1000000) ((65269 : ℝ) / 62500) RL2)
    (E := errR4 ((950833 : ℝ) / 1000000) 339 539 RL2)
    L2_KW L2_abs
    (SR4_ge RL2 RL2_ok (L := (950833 : ℝ) / 1000000) (U := (65269 : ℝ) / 62500) (eL := 339) (eU := 539) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L1' UB_U1')
    (by norm_num [gainR4, errR4, RL2, rr4, rt4_1, rt4_14, rt4_15, rt4_17, rt4_19, rt4_20, rt4_23, rt4_26, rt4_28, rt4_31, rt4_33, rt4_35, rt4_40, rt4_41, rt4_43, rt4_47, rt4_52, rt4_55, rt4_56])
    (by norm_num [gainR4, errR4, RL2, rr4, rt4_1, rt4_14, rt4_15, rt4_17, rt4_19, rt4_20, rt4_23, rt4_26, rt4_28, rt4_31, rt4_33, rt4_35, rt4_40, rt4_41, rt4_43, rt4_47, rt4_52, rt4_55, rt4_56])

private def U2_pe : List (ℕ × ℕ) := [(3, 20004), (5, 20004), (7, 20004), (11, 20004), (13, 8908), (30, 12080), (42, 17963), (55, 15776), (70, 13107), (78, 22462), (105, 55445), (110, 3137), (130, 29946), (154, 12922), (165, 250), (182, 24962), (195, 48296), (231, 36945), (273, 12804), (286, 16585), (429, 48140), (455, 53195), (715, 8696), (770, 4024), (858, 1211), (1001, 31499), (1155, 17514), (2730, 37295), (4290, 1), (5005, 31274)]
private def U2_po : List (ℕ × ℕ) := [(1, 20004), (15, 20004), (21, 20004), (33, 12080), (39, 11096), (77, 5420), (91, 20004), (143, 17500), (165, 1831), (273, 14490), (715, 6577), (1365, 2361), (2145, 2259), (3003, 39908), (5005, 533)]
private def U2_ne : List (ℕ × ℕ) := [(1, 20004), (10, 12080), (14, 20000), (15, 40008), (21, 32969), (22, 12926), (26, 17042), (33, 12080), (35, 20004), (39, 25424), (65, 8908), (66, 5605), (77, 5420), (91, 28912), (143, 45528), (210, 41470), (330, 16200), (385, 22561), (390, 40203), (462, 68), (546, 20052), (910, 51186), (1365, 60329), (1430, 4297), (2002, 14267), (2145, 23386), (2310, 16631), (3003, 55052), (6006, 11753), (10010, 33641), (15015, 37375), (30030, 33444)]
private def U2_no : List (ℕ × ℕ) := [(3, 20004), (5, 20004), (7, 20004), (11, 20004), (13, 20004), (55, 13911), (105, 11870), (195, 1492), (231, 32088), (385, 417), (429, 20672), (455, 24588), (1001, 48449), (1155, 4539), (15015, 8945)]
private def U2_p : List (ℕ × ℕ) := U2_pe.map (fun p => (2 * p.1, p.2)) ++ U2_po
private def U2_n : List (ℕ × ℕ) := U2_ne.map (fun p => (2 * p.1, p.2)) ++ U2_no
private def WU2 : Weights4 := mkW4 U2_p U2_n
private def RU2 : Runs4 := [(17, 35, 20004), (19, 52, 7923), (23, 26, 11095), (23, 40, 984), (23, 52, 7923), (31, 52, 12080), (41, 55, 7039), (43, 52, 210), (43, 55, 6867), (47, 55, 3), (47, 56, 19999)]

private theorem WU2_pos : ∀ p ∈ WU2, 1 ≤ p.1 := by decide +kernel
private theorem WU2_dvd : ∀ p ∈ WU2, p.1 ∣ 60060 := by decide +kernel
private theorem WU2_mean : fW4 WU2 60060 = 0 := by rw [WU2, fW4_mkW4]; decide +kernel
private theorem RU2_ok : ∀ r ∈ RU2, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
private theorem U2_p_ok : ∀ p ∈ U2_p, 0 < p.1 ∧ p.1 ∣ 60060 := by decide +kernel
private theorem U2_n_ok : ∀ p ∈ U2_n, 0 < p.1 ∧ p.1 ∣ 60060 := by decide +kernel
private theorem U2_pmax_eq : evN4 U2_p 60059 = 1991499983 := by decide +kernel
private theorem U2_nmax_eq : evN4 U2_n 60059 = 1991282691 := by decide +kernel

private def evU2pe (t : ℕ) : ℕ := 20004 * (t / 3) + 20004 * (t / 5) + 20004 * (t / 7) + 20004 * (t / 11) + 8908 * (t / 13) + 12080 * (t / 30) + 17963 * (t / 42) + 15776 * (t / 55) + 13107 * (t / 70) + 22462 * (t / 78) + 55445 * (t / 105) + 3137 * (t / 110) + 29946 * (t / 130) + 12922 * (t / 154) + 250 * (t / 165) + 24962 * (t / 182) + 48296 * (t / 195) + 36945 * (t / 231) + 12804 * (t / 273) + 16585 * (t / 286) + 48140 * (t / 429) + 53195 * (t / 455) + 8696 * (t / 715) + 4024 * (t / 770) + 1211 * (t / 858) + 31499 * (t / 1001) + 17514 * (t / 1155) + 37295 * (t / 2730) + 1 * (t / 4290) + 31274 * (t / 5005)
private def evU2po (k : ℕ) : ℕ := 20004 * k + 20004 * (k / 15) + 20004 * (k / 21) + 12080 * (k / 33) + 11096 * (k / 39) + 5420 * (k / 77) + 20004 * (k / 91) + 17500 * (k / 143) + 1831 * (k / 165) + 14490 * (k / 273) + 6577 * (k / 715) + 2361 * (k / 1365) + 2259 * (k / 2145) + 39908 * (k / 3003) + 533 * (k / 5005)
private def evU2ne (t : ℕ) : ℕ := 20004 * t + 12080 * (t / 10) + 20000 * (t / 14) + 40008 * (t / 15) + 32969 * (t / 21) + 12926 * (t / 22) + 17042 * (t / 26) + 12080 * (t / 33) + 20004 * (t / 35) + 25424 * (t / 39) + 8908 * (t / 65) + 5605 * (t / 66) + 5420 * (t / 77) + 28912 * (t / 91) + 45528 * (t / 143) + 41470 * (t / 210) + 16200 * (t / 330) + 22561 * (t / 385) + 40203 * (t / 390) + 68 * (t / 462) + 20052 * (t / 546) + 51186 * (t / 910) + 60329 * (t / 1365) + 4297 * (t / 1430) + 14267 * (t / 2002) + 23386 * (t / 2145) + 16631 * (t / 2310) + 55052 * (t / 3003) + 11753 * (t / 6006) + 33641 * (t / 10010) + 37375 * (t / 15015) + 33444 * (t / 30030)
private def evU2no (k : ℕ) : ℕ := 20004 * (k / 3) + 20004 * (k / 5) + 20004 * (k / 7) + 20004 * (k / 11) + 20004 * (k / 13) + 13911 * (k / 55) + 11870 * (k / 105) + 1492 * (k / 195) + 32088 * (k / 231) + 417 * (k / 385) + 20672 * (k / 429) + 24588 * (k / 455) + 48449 * (k / 1001) + 4539 * (k / 1155) + 8945 * (k / 15015)
private theorem evU2pe_eq (t : ℕ) : evN4 U2_pe t = evU2pe t := by simp only [U2_pe, evN4, evU2pe, add_zero]; ring
private theorem evU2po_eq (k : ℕ) : evN4 U2_po k = evU2po k := by simp only [U2_po, evN4, evU2po, Nat.div_one, add_zero]; ring
private theorem evU2ne_eq (t : ℕ) : evN4 U2_ne t = evU2ne t := by simp only [U2_ne, evN4, evU2ne, Nat.div_one, add_zero]; ring
private theorem evU2no_eq (k : ℕ) : evN4 U2_no k = evU2no k := by simp only [U2_no, evN4, evU2no, add_zero]; ring

private def chkU2 (t : ℕ) : Bool :=
  let pe := evU2pe t
  let ne := evU2ne t
  let k0 := 2 * t
  let p0 := pe + evU2po k0
  let n0 := ne + evU2no k0
  let k1 := k0 + 1
  let p1 := pe + evU2po k1
  let n1 := ne + evU2no k1
  Nat.ble n0 p0 && Nat.ble (1991282691 + p0) (1991499983 + n0) &&
  Nat.ble n1 p1 && Nat.ble (1991282691 + p1) (1991499983 + n1)

private theorem U2_c0 : loopAll4 chkU2 1001 0 = true := by decide +kernel
private theorem U2_c1 : loopAll4 chkU2 1001 1001 = true := by decide +kernel
private theorem U2_c2 : loopAll4 chkU2 1001 2002 = true := by decide +kernel
private theorem U2_c3 : loopAll4 chkU2 1001 3003 = true := by decide +kernel
private theorem U2_c4 : loopAll4 chkU2 1001 4004 = true := by decide +kernel
private theorem U2_c5 : loopAll4 chkU2 1001 5005 = true := by decide +kernel
private theorem U2_c6 : loopAll4 chkU2 1001 6006 = true := by decide +kernel
private theorem U2_c7 : loopAll4 chkU2 1001 7007 = true := by decide +kernel
private theorem U2_c8 : loopAll4 chkU2 1001 8008 = true := by decide +kernel
private theorem U2_c9 : loopAll4 chkU2 1001 9009 = true := by decide +kernel
private theorem U2_c10 : loopAll4 chkU2 1001 10010 = true := by decide +kernel
private theorem U2_c11 : loopAll4 chkU2 1001 11011 = true := by decide +kernel
private theorem U2_c12 : loopAll4 chkU2 1001 12012 = true := by decide +kernel
private theorem U2_c13 : loopAll4 chkU2 1001 13013 = true := by decide +kernel
private theorem U2_c14 : loopAll4 chkU2 1001 14014 = true := by decide +kernel

private theorem U2_half (k : ℕ) (hk : k < 30030) :
    evN4 U2_n k ≤ evN4 U2_p k ∧ 1991282691 + evN4 U2_p k ≤ 1991499983 + evN4 U2_n k := by
  set t := k / 2
  have ht : t < 15015 := by omega
  have hchk : chkU2 t = true := by
    by_cases h0 : t < 1001
    · exact loopAll4_sound chkU2 1001 0 U2_c0 t (by omega) (by omega)
    by_cases h1 : t < 2002
    · exact loopAll4_sound chkU2 1001 1001 U2_c1 t (by omega) (by omega)
    by_cases h2 : t < 3003
    · exact loopAll4_sound chkU2 1001 2002 U2_c2 t (by omega) (by omega)
    by_cases h3 : t < 4004
    · exact loopAll4_sound chkU2 1001 3003 U2_c3 t (by omega) (by omega)
    by_cases h4 : t < 5005
    · exact loopAll4_sound chkU2 1001 4004 U2_c4 t (by omega) (by omega)
    by_cases h5 : t < 6006
    · exact loopAll4_sound chkU2 1001 5005 U2_c5 t (by omega) (by omega)
    by_cases h6 : t < 7007
    · exact loopAll4_sound chkU2 1001 6006 U2_c6 t (by omega) (by omega)
    by_cases h7 : t < 8008
    · exact loopAll4_sound chkU2 1001 7007 U2_c7 t (by omega) (by omega)
    by_cases h8 : t < 9009
    · exact loopAll4_sound chkU2 1001 8008 U2_c8 t (by omega) (by omega)
    by_cases h9 : t < 10010
    · exact loopAll4_sound chkU2 1001 9009 U2_c9 t (by omega) (by omega)
    by_cases h10 : t < 11011
    · exact loopAll4_sound chkU2 1001 10010 U2_c10 t (by omega) (by omega)
    by_cases h11 : t < 12012
    · exact loopAll4_sound chkU2 1001 11011 U2_c11 t (by omega) (by omega)
    by_cases h12 : t < 13013
    · exact loopAll4_sound chkU2 1001 12012 U2_c12 t (by omega) (by omega)
    by_cases h13 : t < 14014
    · exact loopAll4_sound chkU2 1001 13013 U2_c13 t (by omega) (by omega)
    exact loopAll4_sound chkU2 1001 14014 U2_c14 t (by omega) (by omega)
  simp only [chkU2, Bool.and_eq_true, Nat.ble_eq] at hchk
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hkeq : k = 2 * t := by omega
    rw [hkeq]
    have hp : evN4 U2_p (2 * t) = evU2pe t + evU2po (2 * t) := by
      rw [U2_p, evN4_append, evN4_map_two_even, evU2pe_eq, evU2po_eq]
    have hn : evN4 U2_n (2 * t) = evU2ne t + evU2no (2 * t) := by
      rw [U2_n, evN4_append, evN4_map_two_even, evU2ne_eq, evU2no_eq]
    rw [hp, hn]; exact ⟨hchk.1.1.1, hchk.1.1.2⟩
  · have hkeq : k = 2 * t + 1 := by omega
    rw [hkeq]
    have hp : evN4 U2_p (2 * t + 1) = evU2pe t + evU2po (2 * t + 1) := by
      rw [U2_p, evN4_append, evN4_map_two_odd, evU2pe_eq, evU2po_eq]
    have hn : evN4 U2_n (2 * t + 1) = evU2ne t + evU2no (2 * t + 1) := by
      rw [U2_n, evN4_append, evN4_map_two_odd, evU2ne_eq, evU2no_eq]
    rw [hp, hn]; exact ⟨hchk.1.2, hchk.2⟩

private theorem U2_per : ∀ k < 60060, 0 ≤ fW4 WU2 k := by
  intro k hk
  rw [WU2, fW4_mkW4]
  by_cases hlt : k < 30030
  · have h := (U2_half k hlt).1; omega
  · set k' := 60059 - k
    have hk' : k' < 30030 := by omega
    have h := (U2_half k' hk').2
    have hp := evN4_reflect U2_p 60060 U2_p_ok k' (by omega)
    have hn := evN4_reflect U2_n 60060 U2_n_ok k' (by omega)
    rw [show 60060 - 1 = 60059 by rfl, show 60059 - k' = k by omega, U2_pmax_eq] at hp
    rw [show 60060 - 1 = 60059 by rfl, show 60059 - k' = k by omega, U2_nmax_eq] at hn
    omega

private theorem U2_small : ∀ k < 56, 1 ≤ k → hR4 ((1, 28, 20004) :: RU2) k ≤ fW4 WU2 k := by decide +kernel
private theorem U2_B' : ∀ r ∈ ((1, 28, 20004) :: RU2 : Runs4), r.2.1 ≤ 56 := by decide +kernel
private theorem U2_pt : ∀ k, 1 ≤ k → hR4 ((1, 28, 20004) :: RU2) k ≤ fW4 WU2 k :=
  upper_pt4 WU2 ((1, 28, 20004) :: RU2) 60060 56 (by norm_num) WU2_dvd WU2_mean U2_B' U2_small U2_per

set_option maxRecDepth 40000 in
private theorem U2_KW : KW4 WU2 ≤ ((21215885424199 : ℝ) / 1000000000) := by
  simp only [WU2, U2_p, U2_n, U2_pe, U2_po, U2_ne, U2_no, mkW4, posW4, negW4, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW4]
  norm_num only
  simp only [Real.log_one, lg6_6, lg6_10, lg6_14, lg6_15, lg6_20, lg6_21, lg6_22, lg6_26, lg6_28, lg6_30, lg6_33, lg6_39, lg6_42, lg6_44, lg6_52, lg6_55, lg6_60, lg6_66, lg6_70, lg6_77, lg6_78, lg6_84, lg6_91, lg6_105, lg6_110, lg6_130, lg6_132, lg6_140, lg6_143, lg6_154, lg6_156, lg6_165, lg6_182, lg6_195, lg6_210, lg6_220, lg6_231, lg6_260, lg6_273, lg6_286, lg6_308, lg6_330, lg6_364, lg6_385, lg6_390, lg6_420, lg6_429, lg6_455, lg6_462, lg6_546, lg6_572, lg6_660, lg6_715, lg6_770, lg6_780, lg6_858, lg6_910, lg6_924, lg6_1001, lg6_1092, lg6_1155, lg6_1365, lg6_1430, lg6_1540, lg6_1716, lg6_1820, lg6_2002, lg6_2145, lg6_2310, lg6_2730, lg6_2860, lg6_3003, lg6_4004, lg6_4290, lg6_4620, lg6_5005, lg6_5460, lg6_6006, lg6_8580, lg6_10010, lg6_12012, lg6_15015, lg6_20020, lg6_30030, lg6_60060]
  linarith [E699N3.log2_lo', E699N3.log2_hi', E699N3.log3_lo, E699N3.log3_hi, E699N3.log5_lo, E699N3.log5_hi, E699N3.log7_lo, E699N3.log7_hi, E699N3.log11_lo, E699N3.log11_hi, log13_lo, log13_hi]

private theorem U2_abs : absW4 WU2 ≤ 1894340 := by
  rw [WU2, absW4_mkW4]; norm_num [sumN4, U2_p, U2_n, U2_pe, U2_po, U2_ne, U2_no]

private theorem UB_U2 : UB4 ((1037610 : ℝ) / 1000000) (1501 : ℝ) :=
  upper_round4 WU2 RU2 20004 60060 28 (by norm_num) (by norm_num) (by norm_num) WU2_pos WU2_dvd WU2_mean RU2_ok U2_pt
    (G := gainR4 ((960234 : ℝ) / 1000000) ((65269 : ℝ) / 62500) RU2)
    (E := errR4 ((960234 : ℝ) / 1000000) 736 539 RU2)
    U2_KW U2_abs
    (SR4_ge RU2 RU2_ok (L := (960234 : ℝ) / 1000000) (U := (65269 : ℝ) / 62500) (eL := 736) (eU := 539) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L2 UB_U1')
    (by norm_num [gainR4, errR4, RU2, rr4, rt4_1, rt4_14, rt4_15, rt4_17, rt4_19, rt4_20, rt4_23, rt4_26, rt4_28, rt4_31, rt4_33, rt4_35, rt4_40, rt4_41, rt4_43, rt4_47, rt4_52, rt4_55, rt4_56])
    (by norm_num [gainR4, errR4, RU2, rr4, rt4_1, rt4_14, rt4_15, rt4_17, rt4_19, rt4_20, rt4_23, rt4_26, rt4_28, rt4_31, rt4_33, rt4_35, rt4_40, rt4_41, rt4_43, rt4_47, rt4_52, rt4_55, rt4_56])
    (by norm_num) (by norm_num)

/- ## 4. Prime in `(N, 13 * N / 12]` for all `N ≥ 50000` -/

private def pm4 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then (pm4 f (b * b % m) (e / 2) m) * b % m
    else pm4 f (b * b % m) (e / 2) m

private theorem pm4_eq : ∀ (f b e m : ℕ), e < 2 ^ f → pm4 f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm4]
  | f + 1, b, e, m, h => by
    have ih := pm4_eq f (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    unfold pm4
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih, key, h1, pow_one, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h2 : e % 2 = 0 := by omega
      rw [ih, key, h2, pow_zero, mul_one, ← Nat.pow_mod]

private def lucOK4 (p a e2 e3 e5 e7 : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p - 1 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) &&
  decide (p < 2 ^ 64) && (pm4 64 a (p - 1) p == 1) &&
  (pm4 64 a ((p - 1) / 2) p != 1) &&
  (decide (¬ 3 ∣ p - 1) || (pm4 64 a ((p - 1) / 3) p != 1)) &&
  (decide (¬ 5 ∣ p - 1) || (pm4 64 a ((p - 1) / 5) p != 1)) &&
  (decide (¬ 7 ∣ p - 1) || (pm4 64 a ((p - 1) / 7) p != 1))

private theorem lucOK4_sound {p a e2 e3 e5 e7 : ℕ} (h : lucOK4 p a e2 e3 e5 e7 = true) : p.Prime := by
  simp only [lucOK4, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hfac⟩, h64⟩, h1⟩, h2⟩, h3'⟩, h5⟩, h7⟩ := h
  have hp2 : 2 ≤ p := by omega
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 64 := fun k hk => by omega
  rw [pm4_eq 64 _ _ _ (hlt _ le_rfl)] at h1
  rw [pm4_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h2
  apply lucas_primality p (a : ZMod p) ((E699Luc.zmod_pow_eq_one hp2).2 h1)
  intro q hq hqd
  rw [Ne, E699Luc.zmod_pow_eq_one hp2]
  rw [hfac] at hqd
  rcases E699Luc.smooth_prime hq hqd with rfl | rfl | rfl | rfl
  · exact h2
  · rw [← hfac] at hqd
    rcases h3' with h | h
    · exact absurd hqd h
    · rwa [pm4_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h5 with h | h
    · exact absurd hqd h
    · rwa [pm4_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h7 with h | h
    · exact absurd hqd h
    · rwa [pm4_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h

private def primeB4 (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (Nat.sqrt p - 1)).all (fun m => p % m != 0)

private theorem primeB4_sound {p : ℕ} (h : primeB4 p = true) : p.Prime := by
  simp only [primeB4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hd => ?_⟩
  exact h m ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

private def pockOK4 (p q a : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p < 2 ^ 24) && decide (p < q * q) && decide (q ∣ p - 1) &&
  primeB4 q && (pm4 24 a (p - 1) p == 1) &&
  (Nat.gcd (pm4 24 a ((p - 1) / q) p + p - 1) p == 1)

private theorem pockOK4_sound {p q a : ℕ} (h : pockOK4 p q a = true) : p.Prime := by
  simp only [pockOK4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, h24⟩, hqq⟩, hqdvd⟩, hqp⟩, hpow⟩, hgcd⟩ := h
  have hq : q.Prime := primeB4_sound hqp
  rw [pm4_eq 24 _ _ _ (by omega)] at hpow
  rw [pm4_eq 24 _ _ _ (by have := Nat.div_le_self (p - 1) q; omega)] at hgcd
  by_contra hnp
  set r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrr : r * r ≤ p := by simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hrltq : r < q := by nlinarith
  let _ : Fact r.Prime := ⟨hr⟩
  set u : ZMod r := (a : ZMod r)
  have hpZ : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hrp
  have hmodZ : ∀ m : ℕ, (m : ZMod r) = ((m % p : ℕ) : ZMod r) := by
    intro m
    have hd := (Nat.div_add_mod m p).symm
    have hcast := congrArg (Nat.cast (R := ZMod r)) hd
    push_cast at hcast
    rw [hpZ, zero_mul, zero_add] at hcast
    exact hcast
  have hu_pow : u ^ (p - 1) = 1 := by
    have h1 : u ^ (p - 1) = ((a ^ (p - 1) : ℕ) : ZMod r) := by simp [u]
    rw [h1, hmodZ, hpow]; simp
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu, zero_pow (by omega : p - 1 ≠ 0)] at hu_pow
    exact zero_ne_one hu_pow
  have hu_flt : u ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  set k := (p - 1) / q
  have hkq : k * q = p - 1 := Nat.div_mul_cancel hqdvd
  have hu_k : u ^ k ≠ 1 := by
    intro huk
    have h1 : ((a ^ k % p : ℕ) : ZMod r) = 1 := by
      rw [← hmodZ (a ^ k)]; simpa [u] using huk
    have hsub : ((a ^ k % p + p - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a ^ k % p + p), Nat.cast_add, h1, hpZ]; simp
    have hrd1 : r ∣ a ^ k % p + p - 1 := (ZMod.natCast_eq_zero_iff _ r).mp hsub
    have hrd2 : r ∣ Nat.gcd (a ^ k % p + p - 1) p := Nat.dvd_gcd hrd1 hrp
    rw [hgcd] at hrd2
    exact hr.not_dvd_one hrd2
  have hd1 : orderOf u ∣ k * q := hkq.symm ▸ orderOf_dvd_of_pow_eq_one hu_pow
  have hnd : ¬ (orderOf u ∣ k) := fun hd => hu_k (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hqd : q ∣ orderOf u := by
    obtain ⟨m, hm⟩ := hd1
    have hqm : q ∣ orderOf u * m := ⟨k, by linarith⟩
    rcases hq.dvd_mul.mp hqm with h1 | h2
    · exact h1
    · obtain ⟨m', rfl⟩ := h2
      have : k = orderOf u * m' := by nlinarith [hq.pos]
      exact absurd ⟨m', this⟩ hnd
  have hd2 : orderOf u ∣ r - 1 := orderOf_dvd_of_pow_eq_one hu_flt
  have hqr : q ∣ r - 1 := dvd_trans hqd hd2
  have hle : q ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hqr
  omega

private def chainR4 (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR4 u v b t

private theorem chainR4_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR4 u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR4, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push Not at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

private def smallC13 : List ℕ := [54163, 58661, 63541, 68821, 74551, 80761, 87491, 94781, 102679, 111229, 120473, 130489, 141359, 153137, 165887, 179693, 194659, 210869, 228427, 247451, 268069, 290399, 314597, 340811, 369211, 399953, 433271, 469369, 508477, 550843, 596741, 646453, 700319, 758671, 821879, 890333, 964519]
private theorem smallC13_ok : smallC13.all primeB4 = true := by decide +kernel
private theorem smallC13_prime : ∀ p ∈ smallC13, p.Prime :=
  fun p hp => primeB4_sound (List.all_eq_true.1 smallC13_ok p hp)

private def lucC13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1037233, 5, 4, 3, 0, 4), (1120001, 3, 8, 0, 4, 1), (1190701, 11, 2, 5, 2, 2), (1275751, 3, 1, 6, 3, 1), (1377811, 2, 1, 9, 1, 1), (1451521, 13, 9, 4, 1, 1), (1543501, 13, 2, 2, 3, 3), (1620001, 13, 5, 4, 4, 0), (1720321, 17, 14, 1, 1, 1), (1843201, 11, 13, 2, 2, 0), (1990657, 5, 13, 5, 0, 0), (2143261, 6, 2, 7, 1, 2), (2304961, 19, 6, 1, 1, 4), (2449441, 19, 5, 7, 1, 1), (2646001, 29, 4, 3, 3, 2), (2800001, 3, 7, 0, 5, 1), (3025261, 2, 2, 2, 1, 5), (3214891, 2, 1, 8, 1, 2), (3456001, 11, 10, 3, 3, 0), (3686401, 14, 14, 2, 2, 0), (3969001, 29, 3, 4, 3, 2), (4233601, 13, 7, 3, 2, 2), (4480001, 3, 10, 0, 4, 1), (4840417, 5, 5, 2, 0, 5), (5186161, 26, 4, 3, 1, 4), (5488001, 3, 7, 0, 3, 3), (5904901, 2, 2, 10, 2, 0), (6174001, 38, 4, 2, 3, 3), (6635521, 19, 14, 4, 1, 0), (7168001, 3, 13, 0, 3, 1), (7741441, 26, 13, 3, 1, 1), (8268751, 7, 1, 3, 5, 2), (8820001, 13, 5, 2, 4, 2), (9375001, 7, 3, 1, 8, 0), (10125001, 7, 3, 4, 6, 0), (10937501, 2, 2, 0, 8, 1), (11524801, 11, 6, 1, 2, 4), (12441601, 11, 11, 5, 2, 0), (13440001, 17, 10, 1, 4, 1), (14175001, 17, 3, 4, 5, 1), (15240961, 11, 8, 5, 1, 2), (16406251, 10, 1, 1, 8, 1), (17714701, 14, 2, 11, 2, 0), (19136251, 17, 1, 7, 4, 1), (20667151, 6, 1, 10, 2, 1), (22127617, 5, 10, 2, 0, 4), (23625001, 37, 3, 3, 6, 1), (25312501, 6, 2, 4, 7, 0), (27227341, 2, 2, 4, 1, 5), (29030401, 17, 11, 4, 2, 1), (31352833, 11, 11, 7, 0, 1), (33177601, 26, 14, 4, 2, 0), (35389441, 7, 18, 3, 1, 0), (38272501, 13, 2, 7, 4, 1), (41160001, 29, 6, 1, 4, 3), (41990401, 11, 8, 8, 2, 0), (45378901, 14, 2, 3, 2, 5), (49152001, 7, 17, 1, 3, 0), (53156251, 2, 1, 5, 6, 1), (57408751, 7, 1, 8, 4, 1), (60211201, 13, 14, 1, 2, 2), (65028097, 10, 14, 4, 0, 2), (70013161, 37, 3, 6, 1, 4), (75600001, 29, 7, 3, 5, 1), (81285121, 26, 12, 4, 1, 2), (87091201, 11, 11, 5, 2, 1), (93312001, 7, 10, 6, 3, 0), (100018801, 19, 4, 6, 2, 3), (106312501, 19, 2, 5, 6, 1), (114817501, 2, 2, 8, 4, 1), (124031251, 2, 1, 4, 6, 2), (133923133, 2, 2, 14, 0, 1), (144060001, 11, 5, 1, 4, 4), (151263001, 23, 3, 2, 3, 5), (162000001, 23, 7, 4, 6, 0), (172872001, 23, 6, 2, 3, 4), (186701761, 23, 6, 5, 1, 4), (201600001, 13, 10, 2, 5, 1), (217728001, 11, 10, 5, 3, 1), (233377201, 17, 4, 5, 2, 4), (248005801, 23, 3, 11, 2, 1), (265781251, 2, 1, 5, 7, 1), (287043751, 3, 1, 8, 5, 1), (307200001, 7, 15, 1, 5, 0), (331776001, 11, 15, 4, 3, 0), (355622401, 22, 9, 4, 2, 3), (384160001, 3, 8, 0, 4, 4), (414720001, 26, 13, 4, 4, 0), (444528001, 39, 7, 4, 3, 3), (478296901, 2, 2, 14, 2, 0), (516678751, 6, 1, 10, 4, 1), (551250001, 29, 4, 2, 7, 2), (595350001, 23, 4, 5, 5, 2), (637875001, 41, 3, 6, 6, 1), (680683501, 6, 2, 4, 3, 5), (735000001, 22, 6, 1, 7, 2), (786432001, 7, 21, 1, 3, 0), (833490001, 19, 4, 5, 4, 3), (889426441, 22, 3, 3, 1, 7), (956593801, 13, 3, 14, 2, 0), (1033593751, 7, 1, 3, 8, 2), (1116026101, 2, 2, 13, 2, 1), (1205583751, 3, 1, 9, 4, 2), (1290240001, 11, 15, 2, 4, 1), (1394039809, 11, 10, 4, 0, 5), (1504935937, 10, 15, 8, 0, 1), (1614144281, 3, 3, 0, 1, 9), (1736437501, 2, 2, 4, 6, 3), (1843200001, 13, 16, 2, 5, 0), (1975680001, 17, 10, 2, 4, 3), (2113929217, 5, 25, 2, 0, 1), (2258860801, 52, 8, 1, 2, 6), (2441406251, 2, 1, 0, 13, 0), (2633637889, 37, 13, 8, 0, 2), (2835000001, 13, 6, 4, 7, 1), (3010560001, 26, 15, 1, 4, 2), (3241350001, 13, 4, 3, 5, 4), (3485099521, 13, 9, 4, 1, 5), (3735591049, 13, 3, 4, 0, 8), (4046192641, 17, 18, 2, 1, 3), (4315938817, 5, 22, 1, 0, 3), (4646799361, 11, 11, 3, 1, 5), (4941258001, 17, 4, 1, 3, 7), (5336558641, 11, 4, 4, 1, 7), (5780275201, 11, 19, 2, 2, 2), (6249746161, 22, 4, 13, 1, 2), (6688604161, 13, 18, 6, 1, 1), (7225344001, 17, 17, 2, 3, 2), (7718950891, 3, 1, 8, 1, 6), (8332994881, 19, 6, 12, 1, 2), (9000000001, 13, 9, 2, 9, 0), (9721827361, 17, 5, 11, 1, 3), (10485760001, 3, 24, 0, 4, 0), (11202105601, 17, 8, 6, 2, 4), (12055837501, 2, 2, 9, 5, 2), (13023281251, 3, 1, 5, 7, 3), (14092861441, 19, 27, 1, 1, 1), (15173222401, 19, 16, 3, 2, 3), (16384000001, 3, 20, 0, 6, 0), (17718750001, 22, 4, 4, 9, 1), (18984375001, 13, 3, 5, 10, 0), (20503125001, 11, 3, 8, 8, 0), (21946982401, 37, 13, 7, 2, 2), (23702740993, 5, 13, 10, 0, 2), (25525631251, 3, 1, 5, 5, 5), (27567681751, 3, 1, 8, 3, 5), (29760696001, 19, 6, 12, 3, 1), (32156250001, 29, 4, 1, 9, 3), (34681651201, 11, 20, 3, 2, 2), (37507050001, 26, 4, 7, 5, 3), (40478785537, 15, 14, 1, 0, 7), (43758225001, 19, 3, 6, 5, 4), (47250000001, 22, 7, 3, 9, 1), (50176000001, 11, 16, 0, 6, 2), (54190080001, 23, 16, 3, 4, 2), (58525286401, 11, 16, 6, 2, 2), (62511750001, 11, 4, 6, 6, 3), (67528125001, 22, 3, 2, 8, 4), (72831467521, 13, 19, 4, 1, 3), (78400000001, 3, 12, 0, 8, 2), (84652646401, 17, 13, 10, 2, 1), (91521980677, 5, 2, 4, 0, 10), (98802571393, 10, 7, 8, 0, 6), (106332486751, 3, 1, 11, 3, 4), (114817500001, 43, 5, 8, 7, 1), (124031250001, 17, 4, 4, 9, 2), (132890625001, 19, 3, 5, 10, 1), (143521875001, 17, 3, 8, 8, 1), (154968195601, 11, 4, 18, 2, 0), (166767457501, 2, 2, 4, 4, 7), (180592312321, 17, 18, 9, 1, 1), (195259926457, 5, 3, 20, 0, 1), (210691031041, 19, 17, 8, 1, 2), (226492416001, 7, 26, 3, 3, 0), (245046060001, 11, 5, 6, 4, 5), (264241152001, 11, 25, 2, 3, 1), (285380444161, 17, 25, 5, 1, 1), (306307575001, 11, 3, 6, 5, 5), (330439065601, 11, 18, 1, 2, 5), (355918813741, 2, 2, 2, 1, 11), (384072192001, 17, 12, 7, 3, 3), (413515226251, 2, 1, 9, 4, 5), (447897600001, 7, 16, 7, 5, 0), (482123275201, 19, 6, 16, 2, 1), (517912657921, 11, 25, 2, 1, 3), (560105280001, 26, 9, 6, 4, 4), (602929687501, 13, 2, 2, 11, 3), (648121824001, 26, 8, 10, 3, 3), (697675781251, 3, 1, 6, 10, 2), (752781496321, 23, 12, 7, 1, 5), (810337500001, 11, 5, 3, 8, 4), (871696100251, 2, 1, 20, 3, 0), (941368944097, 11, 5, 6, 0, 9), (1019640545281, 11, 20, 4, 1, 4), (1097349120001, 31, 14, 7, 4, 2), (1185901920001, 13, 8, 2, 4, 7)]
set_option maxRecDepth 200000 in
private theorem lucC13_ok : lucC13.all (fun t => lucOK4 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel
private theorem lucC13_prime : ∀ p ∈ lucC13.map (·.1), p.Prime := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact lucOK4_sound (List.all_eq_true.1 lucC13_ok t ht)

private def chain13 : List ℕ := smallC13 ++ lucC13.map (·.1)
private theorem chain13_prime : ∀ p ∈ chain13, p.Prime := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact smallC13_prime p h
  · exact lucC13_prime p h
set_option maxRecDepth 100000 in
private theorem chain13_chain : chainR4 13 12 50000 chain13 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chain13_last : 1185901920001 ∈ chain13 := by decide +kernel

private theorem nagura13_mid (N : ℕ) (h1 : 50000 ≤ N) (h2 : N < 1099511627776) :
    ∃ p, p.Prime ∧ N < p ∧ 12 * p ≤ 13 * N :=
  chainR4_cover 13 12 chain13 50000 chain13_prime chain13_chain N h1 ⟨1185901920001, chain13_last, by omega⟩

private theorem nagura13_large (N : ℕ) (hN : 1099511627776 ≤ N) :
    ∃ p, p.Prime ∧ N < p ∧ 12 * p ≤ 13 * N := by
  by_contra hcon
  push Not at hcon
  set M := 13 * N / 12 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    E699N3.theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_eq_S4] at h1 h2
  have hLM := LB_L2 M
  have hUN := UB_U2 N
  have hN0 : (1099511627776 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (1048576 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMge : (13 * N - 11 : ℝ) / 12 ≤ M := by
    have : 13 * N ≤ 12 * M + 11 := by omega
    have : (13 : ℝ) * N ≤ 12 * M + 11 := by exact_mod_cast this
    linarith
  have hMle : (M : ℝ) ≤ 13 / 12 * N := by
    have : 12 * M ≤ 13 * N := by omega
    have : (12 : ℝ) * M ≤ 13 * N := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((10409 : ℝ) / 10000) * s :=
    E699N3.sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := E699N3.log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 1048576 = 20 * Real.log 2 := by
    rw [show (1048576 : ℝ) = 2 ^ 20 by norm_num, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ Real.log 1048576 + (s / 1048576 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 1048576 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 27 + s / 524288 := by
    linarith [E699N3.log2_hi']
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((10409 : ℝ) / 10000) * s) * (27 + s / 524288) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hsqM0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  have hSN : S4 N ≤ (1037610 : ℝ) / 1000000 * s ^ 2 + 1501 * s := by rw [← hsN]; exact hUN
  have hSM : (960234 : ℝ) / 1000000 * M - 736 * ((10409 : ℝ) / 10000 * s) ≤ S4 M := by nlinarith
  have hkey : S4 M ≤ S4 N + 2 * ((((10409 : ℝ) / 10000) * s) * (27 + s / 524288)) := by
    have : Chebyshev.theta (M : ℝ) = Chebyshev.theta (N : ℝ) := hth
    linarith
  have hMs : (13 * s ^ 2 - 11 : ℝ) / 12 ≤ M := by rw [← hsN]; exact hMge
  have hss : 1048576 * s ≤ s * s := by nlinarith
  nlinarith

private theorem nagura13 (N : ℕ) (hN : 50000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 12 * p ≤ 13 * N := by
  by_cases h : N < 1099511627776
  · exact nagura13_mid N hN h
  · exact nagura13_large N (by omega)

/- ## 5. Tail `i ≥ 12000` and `n > 13 * i` (with `3 * i < j ≤ 4 * i`) -/

private theorem log512_le : Real.log 512 ≤ 6.23833 := by
  have h : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699N3.log2_hi']

private theorem log16384_le : Real.log 16384 ≤ 9.7041 := by
  have h : Real.log 16384 = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699N3.log2_hi']

private theorem log_ratio13_ge : 1.26851 ≤ Real.log (32 / 9) := by
  have h : Real.log (32 / 9 : ℝ) = 5 * Real.log 2 - 2 * Real.log 3 := by
    rw [show (32 / 9 : ℝ) = 2 ^ 5 / 3 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699N3.log2_lo', E699N3.log3_hi]

private theorem tail_base13 (I : ℝ) (hI : 12000 ≤ I) :
    (4 / 7) * (Real.sqrt (13 * I) + 1) * Real.log (Real.sqrt (13 * I)) +
      5 * (Real.log I + 1) ^ 2 + (1105552 / 1000000) * I <
      I * Real.log ((25 * I + 1) / (7 * I + 1)) := by
  set r := Real.sqrt (13 * I) with hrdef
  have hr2 : r ^ 2 = 13 * I := Real.sq_sqrt (by linarith)
  have hr : 394 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrat : Real.log (32 / 9) ≤ Real.log ((25 * I + 1) / (7 * I + 1)) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hq := log_ratio13_ge
  have hlr := E699B3.log_le_lin r 512 (by linarith) (by norm_num)
  have h512 := log512_le
  have hlogr : Real.log r ≤ 5.23833 + r / 512 := by linarith
  have hI0 : 0 < I := by linarith
  have hlogI : Real.log I = 2 * Real.log r - Real.log 13 := by
    have : I = r ^ 2 / 13 := by rw [hr2]; ring
    rw [this, Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have h13 := log13_lo
  have hlI0 : 0 ≤ Real.log I + 1 := by have := Real.log_nonneg (show (1 : ℝ) ≤ I by linarith); linarith
  have hsq : (Real.log I + 1) ^ 2 ≤ (8.91172 + r / 256) ^ 2 := by
    apply pow_le_pow_left₀ hlI0
    rw [hlogI]; linarith
  have step1 : (4 / 7) * (r + 1) * Real.log r ≤ (4 / 7) * (r + 1) * (5.23833 + r / 512) := by
    apply mul_le_mul_of_nonneg_left hlogr; positivity
  have step3 : I * 1.26851 ≤ I * Real.log ((25 * I + 1) / (7 * I + 1)) := by
    apply mul_le_mul_of_nonneg_left (by linarith) hI0.le
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 hr) (show (0 : ℝ) ≤ r by linarith)]

private theorem tail_slope13 (I t t0 : ℝ) (hI : 12000 ≤ I) (ht : 0 < t) (ht0 : 394 ≤ t0)
    (h10 : t ^ 10 ≤ (4 * I) ^ 7) : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤ I / t := by
  have ht0' : 1 / t0 ≤ 1 / 394 := one_div_le_one_div_of_le (by norm_num) ht0
  set w := I / t with hw
  have hw0 : 0 < w := by positivity
  have hIw : I = w * t := by rw [hw]; field_simp
  have ht3 : t ^ 3 ≤ 16384 * w ^ 7 := by
    have : t ^ 7 * t ^ 3 ≤ t ^ 7 * (16384 * w ^ 7) := by
      calc t ^ 7 * t ^ 3 = t ^ 10 := by ring
        _ ≤ (4 * I) ^ 7 := h10
        _ = t ^ 7 * (16384 * w ^ 7) := by rw [hIw]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw6 : 6 ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw10 : w ^ 10 < 6 ^ 10 := pow_lt_pow_left₀ hlt hw0.le (by norm_num)
    have : I ^ 3 ≤ 16384 * w ^ 10 := by
      have : t ^ 10 * I ^ 3 ≤ t ^ 10 * (16384 * w ^ 10) := by
        calc t ^ 10 * I ^ 3 ≤ (4 * I) ^ 7 * I ^ 3 := by
              apply mul_le_mul_of_nonneg_right h10; positivity
          _ = 16384 * I ^ 10 := by ring
          _ = t ^ 10 * (16384 * w ^ 10) := by rw [hIw]; ring
      exact le_of_mul_le_mul_left this (by positivity)
    have hI3 : (12000 : ℝ) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by norm_num) hI 3
    norm_num at hw10 hI3
    linarith
  have hlogt : 3 * Real.log t ≤ Real.log 16384 + 7 * Real.log w := by
    have h := Real.log_le_log (by positivity) ht3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hlw : Real.log w ≤ w / 2.718 := by
    have h := E699B3.log_le_lin w (Real.exp 1) hw0 (Real.exp_pos 1)
    rw [Real.log_exp] at h
    have he : (2.718 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have : w / Real.exp 1 ≤ w / 2.718 := div_le_div_of_nonneg_left hw0.le (by norm_num) he
    linarith
  have h16384 := log16384_le
  have hlt : Real.log t ≤ (9.7041 + 7 * (w / 2.718)) / 3 := by linarith
  have hfin : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤
      (4 / 7) * ((9.7041 + 7 * (w / 2.718)) / 3 + 1 + 1 / 394) := by linarith
  have : (4 / 7) * ((9.7041 + 7 * (w / 2.718)) / 3 + 1 + 1 / 394) ≤ w := by
    norm_num; linarith
  linarith

private theorem tail_incr13 (I t t0 : ℝ) (hI : 1 ≤ I) (ht0 : 0 < t0) (htt : t0 ≤ t) (ht02 : t0 ^ 2 = 13 * I) :
    I * ((t - t0) / t) ≤ I * Real.log ((2 * t ^ 2 + 1 - I) / (25 * I + 1)) := by
  have ht : 0 < t := lt_of_lt_of_le ht0 htt
  have hden : 0 < 2 * t ^ 2 + 1 - I := by nlinarith
  have hpos : 0 < (2 * t ^ 2 + 1 - I) / (25 * I + 1) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [inv_div] at hlog
  have key : (t - t0) / t ≤ 1 - (25 * I + 1) / (2 * t ^ 2 + 1 - I) := by
    rw [show 1 - (25 * I + 1) / (2 * t ^ 2 + 1 - I) = (2 * t ^ 2 - 26 * I) / (2 * t ^ 2 + 1 - I) by
      field_simp; ring]
    rw [div_le_div_iff₀ ht hden]
    have h1 : 0 ≤ t - t0 := by linarith
    have h2 : 2 * t ^ 2 - 26 * I = 2 * (t - t0) * (t + t0) := by nlinarith
    rw [h2]
    have h3 : 2 * t ^ 2 + 1 - I ≤ 2 * t * (t + t0) := by nlinarith
    nlinarith
  exact mul_le_mul_of_nonneg_left (le_trans key hlog) (by linarith)

private theorem key_real13 (I x S Lp : ℝ) (hI : 12000 ≤ I) (hx : 13 * I < x) (h5 : x ^ 5 ≤ (4 * I) ^ 7)
    (_hS0 : 0 ≤ S) (hS : S ≤ 2 * (Real.sqrt x + 1) / 7)
    (hLp : Lp ≤ (1105552 / 1000000) * I + 5 * (Real.log I + 1) ^ 2) :
    Lp + S * Real.log x + I * Real.log (7 * I + 1) < I * Real.log (2 * x + 1 - I) := by
  set t := Real.sqrt x with htdef
  set t0 := Real.sqrt (13 * I) with ht0def
  have htx : t ^ 2 = x := Real.sq_sqrt (by linarith)
  have ht02 : t0 ^ 2 = 13 * I := Real.sq_sqrt (by linarith)
  have ht0 : 394 ≤ t0 := Real.le_sqrt_of_sq_le (by nlinarith)
  have htt : t0 < t := Real.sqrt_lt_sqrt (by linarith) hx
  have ht : 0 < t := by linarith
  have h10 : t ^ 10 ≤ (4 * I) ^ 7 := by rw [show t ^ 10 = (t ^ 2) ^ 5 by ring, htx]; exact h5
  have hlogx : Real.log x = 2 * Real.log t := by rw [← htx, Real.log_pow]; push_cast; ring
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hSlog : S * Real.log x ≤ (4 / 7) * (t + 1) * Real.log t := by
    rw [hlogx]
    have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * Real.log t by linarith)
    nlinarith
  have hbase := tail_base13 I hI
  rw [← ht0def] at hbase
  have hinc := tail_incr13 I t t0 (by linarith) (by linarith) htt.le ht02
  have hslope := tail_slope13 I t t0 hI ht ht0 h10
  have hrhs := E699B3.tail_rhs t t0 (by linarith) htt.le
  have hA : Real.log (2 * x + 1 - I) = Real.log (7 * I + 1) +
      Real.log ((25 * I + 1) / (7 * I + 1)) + Real.log ((2 * t ^ 2 + 1 - I) / (25 * I + 1)) := by
    rw [htx, Real.log_div (by positivity) (by positivity), Real.log_div (by nlinarith) (by positivity)]
    ring
  rw [hA]
  have hmul : (t - t0) * ((4 / 7) * (Real.log t + 1 + 1 / t0)) ≤ (t - t0) * (I / t) :=
    mul_le_mul_of_nonneg_left hslope (by linarith)
  have hIt : I * ((t - t0) / t) = (t - t0) * (I / t) := by ring
  nlinarith

private theorem tail4 (n i j : ℕ) (hi : 12000 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hc : j ≤ 4 * i)
    (hn : 13 * i < n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  obtain ⟨c, _, hcpi, hpow⟩ := E699B3.counting (by omega) hij hjn hcon
  have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 (by omega))
  have hn0 : 0 < n := by omega
  have h57 := E699B3.seven_bound hn0 (by omega) h7c hpow
  have hj7 : j ^ 7 ≤ (4 * i) ^ 7 := Nat.pow_le_pow_left hc 7
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hgcap := E699B3.gcd_cap4 hij hjn' hcon
  set s := (Nat.primesBelow (Nat.sqrt n + 1)).card with hsdef
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hsq : 394 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs7 : 7 * s ≤ 2 * (Nat.sqrt n + 1) := by
    rw [hsdef, Nat.primesBelow_card_eq_primeCounting']
    exact E699B3.prime_bound27' (by omega)
  have hCj : 0 < j.choose i := Nat.choose_pos hij.le
  have hCn : 0 < n.choose i := Nat.choose_pos (by omega)
  have hA : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hCn) hCj) (E699B3.choose_dvd_gcd_mul hij.le)
  have hmid := E699B3.midpoint_choose (by omega : 0 < i) hij.le hjn'
  have h2j : 2 * j + 1 - i ≤ 7 * i + 1 := by omega
  have hkey : (2 * n + 1 - i) ^ i ≤ primorial i * n ^ s * (7 * i + 1) ^ i := by
    have h1 : j.choose i * (2 * n + 1 - i) ^ i ≤ j.choose i * (g * (2 * j + 1 - i) ^ i) := by
      calc j.choose i * (2 * n + 1 - i) ^ i ≤ n.choose i * (2 * j + 1 - i) ^ i := hmid
        _ ≤ (g * j.choose i) * (2 * j + 1 - i) ^ i := Nat.mul_le_mul_right _ hA
        _ = j.choose i * (g * (2 * j + 1 - i) ^ i) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hCj
    calc (2 * n + 1 - i) ^ i ≤ g * (2 * j + 1 - i) ^ i := h2
      _ ≤ (primorial i * n ^ s) * (7 * i + 1) ^ i :=
          Nat.mul_le_mul hgcap (Nat.pow_le_pow_left h2j i)
  have hR : ((2 * n + 1 - i : ℕ) : ℝ) ^ i ≤ (primorial i : ℝ) * (n : ℝ) ^ s * ((7 * i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast hkey
  have hcast : ((2 * n + 1 - i : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hR
  push_cast at hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 - i := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  have hprim : (0 : ℝ) < (primorial i : ℝ) := by exact_mod_cast primorial_pos i
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hiR : (12000 : ℝ) ≤ i := by exact_mod_cast hi
  have hxR : 13 * (i : ℝ) < n := by exact_mod_cast hn
  have h5R : (n : ℝ) ^ 5 ≤ (4 * (i : ℝ)) ^ 7 := by exact_mod_cast le_trans h57 hj7
  have hS : (s : ℝ) ≤ 2 * (Real.sqrt n + 1) / 7 := by
    have h1 : (7 : ℝ) * s ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast hs7
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have := key_real13 i n s _ hiR hxR h5R (Nat.cast_nonneg _) hS (E699N3.log_primorial_le i)
  linarith

/- ## 6. Finite regime `1 ≤ i < 12000`, `3 * i < j ≤ 4 * i` -/

private def carryB4 (n k p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, pe => decide (n % pe < k % pe) || carryB4 n k p f (pe * p)

private theorem carryB4_sound {n k p : ℕ} : ∀ (f e : ℕ), 0 < e → carryB4 n k p f (p ^ e) = true →
    ∃ e', 0 < e' ∧ n % p ^ e' < k % p ^ e'
  | 0, _, _, h => by simp [carryB4] at h
  | f + 1, e, he, h => by
    simp only [carryB4, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨e, he, h⟩
    · rw [← pow_succ] at h
      exact carryB4_sound f (e + 1) (by omega) h

private def witnessB4 (L : List ℕ) (n i j : ℕ) : Bool :=
  L.any fun p => decide (i ≤ p) && carryB4 n i p 14 (p ^ 1) && carryB4 n j p 14 (p ^ 1)

private theorem witnessB4_sound {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) {n i j : ℕ} (hin : i ≤ n)
    (hjn : j ≤ n) (h : witnessB4 L n i j = true) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  simp only [witnessB4, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ⟨hip, hci⟩, hcj⟩ := h
  obtain ⟨a, ha, ha'⟩ := carryB4_sound 14 1 one_pos hci
  obtain ⟨b, hb, hb'⟩ := carryB4_sound 14 1 one_pos hcj
  exact ⟨p, hL p hp, hip, Nat.dvd_gcd (E699B3.dvd_choose_of_digit (hL p hp) hin ha ha')
    (E699B3.dvd_choose_of_digit (hL p hp) hjn hb hb')⟩

private def pairsAll4 (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | a :: b :: rest => P a b && pairsAll4 P (b :: rest)
  | _ => true

private theorem cover4 (P : ℕ → ℕ → Bool) (n : ℕ) : ∀ (L : List ℕ) (a : ℕ), pairsAll4 P (a :: L) = true →
    a ≤ n → (∃ b ∈ L, n < b) → ∃ a' ∈ a :: L, ∃ b, a' ≤ n ∧ n < b ∧ P a' b = true
  | [], _, _, _, ⟨b, hb, _⟩ => by simp at hb
  | b :: rest, a, h, han, hex => by
    simp only [pairsAll4, Bool.and_eq_true] at h
    by_cases hnb : n < b
    · exact ⟨a, by simp, b, han, hnb, h.1⟩
    · have hex' : ∃ c ∈ rest, n < c := by
        obtain ⟨c, hc, hnc⟩ := hex
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact ⟨c, hc, hnc⟩
      obtain ⟨a', ha', b', h1, h2, h3⟩ := cover4 P n rest b h.2 (by omega) hex'
      exact ⟨a', List.mem_cons_of_mem _ ha', b', h1, h2, h3⟩

private def gapOK4 (a b : ℕ) : Bool :=
  decide (b - a - 1 ≤ 36) ||
  (decide (a ≤ 41362) && decide (64 * (b - a - 1) ^ 3 < a ^ 2) &&
    (decide (b - a - 1 < 300) || decide (16384 * (b - a - 1) ^ 7 < a ^ 5))) ||
  (decide (41362 < a) && decide (16384 * (b - a - 1) ^ 7 < a ^ 5))

private def pcT4 : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11]
set_option maxRecDepth 100000 in
private theorem pcT4_ok : ∀ i < 37, pcT4.getD i 0 = Nat.primeCounting' i := by decide +kernel

set_option maxRecDepth 100000 in
private theorem small_n_le_1625 : ∀ i ∈ List.range' 1 36, (4 * i) ^ i < 1626 ^ (i - pcT4.getD i 0) := by
  decide +kernel

private def W61 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
private theorem W61_prime : ∀ p ∈ W61, p.Prime := by
  simp only [W61, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def tableOK4 (a b : ℕ) : Bool :=
  decide (1625 < a) || (List.range (b - a)).all fun d => (List.range (min (d + 1) 37)).all fun i =>
    (List.range' (3 * i + 1) i).all fun j =>
      !(decide (1 ≤ i) && decide (j ≤ (a + d) / 2) &&
        decide (a + d ≤ j ^ 2) && decide ((a + d) ^ (i - pcT4.getD i 0) ≤ j ^ i)) ||
        witnessB4 W61 (a + d) i j

private theorem tableOK4_sound {a b n i j : ℕ} (h : tableOK4 a b = true) (han : a ≤ n)
    (hnb : n < b) (hi : 1 ≤ i) (hi36 : i ≤ 36) (ha : a ≤ 1625) (hia : a + i ≤ n)
    (hj3 : 3 * i < j) (hj4 : j ≤ 4 * i) (hjn : j ≤ n / 2) (hsq : n ≤ j ^ 2)
    (hpc : n ^ (i - Nat.primeCounting' i) ≤ j ^ i) : witnessB4 W61 n i j = true := by
  simp only [tableOK4, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_range'_1] at h
  rcases h with h | h
  · omega
  have := h (n - a) (by omega) i (by omega) j (by omega)
  rw [show a + (n - a) = n by omega, pcT4_ok i (by omega)] at this
  simpa [hi, hjn, hsq, hpc] using this

private def SD0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]
private theorem SD0_ok : SD0.all primeB4 = true := by decide +kernel
private theorem SD0_prime : ∀ p ∈ SD0, p.Prime := fun p hp => primeB4_sound (List.all_eq_true.1 SD0_ok p hp)
private def SD1 : List ℕ := [557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229]
private theorem SD1_ok : SD1.all primeB4 = true := by decide +kernel
private theorem SD1_prime : ∀ p ∈ SD1, p.Prime := fun p hp => primeB4_sound (List.all_eq_true.1 SD1_ok p hp)
private def SD2 : List ℕ := [1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1861, 1889, 1913, 1951, 1987, 2027, 2063, 2099, 2137, 2179, 2221, 2251, 2293, 2333, 2377, 2417, 2459, 2503, 2549, 2593, 2633, 2677, 2719, 2767, 2803, 2851, 2897, 2939, 2971, 3023, 3067, 3119, 3169, 3221, 3271, 3323]
private theorem SD2_ok : SD2.all primeB4 = true := by decide +kernel
private theorem SD2_prime : ∀ p ∈ SD2, p.Prime := fun p hp => primeB4_sound (List.all_eq_true.1 SD2_ok p hp)
private def SD3 : List ℕ := [3373, 3413, 3469, 3527, 3583, 3637, 3697, 3739, 3797, 3853, 3911, 3967, 4027, 4091, 4153, 4217, 4283, 4349, 4409, 4463, 4523, 4591, 4657, 4723, 4793, 4861, 4933, 5003, 5077, 5147, 5209, 5281, 5351, 5419, 5483, 5557, 5623, 5701, 5779, 5857, 5939, 6011, 6091, 6173, 6257, 6337, 6421, 6491, 6577, 6661, 6737, 6827, 6917, 7001, 7079, 7159, 7247, 7333, 7417, 7507, 7603, 7699, 7793, 7883, 7963, 8059, 8147, 8243, 8329, 8431, 8527, 8629, 8731, 8837, 8941, 9049, 9157, 9257, 9349, 9439, 9551, 9661, 9769, 9883, 9973, 10079, 10193, 10303, 10399, 10513, 10631, 10739, 10861, 10979, 11093, 11213, 11329, 11447, 11551, 11677]
private theorem SD3_ok : SD3.all primeB4 = true := by decide +kernel
private theorem SD3_prime : ∀ p ∈ SD3, p.Prime := fun p hp => primeB4_sound (List.all_eq_true.1 SD3_ok p hp)
private def SD4 : List ℕ := [11801, 11927, 12049, 12163, 12289, 12421, 12553, 12689, 12823, 12959, 13093, 13229, 13367, 13499, 13633, 13763, 13907, 14051, 14197, 14341, 14489, 14633, 14783, 14929, 15077, 15227, 15377, 15527, 15683, 15823, 15973, 16127, 16273, 16433, 16573, 16729, 16889, 17053, 17209, 17359, 17519, 17683, 17851, 18013, 18181, 18353, 18523, 18691, 18859, 19037, 19213, 19391, 19571, 19753, 19927, 20107]
private theorem SD4_ok : SD4.all primeB4 = true := by decide +kernel
private theorem SD4_prime : ∀ p ∈ SD4, p.Prime := fun p hp => primeB4_sound (List.all_eq_true.1 SD4_ok p hp)

private def PD0 : List (ℕ × ℕ × ℕ) := [(20269, 563, 2), (20443, 3407, 2), (20611, 229, 2), (20789, 5197, 2), (20963, 223, 2), (21149, 311, 2), (21323, 1523, 2), (21503, 827, 2), (21683, 293, 2), (21863, 643, 2), (22039, 3673, 2), (22229, 5557, 2), (22409, 2801, 2), (22567, 3761, 2), (22741, 379, 2), (22921, 191, 2), (23117, 5779, 2), (23293, 647, 2), (23473, 163, 2), (23677, 1973, 2), (23873, 373, 2), (24077, 463, 2), (24281, 607, 2), (24469, 2039, 2), (24677, 199, 2), (24877, 691, 2), (25073, 1567, 2), (25261, 421, 2), (25471, 283, 2), (25679, 347, 2), (25889, 809, 2), (26107, 229, 2), (26309, 6577, 2), (26513, 1657, 2), (26729, 257, 2), (26953, 1123, 2), (27143, 331, 2), (27367, 4561, 2), (27583, 4597, 2), (27793, 193, 2), (27997, 2333, 2), (28219, 4703, 2), (28447, 431, 2), (28669, 2389, 2), (28879, 4813, 2), (29077, 2423, 2), (29311, 977, 2), (29531, 2953, 2), (29753, 3719, 2), (29983, 263, 2), (30197, 7549, 2), (30431, 179, 2), (30671, 3067, 2), (30911, 281, 2), (31147, 179, 2), (31387, 5231, 2), (31627, 251, 2), (31859, 937, 2), (32099, 1459, 2), (32327, 2309, 2), (32573, 479, 2), (32797, 911, 2), (33037, 2753, 2), (33247, 1847, 2), (33503, 2393, 2), (33739, 5623, 2), (33997, 2833, 2), (34259, 2447, 2), (34519, 523, 2), (34763, 191, 2), (35027, 211, 2), (35291, 3529, 2), (35543, 1367, 2), (35809, 373, 2), (36067, 6011, 2), (36319, 6053, 2), (36587, 1663, 2), (36857, 271, 2), (37123, 269, 2), (37379, 1699, 2), (37657, 523, 2), (37907, 1723, 2), (38183, 1123, 2), (38461, 641, 2), (38737, 269, 3), (39019, 929, 2), (39239, 853, 2), (39511, 439, 2), (39769, 1657, 2), (40039, 6673, 2), (40289, 1259, 2), (40577, 317, 2), (40853, 1459, 2), (41143, 6857, 2), (41399, 2957, 2), (41893, 3491, 2), (42379, 1009, 2), (42863, 739, 2), (43331, 619, 2), (43783, 7297, 2), (44293, 3691, 2), (44809, 1867, 2), (45329, 2833, 2), (45853, 3821, 2), (46381, 773, 2), (46889, 5861, 2), (47419, 1129, 2), (47939, 2179, 2), (48491, 373, 2), (49033, 227, 2), (49559, 349, 2), (50123, 1319, 2), (50671, 563, 2), (51229, 1423, 2), (51803, 439, 2), (52369, 1091, 2), (52957, 1471, 2), (53549, 1217, 2), (54139, 1289, 2), (54727, 1303, 2), (55331, 503, 2), (55927, 239, 2), (56543, 1663, 2), (57163, 1361, 2), (57737, 1031, 2), (58367, 379, 2), (58991, 347, 2), (59629, 4969, 2), (60257, 269, 2), (60887, 4349, 2), (61511, 6151, 2), (62137, 863, 2), (62773, 5231, 2), (63419, 857, 2), (64067, 311, 2), (64717, 5393, 2), (65381, 467, 2), (66037, 5503, 2), (66713, 269, 2), (67409, 383, 2), (68099, 431, 2), (68791, 2293, 2), (69493, 5791, 2), (70183, 557, 2), (70901, 709, 2), (71597, 2557, 2), (72287, 769, 2), (73019, 3319, 2), (73681, 307, 2), (74411, 1063, 2)]
set_option maxRecDepth 200000 in
private theorem PD0_ok : PD0.all (fun t => pockOK4 t.1 t.2.1 t.2.2) = true := by decide +kernel
private theorem PD0_prime : ∀ p ∈ PD0.map (·.1), p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK4_sound (List.all_eq_true.1 PD0_ok t ht)
private def PD1 : List (ℕ × ℕ × ℕ) := [(75161, 1879, 2), (75913, 3163, 2), (76679, 5477, 2), (77383, 1433, 2), (78139, 1447, 2), (78919, 1879, 2), (79699, 359, 2), (80491, 2683, 2), (81233, 5077, 2), (82031, 631, 2), (82781, 4139, 2), (83591, 643, 2), (84407, 6029, 2), (85199, 1039, 2), (85999, 1303, 2), (86813, 1973, 2), (87643, 541, 2), (88471, 983, 2), (89317, 827, 2), (90163, 5009, 2), (91019, 2677, 2), (91837, 2551, 2), (92681, 331, 2), (93559, 503, 2), (94441, 787, 2), (95327, 619, 2), (96211, 1069, 2), (97103, 1033, 2), (97987, 2333, 2), (98897, 883, 2), (99817, 4159, 2), (100703, 7193, 2), (101611, 1129, 2), (102523, 2441, 2), (103471, 3449, 2), (104399, 7457, 2), (105359, 4789, 2), (106321, 443, 2), (107269, 1277, 2), (108223, 1061, 2), (109199, 769, 2), (110183, 619, 2), (111149, 751, 2), (112153, 4673, 2), (113159, 1951, 2), (114167, 4391, 2), (115163, 811, 2), (116191, 1291, 2), (117223, 2791, 2), (118249, 379, 2), (119267, 1217, 2), (120319, 1823, 2), (121369, 389, 3), (122399, 3221, 2), (123457, 643, 2), (124541, 479, 2), (125627, 2731, 2), (126719, 3727, 2), (127817, 1229, 2), (128861, 379, 2), (129937, 2707, 2), (131059, 809, 2), (132169, 5507, 2), (133303, 1709, 2), (134437, 659, 2), (135581, 6779, 2), (136727, 499, 2), (137873, 1231, 2), (139033, 1931, 2), (140207, 6373, 2), (141359, 439, 2), (142543, 7919, 2), (143729, 691, 2), (144931, 4831, 2), (146141, 7307, 2), (147331, 1637, 2), (148537, 2063, 2), (149771, 881, 2), (151013, 1987, 2), (152231, 1171, 2), (153443, 4513, 2), (154691, 499, 2), (155921, 1949, 2), (157163, 439, 2), (158449, 3301, 2), (159737, 487, 2), (161039, 1103, 2), (162293, 3121, 2), (163601, 409, 2), (164789, 3169, 2), (166063, 2129, 2), (167393, 5231, 2), (168737, 5273, 2), (170081, 1063, 2), (171401, 857, 2), (172751, 691, 2), (174121, 1451, 2), (175499, 1867, 2), (176857, 7369, 2), (178249, 1061, 2), (179657, 1321, 2), (181063, 479, 2), (182473, 7603, 2), (183881, 4597, 2), (185303, 7127, 2), (186701, 1867, 2), (188029, 1741, 2), (189491, 2707, 2), (190909, 5303, 2), (192383, 2237, 2), (193847, 941, 2), (195343, 4651, 2), (196771, 937, 2), (198281, 4957, 2), (199783, 1009, 2), (201307, 4793, 2), (202841, 461, 2), (204359, 1327, 2), (205847, 5417, 2), (207377, 997, 2), (208933, 757, 2), (210481, 877, 2), (212057, 2039, 2), (213649, 4451, 2), (215249, 1223, 2), (216859, 769, 2), (218479, 2801, 2), (220019, 4783, 2), (221623, 859, 2), (223243, 1283, 2), (224891, 523, 2), (226547, 499, 2), (228211, 7607, 2), (229847, 2803, 2), (231529, 877, 2), (233183, 3761, 2), (234869, 827, 2), (236549, 4549, 2), (238247, 857, 2), (239929, 769, 2), (241643, 6359, 2), (243367, 863, 2), (245039, 7207, 2), (246731, 2243, 2), (248483, 503, 2), (250267, 787, 2), (252037, 7001, 2), (253823, 709, 2), (255617, 1997, 2), (257437, 7151, 2)]
set_option maxRecDepth 200000 in
private theorem PD1_ok : PD1.all (fun t => pockOK4 t.1 t.2.1 t.2.2) = true := by decide +kernel
private theorem PD1_prime : ∀ p ∈ PD1.map (·.1), p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK4_sound (List.all_eq_true.1 PD1_ok t ht)
private def PD2 : List (ℕ × ℕ × ℕ) := [(259159, 919, 2), (260999, 3527, 2), (262783, 1123, 2), (264637, 7351, 2), (266479, 1931, 2), (268297, 1597, 2), (270163, 5003, 2), (271981, 1511, 2), (273739, 1061, 2), (275641, 2297, 2), (277547, 1901, 2), (279421, 4657, 2), (281357, 2269, 2), (283289, 2083, 2), (285221, 1097, 2), (287191, 3191, 2), (289151, 5783, 2), (291107, 2467, 2), (293107, 4441, 2), (295111, 1093, 2), (297083, 1669, 2), (299017, 4153, 2), (301027, 4561, 2), (303007, 4591, 2), (305023, 1753, 2), (307033, 1163, 2), (309059, 3769, 2), (311111, 587, 2), (313163, 5051, 2), (315193, 571, 2), (317269, 1259, 2), (319357, 2957, 2), (321467, 2399, 2), (323599, 4903, 2), (325751, 1303, 2), (327917, 1123, 2), (330067, 1667, 2), (332219, 3863, 2), (334403, 2741, 2), (336577, 1753, 2), (338761, 941, 2), (340979, 1409, 2), (343199, 1699, 2), (345379, 5233, 2), (347587, 3049, 2), (349841, 4373, 2), (352073, 6287, 2), (354337, 3691, 2), (356621, 1621, 2), (358909, 2719, 2), (361223, 1009, 2), (363551, 661, 2), (365809, 7621, 2), (368153, 2707, 2), (370423, 1583, 2), (372773, 2273, 2), (375157, 613, 2), (377369, 1097, 2), (379727, 6547, 2), (382117, 4549, 2), (384509, 991, 2), (386891, 5527, 2), (389303, 3191, 2), (391757, 2647, 2), (394169, 1699, 2), (396623, 3251, 2), (399071, 5701, 2), (401551, 2677, 2), (404009, 4591, 2), (406531, 4517, 2), (409069, 1033, 2), (411617, 677, 2), (414107, 2689, 2), (416677, 2671, 2), (419189, 1361, 2), (421699, 1049, 2), (424267, 2281, 2), (426863, 4027, 2), (429487, 1523, 2), (432067, 673, 2), (434647, 2683, 2), (437293, 4049, 2), (439867, 3491, 2), (442457, 7901, 2), (445141, 2473, 2), (447791, 6397, 2), (450487, 863, 2), (453217, 4721, 2), (455863, 6907, 2), (458543, 4679, 2), (461297, 2621, 2), (464033, 853, 2), (466777, 2161, 2), (469541, 1381, 2), (472333, 5623, 2), (475141, 7919, 2), (477947, 4877, 2), (480749, 3877, 2), (483523, 6199, 2), (486377, 5527, 2), (489257, 2659, 2), (492059, 5021, 2), (494849, 1933, 2), (497719, 709, 2), (500579, 1481, 2), (503423, 6803, 2), (506281, 4219, 2), (509239, 1489, 2), (512207, 5449, 2), (515191, 1321, 2), (518191, 751, 2), (521201, 1303, 2), (524231, 7489, 2), (527273, 3877, 2), (530329, 1163, 2), (533371, 773, 2), (536447, 743, 2), (539533, 2141, 2), (542567, 4049, 2), (545651, 1559, 2), (548749, 5081, 2), (551849, 6271, 2), (554951, 1009, 2), (558121, 4651, 2), (561277, 5197, 2), (564467, 1753, 2), (567659, 3119, 2), (570839, 4679, 2), (573977, 5519, 2), (577219, 5659, 2), (580471, 1759, 2), (583651, 1297, 2), (586933, 829, 2), (590153, 1039, 2), (593399, 787, 2), (596669, 3469, 2), (599999, 2521, 2), (603191, 1231, 2), (606539, 1753, 2), (609877, 5647, 2), (613267, 2377, 2), (616547, 937, 2), (619897, 1123, 2), (623327, 977, 2), (626761, 1741, 2), (630163, 2693, 2), (633583, 3911, 2), (637003, 823, 2), (640499, 1093, 2), (644009, 1019, 2)]
set_option maxRecDepth 200000 in
private theorem PD2_ok : PD2.all (fun t => pockOK4 t.1 t.2.1 t.2.2) = true := by decide +kernel
private theorem PD2_prime : ∀ p ∈ PD2.map (·.1), p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK4_sound (List.all_eq_true.1 PD2_ok t ht)
private def PD3 : List (ℕ × ℕ × ℕ) := [(647417, 1051, 2), (650911, 1669, 2), (654421, 839, 2), (657947, 5393, 2), (661393, 1531, 2), (664793, 3613, 2), (668303, 859, 2), (671903, 4363, 2), (675457, 1759, 2), (679087, 1217, 2), (682637, 1087, 2), (686269, 1733, 2), (689891, 3631, 2), (693523, 1427, 2), (697181, 3169, 2), (700883, 3851, 2), (704579, 853, 2), (708329, 2393, 2), (711983, 1123, 2), (715739, 4021, 2), (719483, 2207, 2), (723269, 1987, 2), (727063, 2473, 2), (730901, 7309, 2), (734717, 2213, 2), (738589, 1009, 2), (742289, 2729, 2), (746167, 5407, 2), (749927, 1459, 2), (753803, 2341, 2), (757727, 1669, 2), (761623, 5519, 2), (765521, 1367, 2), (769453, 1733, 2), (773417, 1973, 2), (777433, 1117, 2), (781427, 5503, 2), (785431, 2909, 2), (789493, 5981, 2), (793547, 1327, 2), (797611, 2417, 2), (801677, 6911, 2), (805757, 4111, 2), (809839, 4999, 2), (813971, 3539, 2), (818123, 3823, 2), (822299, 1297, 2), (826453, 2087, 2), (830579, 1447, 2), (834787, 5153, 2), (839029, 2411, 2), (843137, 941, 2), (847283, 6323, 2), (851537, 7603, 2), (855821, 6113, 2), (860117, 2129, 2), (864449, 1039, 2), (868787, 1289, 2), (873049, 3307, 2), (877423, 1607, 2), (881813, 2477, 2), (885991, 4219, 2), (890377, 1613, 2), (894811, 4261, 2), (899221, 2141, 2), (903691, 3347, 2), (908179, 6581, 2), (912649, 3457, 2), (917141, 6551, 2), (921629, 2039, 2), (926111, 2503, 2), (930637, 1231, 2), (935189, 2069, 2), (939773, 2281, 2), (944261, 1523, 2), (948749, 2099, 2), (953347, 5479, 2), (958007, 1669, 2), (962627, 2371, 2), (967321, 2687, 2), (972029, 5927, 2), (976699, 6029, 2), (981443, 6373, 2), (986137, 2417, 2), (990887, 1657, 2), (995669, 2999, 2), (1000457, 1583, 2), (1005229, 3989, 2), (1010003, 3797, 2), (1014779, 5701, 2), (1019647, 1531, 2), (1024477, 1447, 2), (1029361, 4289, 2), (1034221, 1567, 2), (1039111, 1823, 2), (1044019, 1871, 2), (1048991, 5521, 2), (1053817, 2311, 2), (1058821, 2521, 2), (1063849, 2333, 2), (1068877, 3299, 2), (1073773, 4261, 2), (1078849, 1873, 2), (1083913, 2377, 2), (1088827, 2039, 2), (1093927, 7927, 2), (1099057, 3271, 2), (1104041, 3943, 2), (1109197, 2801, 2), (1114361, 2143, 2), (1119527, 4273, 2), (1124687, 1741, 2), (1129897, 5231, 2), (1135133, 1741, 2), (1140389, 2081, 2), (1145659, 2417, 2), (1150973, 4877, 2), (1156271, 2689, 2), (1161553, 3457, 2), (1166861, 1423, 2), (1172107, 5009, 2), (1177223, 2593, 2), (1182509, 2927, 2), (1187947, 7333, 2), (1193303, 4931, 2), (1198621, 6659, 2), (1204037, 1249, 2), (1209491, 1531, 2), (1214981, 4673, 2), (1220393, 1931, 2), (1225949, 6521, 2), (1231481, 1811, 2), (1237051, 2749, 2), (1242643, 2917, 2), (1248101, 1783, 2), (1253737, 1583, 2), (1259371, 1999, 2), (1265063, 2251, 2), (1270757, 1181, 2), (1276481, 3989, 2), (1282201, 2137, 2), (1287917, 6571, 2), (1293619, 1447, 2), (1299377, 6247, 2), (1305163, 2339, 2), (1310899, 5081, 2), (1316729, 3359, 2), (1322599, 1609, 2), (1328477, 4957, 2), (1334371, 2341, 2)]
set_option maxRecDepth 200000 in
private theorem PD3_ok : PD3.all (fun t => pockOK4 t.1 t.2.1 t.2.2) = true := by decide +kernel
private theorem PD3_prime : ∀ p ∈ PD3.map (·.1), p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK4_sound (List.all_eq_true.1 PD3_ok t ht)
private def PD4 : List (ℕ × ℕ × ℕ) := [(1340243, 1399, 2), (1346159, 1423, 2), (1351979, 6563, 2), (1357787, 1693, 2), (1363781, 6199, 2), (1369793, 1259, 2), (1375819, 7907, 2), (1381637, 3881, 2), (1387601, 3469, 2), (1393687, 1229, 2), (1399777, 2083, 2), (1405879, 4421, 2), (1412017, 1279, 2), (1418147, 1901, 2), (1424323, 1493, 2), (1430441, 3251, 2), (1436537, 2273, 2), (1442669, 6113, 2), (1448873, 2969, 2), (1455119, 4519, 2), (1461419, 2221, 2), (1467703, 1217, 2), (1474049, 2879, 2), (1480417, 2203, 2), (1486787, 6247, 2), (1493027, 5449, 2), (1499359, 1231, 2), (1505797, 4327, 2), (1512241, 6301, 2), (1518709, 6661, 2), (1525163, 2753, 2), (1531681, 3191, 2), (1538101, 1709, 2), (1544663, 5807, 2), (1551133, 3917, 2), (1557667, 7867, 2), (1564243, 4919, 2), (1570837, 1657, 2), (1577377, 5477, 2), (1583929, 7333, 2), (1590551, 2447, 2), (1597259, 2671, 2), (1603957, 1831, 2), (1610659, 4261, 2), (1617437, 1439, 2), (1624223, 3019, 2), (1631027, 5867, 2), (1637777, 2089, 2), (1644637, 2797, 2), (1651457, 6451, 2), (1658203, 3037, 2), (1665121, 3469, 2), (1671463, 2381, 2), (1678381, 2543, 2), (1685209, 1433, 2), (1692149, 3331, 2), (1699073, 6637, 2), (1706113, 1481, 2), (1713181, 4079, 2), (1720231, 3373, 2), (1727339, 1759, 2), (1734431, 7541, 2), (1741573, 6911, 2), (1748723, 2707, 2), (1755773, 4027, 2), (1762933, 1373, 2), (1770143, 4733, 2), (1777169, 3583, 2), (1784441, 6373, 2), (1791737, 7723, 2), (1799011, 2221, 2), (1806341, 2441, 2), (1813627, 5303, 2), (1820783, 2377, 2), (1828121, 6529, 2), (1835501, 3671, 2), (1842901, 6143, 2), (1850279, 2441, 2), (1857701, 1429, 2), (1865119, 2269, 2), (1872589, 5381, 2), (1879939, 1471, 2), (1887511, 3701, 2), (1895057, 1427, 2), (1902617, 2309, 2), (1910257, 2341, 2), (1917793, 6659, 2), (1925459, 3037, 2), (1933133, 2129, 2), (1940821, 4621, 2), (1948517, 6673, 2), (1956239, 5857, 2), (1963981, 3637, 2), (1971647, 4231, 2), (1979387, 3943, 2), (1987217, 1613, 2), (1994989, 2003, 2), (2002799, 4933, 2), (2010727, 6571, 2), (2018581, 1979, 2), (2026537, 4967, 2), (2034521, 2677, 2), (2042483, 4621, 2), (2050511, 2663, 2), (2058559, 3331, 2), (2066587, 2281, 2), (2074643, 5431, 2), (2082739, 2917, 2), (2090791, 1787, 2), (2098711, 2591, 2), (2106901, 2341, 2), (2115101, 1627, 2), (2123237, 1889, 2), (2131483, 3449, 2), (2139743, 5119, 2), (2148049, 2131, 2), (2156359, 6781, 2), (2164609, 1879, 2), (2172949, 7873, 2), (2181331, 2693, 2), (2189743, 2239, 2), (2198191, 1559, 2), (2206649, 2731, 2), (2215133, 5483, 2), (2223623, 5821, 2), (2232161, 1993, 2), (2240531, 3673, 2), (2249113, 3023, 2), (2257693, 4003, 2), (2266283, 2593, 2), (2274913, 2633, 2), (2283227, 1549, 2), (2291827, 7207, 2), (2300497, 4357, 2), (2309231, 2999, 2), (2317919, 2689, 2), (2326669, 4729, 2), (2335183, 4373, 2), (2343967, 1621, 2), (2352781, 4357, 2), (2361461, 1663, 2), (2370377, 1637, 2), (2379241, 2203, 2), (2388187, 6983, 2), (2397113, 2011, 2), (2405813, 4327, 2), (2414791, 3833, 2), (2423569, 7213, 2), (2432609, 4001, 2), (2441599, 1777, 2)]
set_option maxRecDepth 200000 in
private theorem PD4_ok : PD4.all (fun t => pockOK4 t.1 t.2.1 t.2.2) = true := by decide +kernel
private theorem PD4_prime : ∀ p ∈ PD4.map (·.1), p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK4_sound (List.all_eq_true.1 PD4_ok t ht)
private def PD5 : List (ℕ × ℕ × ℕ) := [(2450491, 1667, 2), (2459621, 5347, 2), (2468789, 2383, 2), (2477947, 2473, 2), (2487073, 3701, 2), (2496281, 3671, 2), (2505527, 6491, 2), (2514781, 4657, 2), (2524031, 3041, 2), (2533331, 4153, 2), (2542619, 5147, 2), (2551943, 1913, 2), (2561269, 3499, 2), (2570717, 1723, 2), (2580187, 2671, 2), (2589677, 2389, 2), (2599099, 2053, 2), (2608561, 3623, 2), (2618107, 2677, 2), (2627507, 3181, 2), (2636957, 2297, 2), (2646583, 2437, 2), (2656207, 7027, 2), (2665771, 5227, 2), (2675467, 7823, 2), (2685173, 2339, 2), (2694899, 3001, 2), (2704697, 6379, 2), (2714287, 6197, 2), (2724109, 1657, 2), (2733971, 2087, 2), (2743673, 7297, 2), (2753549, 2287, 2), (2763491, 2683, 2), (2773439, 4517, 2), (2783423, 2789, 2), (2793451, 1693, 2), (2803369, 6871, 2), (2813423, 3833, 2), (2823521, 2521, 2), (2833627, 2447, 2), (2843767, 6869, 2), (2853911, 6637, 2), (2863979, 1867, 2), (2874089, 3019, 2), (2884267, 2081, 2), (2894209, 7537, 2), (2904491, 2287, 2), (2914553, 2621, 2), (2924723, 7577, 2), (2935039, 6701, 2), (2945447, 3449, 2), (2955853, 3041, 2), (2966321, 5297, 2), (2976733, 7517, 2), (2987209, 5927, 2), (2997689, 3863, 2), (3008149, 1753, 2), (3018703, 5653, 2), (3029177, 4793, 2), (3039811, 5333, 2), (3050447, 1831, 2), (3061117, 3697, 2), (3071833, 7529, 2), (3082267, 5189, 2), (3092989, 3847, 2), (3103693, 5503, 2), (3114523, 7523, 2), (3125387, 7477, 2), (3136229, 2713, 2), (3147149, 2377, 2), (3158069, 7817, 2), (3169043, 3529, 2), (3179999, 2939, 2), (3191017, 4289, 2), (3202019, 2297, 2), (3212647, 1933, 2), (3223751, 2579, 2), (3234839, 7253, 2), (3245897, 2687, 2), (3257069, 4219, 2), (3268219, 4289, 2), (3279431, 4259, 2), (3290473, 1987, 2), (3301759, 3109, 2), (3312899, 3547, 2), (3324247, 3061, 2), (3335623, 3541, 2), (3346913, 2551, 2), (3358321, 1999, 2), (3369697, 3191, 2), (3381187, 4987, 2), (3392663, 2663, 2), (3404171, 4421, 2), (3415567, 7393, 2), (3427147, 4051, 2), (3438749, 2551, 2), (3450367, 2861, 2), (3462037, 2801, 2), (3473753, 2399, 2), (3485393, 7027, 2), (3497071, 6857, 2), (3508831, 2999, 2), (3520549, 5147, 2), (3532289, 6899, 2), (3544171, 2411, 2), (3555977, 6089, 2), (3567923, 4027, 2), (3579703, 2939, 2)]
set_option maxRecDepth 200000 in
private theorem PD5_ok : PD5.all (fun t => pockOK4 t.1 t.2.1 t.2.2) = true := by decide +kernel
private theorem PD5_prime : ∀ p ∈ PD5.map (·.1), p.Prime := by
  intro p hp; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact pockOK4_sound (List.all_eq_true.1 PD5_ok t ht)

private def rest4 : List ℕ := SD0 ++ SD1 ++ SD2 ++ SD3 ++ SD4 ++ PD0.map (·.1) ++ PD1.map (·.1) ++ PD2.map (·.1) ++ PD3.map (·.1) ++ PD4.map (·.1) ++ PD5.map (·.1)
private def chain4 : List ℕ := 2 :: rest4
private theorem rest4_prime : ∀ p ∈ rest4, p.Prime := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨SD0_prime, SD1_prime⟩, SD2_prime⟩, SD3_prime⟩, SD4_prime⟩, PD0_prime⟩, PD1_prime⟩, PD2_prime⟩, PD3_prime⟩, PD4_prime⟩, PD5_prime⟩
private theorem chain4_prime : ∀ p ∈ chain4, p.Prime := List.forall_mem_cons.2 ⟨Nat.prime_two, rest4_prime⟩
private theorem rest4_last : 3579703 ∈ rest4 := List.mem_append_right _ (by decide +kernel)
set_option maxRecDepth 200000 in
private theorem chain4_ok : pairsAll4 gapOK4 chain4 = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem table4_ok : pairsAll4 tableOK4 chain4 = true := by decide +kernel

private theorem fin4 (n i j : ℕ) (hi : 1 ≤ i) (hi12 : i < 12000) (hj3 : 3 * i < j) (hj4 : j ≤ 4 * i)
    (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hij : i < j := by omega
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  have hfalse : ∀ p : ℕ, p.Prime → p ≤ n → n < p + i → False := fun p hp hpn hlt =>
    hne (E699B3.window hi hij hjn hp hpn hlt)
  obtain ⟨c, hc2, hcpi, hpow⟩ := E699B3.counting hi hij hjn hcon
  have hn0 : 0 < n := by omega
  have hsq := E699B3.sq_bound hn0 hi hc2 hpow
  have hnX : n < 3579703 := by
    by_cases h300 : 300 ≤ i
    · have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 h300)
      have h57 := E699B3.seven_bound hn0 hi h7c hpow
      have : n ^ 5 < 3579703 ^ 5 :=
        calc n ^ 5 ≤ j ^ 7 := h57
          _ ≤ (4 * 11999) ^ 7 := Nat.pow_le_pow_left (by omega) 7
          _ < 3579703 ^ 5 := by norm_num
      exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 this
    · by_cases h37 : 37 ≤ i
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (E699B3.prime_bound (by omega))
        have hcube := E699B3.cube_bound hn0 hi h3c hpow
        have : n ^ 2 < 3579703 ^ 2 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ (4 * 299) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ < 3579703 ^ 2 := by norm_num
        exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 this
      · have : j ^ 2 ≤ (4 * 36) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
  by_cases h36 : i ≤ 36
  · have hpc : n ^ (i - Nat.primeCounting' i) ≤ j ^ i := by
      have hci : c ≤ i := by omega
      have h1 : n ^ c * n ^ (i - c) ≤ n ^ c * j ^ i := by
        rw [← pow_add, Nat.add_sub_cancel' hci]; exact hpow
      have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hn0)
      exact le_trans (Nat.pow_le_pow_right hn0 (by omega)) h2
    have hn1625 : n ≤ 1625 := by
      by_contra hbig
      have hge : 1626 ≤ n := by omega
      have hmem : i ∈ List.range' 1 36 := by simp [List.mem_range'_1]; omega
      have hlt := small_n_le_1625 i hmem
      rw [pcT4_ok i (by omega)] at hlt
      have h1 : 1626 ^ (i - Nat.primeCounting' i) ≤ n ^ (i - Nat.primeCounting' i) :=
        Nat.pow_le_pow_left hge _
      have h2 : j ^ i ≤ (4 * i) ^ i := Nat.pow_le_pow_left hj4 i
      omega
    obtain ⟨a, ha, b, han, hnb, hab⟩ := cover4 tableOK4 n rest4 2 table4_ok (by omega) ⟨3579703, rest4_last, hnX⟩
    have hap := chain4_prime a ha
    by_cases hw : n < a + i
    · exact hfalse a hap han hw
    · have hwit := tableOK4_sound hab han hnb hi h36 (by omega) (by omega) hj3 hj4 hjn hsq hpc
      obtain ⟨p, hp, hip, hd⟩ := witnessB4_sound W61_prime (by omega) (by omega) hwit
      exact hcon p hp hip hd
  · obtain ⟨a, ha, b, han, hnb, hab⟩ := cover4 gapOK4 n rest4 2 chain4_ok (by omega) ⟨3579703, rest4_last, hnX⟩
    have hap := chain4_prime a ha
    by_cases hw : n < a + i
    · exact hfalse a hap han hw
    · have hig : i ≤ b - a - 1 := by omega
      simp only [gapOK4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
      by_cases h300 : 300 ≤ i
      · have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 h300)
        have h57 := E699B3.seven_bound hn0 hi h7c hpow
        have hchain : a ^ 5 ≤ 16384 * (b - a - 1) ^ 7 :=
          calc a ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left han 5
            _ ≤ j ^ 7 := h57
            _ ≤ (4 * (b - a - 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
            _ = 16384 * (b - a - 1) ^ 7 := by ring
        rcases hab with (hg | ⟨⟨_, _⟩, hg | hg⟩) | ⟨_, hg⟩ <;> omega
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (E699B3.prime_bound (by omega))
        have hcube := E699B3.cube_bound hn0 hi h3c hpow
        have hc1 : n ^ 2 ≤ 64 * (b - a - 1) ^ 3 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ (4 * (b - a - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ = 64 * (b - a - 1) ^ 3 := by ring
        have hc2' : n ^ 2 ≤ (4 * 299) ^ 3 := le_trans hcube (Nat.pow_le_pow_left (by omega) 3)
        have ha2 : a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left han 2
        rcases hab with (hg | ⟨⟨_, hg⟩, _⟩) | ⟨ha41, _⟩
        · omega
        · omega
        · have : 41362 ^ 2 < n ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
          omega

/- ## 7. Assembly -/

theorem erdos699_band4 (n i j : ℕ) (hi : 1 ≤ i) (hj3 : 3 * i < j) (hj4 : j ≤ 4 * i) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hi12 : i < 12000
  · exact fin4 n i j hi hi12 hj3 hj4 hjn
  · push Not at hi12
    by_cases hn : 13 * i < n
    · exact tail4 n i j hi12 (by omega) hjn hj4 hn
    · push Not at hn
      obtain ⟨q, hq, hxq, hq13⟩ := nagura13 (n - i) (by omega)
      exact E699B3.window hi (by omega) hjn hq (by omega) (by omega)

end E699H1

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3.H1 :=
  fun n i j hi hj3 hj4 hjn => E699H1.erdos699_band4 n i j hi hj3 hj4 hjn
