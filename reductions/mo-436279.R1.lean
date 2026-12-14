import OMAStatements.S_mo_436279

/-!
Series for ζ(5) with second-order harmonic numbers (Z.-W. Sun, Conjecture 1) — R1 Reduction

Source: https://mathoverflow.net/questions/436279
Credit: @max-otc

This reduction proves unconditionally the absolute convergence (`Summable` and norm-summability) of
all three harmonic-binomial series `t4`, `t5`, and `t6`, computes their initial rational terms,
and reduces all three `HasSum` claims purely to `tsum` evaluations:
1. Uniform second-order harmonic number bounds: `h2_nonneg`, `h2_succ_le`, and `h2_bounds`
   establishing `0 ≤ H2 n ∧ H2 n ≤ 2` for all `n : ℕ` via telescoping comparison
   `1 / (j + 1)^2 ≤ 1 / j - 1 / (j + 1)`.
2. Central binomial and exponential growth bounds:
   - `four_pow_le_two_mul_add_one_choose`: `4^k ≤ (2 * k + 1) * Nat.choose (2 * k) k`.
   - `four_pow_le_two_mul_choose`: `4^k ≤ 2 * k * Nat.choose (2 * k) k` for `1 ≤ k`
     (via `Nat.four_pow_lt_mul_centralBinom`), giving `(1024 : ℝ)^k ≤ 32 * k^5 * choose(2k, k)^5`
     and `(256 : ℝ)^k ≤ 16 * k^5 * choose(2k, k)^4 * choose(3k, k)`.
   - `sq_le_four_mul_two_pow`: `k^2 ≤ 4 * 2^k` for all `k : ℕ`.
3. Unconditional geometric domination (`≤ C * (1 / 2)^n`) and absolute summability:
   `summable_abs_t4`, `summable_t4`, `summable_abs_t5`, `summable_t5`, `summable_abs_t6`, and
   `summable_t6`.
4. Exact initial rational evaluations: `t4 1 = -265 / 32`, `t5 1 = -144`, and `t6 1 = -32`.
5. Two-way `tsum` decomposition:
   - `H1`: `∑' n, t4 (n + 1) = -8 * (riemannZeta 5).re`.
   - `H2`: `(∑' n, t5 (n + 1) = -124 * (riemannZeta 5).re) ∧
            (∑' n, t6 (n + 1) = -31 * (riemannZeta 5).re)`.
-/

namespace OMA.R_mo_436279_R1

private lemma h2_nonneg (n : ℕ) : 0 ≤ OMA.S_mo_436279.H2 n := by
  unfold OMA.S_mo_436279.H2
  exact Finset.sum_nonneg (fun j _ => by positivity)

private lemma h2_succ_le (m : ℕ) :
    OMA.S_mo_436279.H2 (m + 1) ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    unfold OMA.S_mo_436279.H2
    simp
    norm_num
  | succ m ih =>
    have hstep : OMA.S_mo_436279.H2 (m + 2) =
        OMA.S_mo_436279.H2 (m + 1) + 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      unfold OMA.S_mo_436279.H2
      exact Finset.sum_range_succ _ (m + 1)
    rw [hstep]
    let a : ℝ := (m : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have ha1_pos : 0 < a + 1 := by positivity
    have hcast1 : (((m + 1 : ℕ) : ℝ) + 1) = a + 1 := by
      dsimp [a]
      push_cast
      ring
    rw [hcast1]
    have htele : 1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
      have hle : 1 / (a + 1) ^ 2 ≤ 1 / (a * (a + 1)) :=
        one_div_le_one_div_of_le (mul_pos ha_pos ha1_pos) (by nlinarith)
      have hdiff : 1 / (a * (a + 1)) = 1 / a - 1 / (a + 1) := by
        field_simp [ha_pos.ne', ha1_pos.ne']
        ring
      rwa [hdiff] at hle
    change OMA.S_mo_436279.H2 (m + 1) + 1 / (a + 1) ^ 2 ≤ 2 - 1 / (a + 1)
    have hih : OMA.S_mo_436279.H2 (m + 1) ≤ 2 - 1 / a := ih
    linarith

private lemma h2_bounds (n : ℕ) :
    0 ≤ OMA.S_mo_436279.H2 n ∧ OMA.S_mo_436279.H2 n ≤ 2 := by
  refine ⟨h2_nonneg n, ?_⟩
  cases n with
  | zero =>
    unfold OMA.S_mo_436279.H2
    simp
  | succ m =>
    have hpos : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith [h2_succ_le m]

private lemma four_pow_le_two_mul_add_one_choose (k : ℕ) :
    4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
  have hsum : (∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i) = 4 ^ k := by
    rw [Nat.sum_range_choose (2 * k), pow_mul 2 2 k]
    norm_num
  have hle : ∀ i ∈ Finset.range (2 * k + 1), (2 * k).choose i ≤ (2 * k).choose k := by
    intro i _
    exact Nat.choose_le_centralBinom i k
  calc 4 ^ k = ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i := hsum.symm
    _ ≤ (Finset.range (2 * k + 1)).card • (2 * k).choose k :=
        Finset.sum_le_card_nsmul _ _ _ hle
    _ = (2 * k + 1) * (2 * k).choose k := by rw [Finset.card_range, smul_eq_mul]

private lemma four_pow_le_two_mul_choose {k : ℕ} (hk : 1 ≤ k) :
    4 ^ k ≤ 2 * k * (2 * k).choose k := by
  by_cases hk4 : 4 ≤ k
  · have hlt : 4 ^ k < k * (2 * k).choose k := Nat.four_pow_lt_mul_centralBinom k hk4
    have hmul : k * (2 * k).choose k ≤ 2 * k * (2 * k).choose k :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans (le_of_lt hlt) hmul
  · have hle3 : k ≤ 3 := by omega
    interval_cases k <;> decide

private lemma one_le_choose_three_mul (k : ℕ) : 1 ≤ (3 * k).choose k :=
  Nat.choose_pos (by omega)

private lemma sq_le_four_mul_two_pow (k : ℕ) : k ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    by_cases hm3 : 3 ≤ m
    · calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
        _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (m + 1) := by rw [pow_succ']; ring
    · have hle2 : m ≤ 2 := by omega
      interval_cases m <;> decide

private lemma denom5_lb {k : ℕ} (hk : 1 ≤ k) :
    (1024 : ℝ) ^ k ≤ 32 * ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5) := by
  have hbase_nat : 4 ^ k ≤ 2 * k * (2 * k).choose k := four_pow_le_two_mul_choose hk
  have hbase : (4 : ℝ) ^ k ≤ 2 * (k : ℝ) * ((2 * k).choose k : ℝ) := by
    exact_mod_cast hbase_nat
  have hpow5 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k) hbase 5
  have hlhs : ((4 : ℝ) ^ k) ^ 5 = (1024 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 5, pow_mul]
    norm_num
  have hrhs : (2 * (k : ℝ) * ((2 * k).choose k : ℝ)) ^ 5 =
      32 * ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5) := by ring
  rwa [hlhs, hrhs] at hpow5

private lemma denom6_lb {k : ℕ} (hk : 1 ≤ k) :
    (256 : ℝ) ^ k ≤
      16 * ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 4 * ((3 * k).choose k : ℝ)) := by
  have hbase : (4 : ℝ) ^ k ≤ 2 * (k : ℝ) * ((2 * k).choose k : ℝ) := by
    exact_mod_cast four_pow_le_two_mul_choose hk
  have hpow4 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k) hbase 4
  have hlhs : ((4 : ℝ) ^ k) ^ 4 = (256 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 4, pow_mul]
    norm_num
  have hrhs : (2 * (k : ℝ) * ((2 * k).choose k : ℝ)) ^ 4 =
      16 * ((k : ℝ) ^ 4 * ((Nat.choose (2 * k) k : ℝ)) ^ 4) := by ring
  rw [hlhs, hrhs] at hpow4
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc3 : (1 : ℝ) ≤ ((3 * k).choose k : ℝ) := by
    exact_mod_cast one_le_choose_three_mul k
  have hmul1 : (1 : ℝ) ≤ (k : ℝ) * ((3 * k).choose k : ℝ) := by nlinarith
  calc (256 : ℝ) ^ k ≤ 16 * ((k : ℝ) ^ 4 * ((Nat.choose (2 * k) k : ℝ)) ^ 4) := hpow4
    _ ≤ 16 * ((k : ℝ) ^ 4 * ((Nat.choose (2 * k) k : ℝ)) ^ 4) *
          ((k : ℝ) * ((3 * k).choose k : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hmul1
    _ = 16 * ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 4 * ((3 * k).choose k : ℝ)) := by
        ring

private lemma abs_t4_bound {k : ℕ} (hk : 1 ≤ k) :
    |OMA.S_mo_436279.t4 k| ≤ 768000 * (1 / 2 : ℝ) ^ k := by
  unfold OMA.S_mo_436279.t4
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have ha_bds := h2_bounds (2 * k - 1)
  have hb_bds := h2_bounds (k - 1)
  have hpoly_nn : 0 ≤ 205 * (k : ℝ) ^ 2 - 160 * (k : ℝ) + 32 := by
    have : 205 * (k : ℝ) ^ 2 - 160 * (k : ℝ) + 32 =
        205 * ((k : ℝ) - 1) ^ 2 + 250 * ((k : ℝ) - 1) + 77 := by ring
    nlinarith
  have hpoly_le : 205 * (k : ℝ) ^ 2 - 160 * (k : ℝ) + 32 ≤ 237 * (k : ℝ) ^ 2 := by nlinarith
  have hnum_abs : |((205 * (k : ℝ) ^ 2 - 160 * k + 32) *
      (4 * OMA.S_mo_436279.H2 (2 * k - 1) - 12 * OMA.S_mo_436279.H2 (k - 1)) - 43)| ≤
      6000 * (k : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [ha_bds.1, ha_bds.2, hb_bds.1, hb_bds.2]
  have hsq_two : (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
    exact_mod_cast sq_le_four_mul_two_pow k
  have hnum_two : |(-1 : ℝ) ^ k * (((205 * (k : ℝ) ^ 2 - 160 * k + 32) *
      (4 * OMA.S_mo_436279.H2 (2 * k - 1) - 12 * OMA.S_mo_436279.H2 (k - 1)) - 43))| ≤
      24000 * (2 : ℝ) ^ k := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    nlinarith
  have hden_lb := denom5_lb hk
  have h1024_pos : (0 : ℝ) < (1024 : ℝ) ^ k := by positivity
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5 := by linarith
  rw [abs_div, abs_of_pos hden_pos]
  calc |(-1 : ℝ) ^ k * (((205 * (k : ℝ) ^ 2 - 160 * k + 32) *
          (4 * OMA.S_mo_436279.H2 (2 * k - 1) - 12 * OMA.S_mo_436279.H2 (k - 1)) - 43))| /
        ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5)
      ≤ (24000 * (2 : ℝ) ^ k) / ((1024 : ℝ) ^ k / 32) := by
        have hden_div : (1024 : ℝ) ^ k / 32 ≤
            (k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5 := by linarith
        exact div_le_div₀ (by positivity) hnum_two (by positivity) hden_div
    _ = 768000 * (2 / 1024 : ℝ) ^ k := by
        rw [div_pow]
        field_simp [h1024_pos.ne']
        ring
    _ ≤ 768000 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)

private lemma abs_t5_bound {k : ℕ} (hk : 1 ≤ k) :
    |OMA.S_mo_436279.t5 k| ≤ 12800 * (1 / 2 : ℝ) ^ k := by
  unfold OMA.S_mo_436279.t5
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have ha_bds := h2_bounds (2 * k - 1)
  have hb_bds := h2_bounds (k - 1)
  have hpoly_nn : 0 ≤ 10 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 1 := by
    have : 10 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 1 =
        10 * ((k : ℝ) - 1) ^ 2 + 14 * ((k : ℝ) - 1) + 5 := by ring
    nlinarith
  have hpoly_le : 10 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 1 ≤ 11 * (k : ℝ) ^ 2 := by nlinarith
  have hnum_abs : |((10 * (k : ℝ) ^ 2 - 6 * k + 1) *
      (4 * OMA.S_mo_436279.H2 (2 * k - 1) - 3 * OMA.S_mo_436279.H2 (k - 1)) - 2)| ≤
      100 * (k : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [ha_bds.1, ha_bds.2, hb_bds.1, hb_bds.2]
  have hsq_two : (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
    exact_mod_cast sq_le_four_mul_two_pow k
  have hnum_two : |(-256 : ℝ) ^ k * (((10 * (k : ℝ) ^ 2 - 6 * k + 1) *
      (4 * OMA.S_mo_436279.H2 (2 * k - 1) - 3 * OMA.S_mo_436279.H2 (k - 1)) - 2))| ≤
      400 * ((256 : ℝ) ^ k * (2 : ℝ) ^ k) := by
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    have h256_pos : (0 : ℝ) ≤ (256 : ℝ) ^ k := by positivity
    nlinarith
  have hden_lb := denom5_lb hk
  have h1024_pos : (0 : ℝ) < (1024 : ℝ) ^ k := by positivity
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5 := by linarith
  rw [abs_div, abs_of_pos hden_pos]
  calc |(-256 : ℝ) ^ k * (((10 * (k : ℝ) ^ 2 - 6 * k + 1) *
          (4 * OMA.S_mo_436279.H2 (2 * k - 1) - 3 * OMA.S_mo_436279.H2 (k - 1)) - 2))| /
        ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5)
      ≤ (400 * ((256 : ℝ) ^ k * (2 : ℝ) ^ k)) / ((1024 : ℝ) ^ k / 32) := by
        have hden_div : (1024 : ℝ) ^ k / 32 ≤
            (k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 5 := by linarith
        exact div_le_div₀ (by positivity) hnum_two (by positivity) hden_div
    _ = 12800 * (1 / 2 : ℝ) ^ k := by
        have hpow : (256 : ℝ) ^ k * (2 : ℝ) ^ k / (1024 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow, ← div_pow]
          norm_num
        calc (400 * ((256 : ℝ) ^ k * (2 : ℝ) ^ k)) / ((1024 : ℝ) ^ k / 32)
            = 12800 * ((256 : ℝ) ^ k * (2 : ℝ) ^ k / (1024 : ℝ) ^ k) := by
                field_simp [h1024_pos.ne']
                ring
          _ = 12800 * (1 / 2 : ℝ) ^ k := by rw [hpow]

private lemma abs_t6_bound {k : ℕ} (hk : 1 ≤ k) :
    |OMA.S_mo_436279.t6 k| ≤ 12800 * (1 / 2 : ℝ) ^ k := by
  unfold OMA.S_mo_436279.t6
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have ha_bds := h2_bounds (2 * k - 1)
  have hb_bds := h2_bounds (k - 1)
  have hpoly_nn : 0 ≤ 28 * (k : ℝ) ^ 2 - 18 * (k : ℝ) + 3 := by
    have : 28 * (k : ℝ) ^ 2 - 18 * (k : ℝ) + 3 =
        28 * ((k : ℝ) - 1) ^ 2 + 38 * ((k : ℝ) - 1) + 13 := by ring
    nlinarith
  have hpoly_le : 28 * (k : ℝ) ^ 2 - 18 * (k : ℝ) + 3 ≤ 31 * (k : ℝ) ^ 2 := by nlinarith
  have hnum_abs : |((28 * (k : ℝ) ^ 2 - 18 * k + 3) *
      (2 * OMA.S_mo_436279.H2 (2 * k - 1) - 3 * OMA.S_mo_436279.H2 (k - 1)) - 2)| ≤
      200 * (k : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [ha_bds.1, ha_bds.2, hb_bds.1, hb_bds.2]
  have hsq_two : (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
    exact_mod_cast sq_le_four_mul_two_pow k
  have hnum_two : |(-64 : ℝ) ^ k * (((28 * (k : ℝ) ^ 2 - 18 * k + 3) *
      (2 * OMA.S_mo_436279.H2 (2 * k - 1) - 3 * OMA.S_mo_436279.H2 (k - 1)) - 2))| ≤
      800 * ((64 : ℝ) ^ k * (2 : ℝ) ^ k) := by
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    have h64_pos : (0 : ℝ) ≤ (64 : ℝ) ^ k := by positivity
    nlinarith
  have hden_lb := denom6_lb hk
  have h256_pos : (0 : ℝ) < (256 : ℝ) ^ k := by positivity
  have hden_pos : (0 : ℝ) <
      (k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 4 * ((3 * k).choose k : ℝ) := by linarith
  rw [abs_div, abs_of_pos hden_pos]
  calc |(-64 : ℝ) ^ k * (((28 * (k : ℝ) ^ 2 - 18 * k + 3) *
          (2 * OMA.S_mo_436279.H2 (2 * k - 1) - 3 * OMA.S_mo_436279.H2 (k - 1)) - 2))| /
        ((k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 4 * ((3 * k).choose k : ℝ))
      ≤ (800 * ((64 : ℝ) ^ k * (2 : ℝ) ^ k)) / ((256 : ℝ) ^ k / 16) := by
        have hden_div : (256 : ℝ) ^ k / 16 ≤
            (k : ℝ) ^ 5 * ((Nat.choose (2 * k) k : ℝ)) ^ 4 * ((3 * k).choose k : ℝ) := by
          linarith
        exact div_le_div₀ (by positivity) hnum_two (by positivity) hden_div
    _ = 12800 * (1 / 2 : ℝ) ^ k := by
        have hpow : (64 : ℝ) ^ k * (2 : ℝ) ^ k / (256 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow, ← div_pow]
          norm_num
        calc (800 * ((64 : ℝ) ^ k * (2 : ℝ) ^ k)) / ((256 : ℝ) ^ k / 16)
            = 12800 * ((64 : ℝ) ^ k * (2 : ℝ) ^ k / (256 : ℝ) ^ k) := by
                field_simp [h256_pos.ne']
                ring
          _ = 12800 * (1 / 2 : ℝ) ^ k := by rw [hpow]

private lemma summable_t4 : Summable (fun n : ℕ => OMA.S_mo_436279.t4 (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => 768000 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 768000
  refine hgeom.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs]
  calc |OMA.S_mo_436279.t4 (n + 1)|
      ≤ 768000 * (1 / 2 : ℝ) ^ (n + 1) := abs_t4_bound (Nat.succ_pos n)
    _ ≤ 768000 * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private lemma summable_abs_t4 : Summable (fun n : ℕ => |OMA.S_mo_436279.t4 (n + 1)|) :=
  summable_t4.abs

private lemma summable_t5 : Summable (fun n : ℕ => OMA.S_mo_436279.t5 (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => 12800 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 12800
  refine hgeom.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs]
  calc |OMA.S_mo_436279.t5 (n + 1)|
      ≤ 12800 * (1 / 2 : ℝ) ^ (n + 1) := abs_t5_bound (Nat.succ_pos n)
    _ ≤ 12800 * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private lemma summable_abs_t5 : Summable (fun n : ℕ => |OMA.S_mo_436279.t5 (n + 1)|) :=
  summable_t5.abs

private lemma summable_t6 : Summable (fun n : ℕ => OMA.S_mo_436279.t6 (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => 12800 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 12800
  refine hgeom.of_norm_bounded (fun n => ?_)
  rw [Real.norm_eq_abs]
  calc |OMA.S_mo_436279.t6 (n + 1)|
      ≤ 12800 * (1 / 2 : ℝ) ^ (n + 1) := abs_t6_bound (Nat.succ_pos n)
    _ ≤ 12800 * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private lemma summable_abs_t6 : Summable (fun n : ℕ => |OMA.S_mo_436279.t6 (n + 1)|) :=
  summable_t6.abs

private lemma t4_one : OMA.S_mo_436279.t4 1 = -265 / 32 := by
  unfold OMA.S_mo_436279.t4 OMA.S_mo_436279.H2
  simp
  norm_num

private lemma t5_one : OMA.S_mo_436279.t5 1 = -144 := by
  unfold OMA.S_mo_436279.t5 OMA.S_mo_436279.H2
  simp
  norm_num

private lemma t6_one : OMA.S_mo_436279.t6 1 = -32 := by
  unfold OMA.S_mo_436279.t6 OMA.S_mo_436279.H2
  simp
  norm_num

/-- Z.-W. Sun's first harmonic-binomial series identity (4) for `ζ(5)`. -/
def H1 : Prop :=
  ∑' n : ℕ, OMA.S_mo_436279.t4 (n + 1) = -8 * (riemannZeta 5).re

/-- Z.-W. Sun's second and third harmonic-binomial series identities (5) and (6) for `ζ(5)`. -/
def H2 : Prop :=
  (∑' n : ℕ, OMA.S_mo_436279.t5 (n + 1) = -124 * (riemannZeta 5).re) ∧
    (∑' n : ℕ, OMA.S_mo_436279.t6 (n + 1) = -31 * (riemannZeta 5).re)

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_436279.main := by
  rintro h1 ⟨h2_5, h2_6⟩
  exact ⟨h1 ▸ summable_t4.hasSum, h2_5 ▸ summable_t5.hasSum, h2_6 ▸ summable_t6.hasSum⟩

end OMA.R_mo_436279_R1
