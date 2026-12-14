import OMAStatements.S_erdos_528

-- Reduction erdos-528.R2 of Erdős Problem 528
-- Credit: @bigdegenenergy

/-!
# Erdős Problem 528 — Reduction R2 (Fekete subadditivity reduction to finite walk counts)

This reduction eliminates the analytic limit `C k = limUnder atTop (fun n => f(n, k)^(1/n))` from
all hypotheses, reducing every conjunct of Erdős Problem 528 to finite-length counting inequalities
on `f(n, k)`:

* `H1` packages the three classical combinatorial properties of self-avoiding walks in `ℤ^k` for
  `k ≥ 1`: submultiplicativity `f(m + n, k) ≤ f(m, k) * f(n, k)` (splitting an `(m + n)`-step walk
  at step `m`), the monotone walk lower bound `k ^ n ≤ f(n, k)`, and the non-backtracking upper
  bound `f(n + 1, k) ≤ 2 k (2 k - 1) ^ n`.
* `H2` expresses Kesten's high-dimensional `1 / k` expansion purely via `f(n, k)` power bounds: an
  eventual uniform lower bound `(2 k - 1 - 1 / (2 k) - M / k ^ 2) ^ n ≤ f(n, k)` together with a
  finite-step upper witness `f(n, k) ≤ (2 k - 1 - 1 / (2 k) + M / k ^ 2) ^ n`.
* `H3` expresses the Conway–Guttmann and Alm bounds on `ℤ^2` purely via `f(n, 2)`: the lower bound
  `2.62 ^ n ≤ f(n, 2)` for all `n` and a finite-step upper witness `f(n, 2) ≤ 2.696 ^ n` for some
  `n ≥ 1`.

In `main`, `H1` feeds Mathlib's Fekete lemma (`Subadditive.tendsto_lim` and `Subadditive.lim_le_div`)
applied to `n ↦ log f(n, k)`, establishing both Hammersley–Morton convergence `f(n, k)^(1/n) → C k`
and the exact infimum inequality `C k ≤ f(n, k)^(1/n)` for every `n ≥ 1`. The elementary dimension
bounds `k ≤ C k ≤ 2 k - 1` then follow directly from `H1`, while the Fekete infimum inequality and
limit monotonicity convert `H2` and `H3` into Kesten's `O(1 / k ^ 2)` asymptotic and
`2.62 ≤ C 2 ≤ 2.696`.
-/

namespace OMA.R_erdos_528_R2

open OMA.S_erdos_528 Filter Asymptotics
open scoped Topology

/-- Submultiplicativity of self-avoiding walk counts together with the monotone walk lower bound
and non-backtracking upper bound in every dimension `k ≥ 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ m n : ℕ, f (m + n) k ≤ f m k * f n k) ∧
    (∀ n : ℕ, k ^ n ≤ f n k) ∧
    (∀ n : ℕ, f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n)

/-- Finite-walk counting formulation of Kesten's `2 k - 1 - 1 / (2 k) + O(1 / k ^ 2)` asymptotic. -/
def H2 : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k : ℕ in atTop,
    (∀ n : ℕ, (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - M / (k : ℝ) ^ 2) ^ n ≤ (f n k : ℝ)) ∧
    (∃ n : ℕ, 1 ≤ n ∧ (f n k : ℝ) ≤ (2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + M / (k : ℝ) ^ 2) ^ n)

/-- Finite-walk counting formulation of the Conway–Guttmann and Alm bounds on the square lattice. -/
def H3 : Prop :=
  (∀ n : ℕ, (2.62 : ℝ) ^ n ≤ (f n 2 : ℝ)) ∧
  (∃ n : ℕ, 1 ≤ n ∧ (f n 2 : ℝ) ≤ (2.696 : ℝ) ^ n)

lemma one_le_f_real {k : ℕ} (hk : 1 ≤ k) (hlow : ∀ n : ℕ, k ^ n ≤ f n k) (n : ℕ) :
    (1 : ℝ) ≤ (f n k : ℝ) := by
  have h1 : 1 ≤ f n k := (one_le_pow₀ hk).trans (hlow n)
  exact_mod_cast h1

lemma fekete_bridge {k : ℕ} (hk : 1 ≤ k)
    (hsub_f : ∀ m n : ℕ, f (m + n) k ≤ f m k * f n k)
    (hlow : ∀ n : ℕ, k ^ n ≤ f n k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k)) ∧
    ∀ n : ℕ, 1 ≤ n → C k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) := by
  have hf1 : ∀ n : ℕ, (1 : ℝ) ≤ (f n k : ℝ) := one_le_f_real hk hlow
  have hf0 : ∀ n : ℕ, (0 : ℝ) < (f n k : ℝ) := fun n => zero_lt_one.trans_le (hf1 n)
  let u : ℕ → ℝ := fun n => Real.log (f n k : ℝ)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n => Real.log_nonneg (hf1 n)
  have hsub : Subadditive u := by
    intro m n
    have hmul : (f (m + n) k : ℝ) ≤ (f m k : ℝ) * (f n k : ℝ) := by exact_mod_cast hsub_f m n
    calc u (m + n)
        ≤ Real.log ((f m k : ℝ) * (f n k : ℝ)) := Real.log_le_log (hf0 (m + n)) hmul
      _ = u m + u n := Real.log_mul (hf0 m).ne' (hf0 n).ne'
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)
  have heq : (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) =
      (fun n : ℕ => Real.exp (u n / (n : ℝ))) := by
    funext n
    rw [Real.rpow_def_of_pos (hf0 n), mul_one_div]
  have htend : Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp hsub.lim)) := by
    rw [heq]
    exact (Real.continuous_exp.tendsto hsub.lim).comp (hsub.tendsto_lim hbdd)
  have hC : C k = Real.exp hsub.lim := htend.limUnder_eq
  refine ⟨hC ▸ htend, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hle : hsub.lim ≤ u n / (n : ℝ) := hsub.lim_le_div hbdd hn0
  calc C k = Real.exp hsub.lim := hC
    _ ≤ Real.exp (u n / (n : ℝ)) := Real.exp_le_exp.mpr hle
    _ = (f n k : ℝ) ^ (1 / (n : ℝ)) := by rw [← congrFun heq n]

lemma le_C_of_pow_le {k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (htend : Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k)))
    (hpow : ∀ n : ℕ, a ^ n ≤ (f n k : ℝ)) : a ≤ C k := by
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  calc a = (a ^ n) ^ (1 / (n : ℝ)) := by rw [one_div, Real.pow_rpow_inv_natCast ha hn0]
    _ ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg ha n) (hpow n) (by positivity)

lemma C_le_of_le_pow {k n : ℕ} {b : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hinf : C k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)))
    (hpow : (f n k : ℝ) ≤ b ^ n) : C k ≤ b := by
  have hn0 : n ≠ 0 := by omega
  calc C k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) := hinf
    _ ≤ (b ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (by positivity)
    _ = b := by rw [one_div, Real.pow_rpow_inv_natCast hb hn0]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_528.main := by
  intro h1 h2 h3
  have hbridge : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k)) ∧
      ∀ n : ℕ, 1 ≤ n → C k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) :=
    fun k hk => fekete_bridge hk (h1 k hk).1 (h1 k hk).2.1
  refine ⟨fun k hk => (hbridge k hk).1, ?_, ?_, ?_⟩
  · -- Conjunct 2: k ≤ C k ∧ C k ≤ 2 * k - 1 for all k ≥ 1
    intro k hk
    have hlim := (hbridge k hk).1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
    constructor
    · exact le_C_of_pow_le hk0 hlim fun n => by exact_mod_cast (h1 k hk).2.1 n
    · have hbase : (0 : ℝ) < 2 * (k : ℝ) := by linarith
      have hb1 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
      have hb0 : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
      have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hp : Tendsto (fun n : ℕ => (2 * (k : ℝ)) ^ (1 / (n : ℝ))) atTop
          (𝓝 ((2 * (k : ℝ)) ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hbase.ne').tendsto.comp h0
      rw [Real.rpow_zero] at hp
      have hup : Tendsto (fun n : ℕ => (2 * (k : ℝ)) ^ (1 / (n : ℝ)) * (2 * (k : ℝ) - 1)) atTop
          (𝓝 (1 * (2 * (k : ℝ) - 1))) := hp.mul_const _
      rw [one_mul] at hup
      refine le_of_tendsto_of_tendsto hlim hup ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have hup_nat := (h1 k hk).2.2 (n - 1)
      rw [Nat.sub_add_cancel hn] at hup_nat
      have h2k1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hup_real : (f n k : ℝ) ≤ 2 * (k : ℝ) * (2 * (k : ℝ) - 1) ^ (n - 1) := by
        have hcast : (f n k : ℝ) ≤ ((2 * k * (2 * k - 1) ^ (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hup_nat
        simpa [h2k1, mul_assoc] using hcast
      have hpow : (2 * (k : ℝ) - 1) ^ (n - 1) ≤ (2 * (k : ℝ) - 1) ^ n :=
        pow_le_pow_right₀ hb1 (Nat.sub_le n 1)
      have hle : (f n k : ℝ) ≤ 2 * (k : ℝ) * (2 * (k : ℝ) - 1) ^ n :=
        hup_real.trans (mul_le_mul_of_nonneg_left hpow hbase.le)
      calc (f n k : ℝ) ^ (1 / (n : ℝ))
          ≤ (2 * (k : ℝ) * (2 * (k : ℝ) - 1) ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
        _ = (2 * (k : ℝ)) ^ (1 / (n : ℝ)) * (2 * (k : ℝ) - 1) := by
            rw [Real.mul_rpow hbase.le (pow_nonneg hb0 _), one_div,
              Real.pow_rpow_inv_natCast hb0 hn0]
  · -- Conjunct 3: Kesten's asymptotic C k - (2 k - 1 - 1 / (2 k)) = O(1 / k ^ 2)
    obtain ⟨M, hM0, hM⟩ := h2
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [hM, eventually_ge_atTop (Nat.ceil M + 2)] with k hkM hk_ceil
    have hk1 : 1 ≤ k := by omega
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    have hkM_le : M ≤ (k : ℝ) := by
      have hceil : (Nat.ceil M : ℝ) ≤ (k : ℝ) := by
        have : Nat.ceil M ≤ k := by omega
        exact_mod_cast this
      exact (Nat.le_ceil M).trans hceil
    have hdiv1 : 1 / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hdiv2 : M / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have ha0 : 0 ≤ 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - M / (k : ℝ) ^ 2 := by linarith
    have hb0 : 0 ≤ 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + M / (k : ℝ) ^ 2 := by
      have : 0 ≤ M / (k : ℝ) ^ 2 := by positivity
      linarith
    have hlowC : 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - M / (k : ℝ) ^ 2 ≤ C k :=
      le_C_of_pow_le ha0 (hbridge k hk1).1 hkM.1
    obtain ⟨n, hn1, hup_n⟩ := hkM.2
    have hupC : C k ≤ 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + M / (k : ℝ) ^ 2 :=
      C_le_of_le_pow hb0 hn1 ((hbridge k hk1).2 n hn1) hup_n
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 by positivity), mul_one_div]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · -- Conjunct 4: 2.62 ≤ C 2 ∧ C 2 ≤ 2.696
    have hb2 := hbridge 2 (by decide)
    constructor
    · exact le_C_of_pow_le (by norm_num) hb2.1 h3.1
    · obtain ⟨n, hn1, hup_n⟩ := h3.2
      exact C_le_of_le_pow (by norm_num) hn1 (hb2.2 n hn1) hup_n

end OMA.R_erdos_528_R2
