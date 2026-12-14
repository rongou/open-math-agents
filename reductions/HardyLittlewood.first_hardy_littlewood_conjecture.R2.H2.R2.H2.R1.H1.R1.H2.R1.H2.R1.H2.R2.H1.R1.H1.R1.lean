import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1.R1: Zero-Frequency Type II x Type I 1/W Reduction

This reduction proves the zero-frequency (`ξ = 0`) Type II x Type I Parseval correction
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1.R1.H1` by factoring out `1 / W`:
- `H1`: Uniform `O(1)` bound (independent of `W`) on the `W / N`-normalized Type II sum.
- `H2`: Uniform `O(1)` bound (independent of `W`) on the `W / N`-normalized Type I sum.

Since `W = 2 * ∏ q ∈ s, q → ∞` as `s → ∞`, the product bound `(1 / W) * C₁ * C₂` is strictly less
than any `ε > 0` for all sufficiently large `s`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Uniform `O(1)` bound (independent of `W`) on the `W / N`-normalized Type II zero-frequency sum
with cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ : Fin (k + 2)),
    ∃ C : ℝ, ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let T2 : ℕ → ℝ := fun x =>
        -((W.totient : ℝ) / (W : ℝ)) *
          (if x ≤ U then 0 else
            ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
      |((W : ℝ) / (N : ℝ)) * ∑ n ∈ S, T2 (n + m i₁)| ≤ C

/-- Uniform `O(1)` bound (independent of `W`) on the `W / N`-normalized Type I zero-frequency sum
with cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₂ : Fin (k + 2)),
    ∃ C : ℝ, ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let T1 : ℕ → ℝ := fun x =>
        (W.totient : ℝ) / (W : ℝ) *
          (if x ≤ U then Λ x else
            (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
            (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
              (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1
      |((W : ℝ) / (N : ℝ)) * ∑ n ∈ S, T1 (n + m i₂)| ≤ C

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ _hneq ε hε
  obtain ⟨C₁, hs1⟩ := hH1 m hzero heven hinj hlocal i₁
  obtain ⟨C₂, hs2⟩ := hH2 m hzero heven hinj hlocal i₂
  let M₁ : ℝ := max C₁ 0
  let M₂ : ℝ := max C₂ 0
  let K : ℕ := max 3 (Nat.ceil (M₁ * M₂ / ε) + 1)
  obtain ⟨p, hpK, hp_prime⟩ := Nat.exists_infinite_primes K
  have hp3 : 3 ≤ p := le_trans (le_max_left 3 _) hpK
  let p₀ : {q : ℕ // q.Prime ∧ 3 ≤ q} := ⟨p, hp_prime, hp3⟩
  have hsW : ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
      M₁ * M₂ / ε < (2 * ∏ q ∈ s, (q : ℕ) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨{p₀}, fun s hs => ?_⟩
    have hp0_mem : p₀ ∈ s := hs (Finset.mem_singleton_self p₀)
    have hprod_pos : 0 < ∏ q ∈ s, (q : ℕ) :=
      Finset.prod_pos (fun q _ => lt_of_lt_of_le (by norm_num) q.2.2)
    have hdvd : p ∣ ∏ q ∈ s, (q : ℕ) :=
      Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hp0_mem
    have hp_le_prod : p ≤ ∏ q ∈ s, (q : ℕ) := Nat.le_of_dvd hprod_pos hdvd
    have hp_le_W : p ≤ 2 * ∏ q ∈ s, (q : ℕ) := le_trans hp_le_prod (Nat.le_mul_of_pos_left _ (by norm_num))
    have hceil_lt : M₁ * M₂ / ε < ((Nat.ceil (M₁ * M₂ / ε) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (M₁ * M₂ / ε)]
    have hK_le : ((Nat.ceil (M₁ * M₂ / ε) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_max_right 3 _) hpK
    have hp_le_WR : (p : ℝ) ≤ (2 * ∏ q ∈ s, (q : ℕ) : ℝ) := by
      exact_mod_cast hp_le_W
    linarith
  filter_upwards [hs1, hs2, hsW] with s h1s h2s hWs
  intro W r hr
  have hW_pos_nat : 0 < W := by
    have hprod_pos : 0 < ∏ q ∈ s, (q : ℕ) :=
      Finset.prod_pos (fun q _ => lt_of_lt_of_le (by norm_num) q.2.2)
    exact Nat.mul_pos (by norm_num) hprod_pos
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos_nat
  filter_upwards [h1s r hr, h2s r hr, Filter.eventually_ge_atTop (1 : ℕ)] with N h1N h2N hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hN_le_N1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ N
  let U := Nat.sqrt (Nat.sqrt N) + 1
  let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  let T2 : ℕ → ℝ := fun x =>
    -((W.totient : ℝ) / (W : ℝ)) *
      (if x ≤ U then 0 else
        ∑ a ∈ x.divisors.filter (fun a => U < a ∧ U < x / a),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))
  let T1 : ℕ → ℝ := fun x =>
    (W.totient : ℝ) / (W : ℝ) *
      (if x ≤ U then Λ x else
        (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
        (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1
  let A : ℝ := ∑ n ∈ S, T2 (n + m i₁)
  let B : ℝ := ∑ n ∈ S, T1 (n + m i₂)
  have hA_bound : |((W : ℝ) / (N : ℝ)) * A| ≤ M₁ := le_trans h1N (le_max_left C₁ 0)
  have hB_bound : |((W : ℝ) / (N : ℝ)) * B| ≤ M₂ := le_trans h2N (le_max_left C₂ 0)
  have hcastA : (∑ n ∈ S, (T2 (n + m i₁) : ℂ)) = (A : ℂ) := by
    dsimp only [A]
    push_cast
    rfl
  have hcastB : (∑ n ∈ S, (T1 (n + m i₂) : ℂ)) = (B : ℂ) := by
    dsimp only [B]
    push_cast
    rfl
  have hnorm_eq :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        (∑ n ∈ S, (T2 (n + m i₁) : ℂ)) *
        starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ))‖ =
      ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * |A| * |B| := by
    rw [hcastA, hcastB, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_conj,
      Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs]
  have hstep1 :
      ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * |A| * |B| ≤
      ((W : ℝ) / ((N : ℝ) * (N : ℝ))) * |A| * |B| := by
    have hdiv : (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ (W : ℝ) / ((N : ℝ) * (N : ℝ)) := by
      refine div_le_div_of_nonneg_left (le_of_lt hW_pos) (mul_pos hN_pos hN_pos) ?_
      exact mul_le_mul_of_nonneg_left hN_le_N1 (le_of_lt hN_pos)
    have hAB : 0 ≤ |A| * |B| := mul_nonneg (abs_nonneg A) (abs_nonneg B)
    calc ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * |A| * |B|
        = ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * (|A| * |B|) := mul_assoc _ _ _
      _ ≤ ((W : ℝ) / ((N : ℝ) * (N : ℝ))) * (|A| * |B|) := mul_le_mul_of_nonneg_right hdiv hAB
      _ = ((W : ℝ) / ((N : ℝ) * (N : ℝ))) * |A| * |B| := (mul_assoc _ _ _).symm
  have hstep2 :
      ((W : ℝ) / ((N : ℝ) * (N : ℝ))) * |A| * |B| =
      (1 / (W : ℝ)) * |((W : ℝ) / (N : ℝ)) * A| * |((W : ℝ) / (N : ℝ)) * B| := by
    have hWN_nonneg : 0 ≤ (W : ℝ) / (N : ℝ) := div_nonneg (le_of_lt hW_pos) (le_of_lt hN_pos)
    rw [abs_mul, abs_mul, abs_of_nonneg hWN_nonneg]
    field_simp [ne_of_gt hW_pos, ne_of_gt hN_pos]
  have hstep3 :
      (1 / (W : ℝ)) * |((W : ℝ) / (N : ℝ)) * A| * |((W : ℝ) / (N : ℝ)) * B| ≤
      (1 / (W : ℝ)) * (M₁ * M₂) := by
    have hprod : |((W : ℝ) / (N : ℝ)) * A| * |((W : ℝ) / (N : ℝ)) * B| ≤ M₁ * M₂ :=
      mul_le_mul hA_bound hB_bound (abs_nonneg _) (le_max_right C₁ 0)
    calc (1 / (W : ℝ)) * |((W : ℝ) / (N : ℝ)) * A| * |((W : ℝ) / (N : ℝ)) * B|
        = (1 / (W : ℝ)) * (|((W : ℝ) / (N : ℝ)) * A| * |((W : ℝ) / (N : ℝ)) * B|) := mul_assoc _ _ _
      _ ≤ (1 / (W : ℝ)) * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_left hprod (div_nonneg zero_le_one (le_of_lt hW_pos))
  have hstep4 : (1 / (W : ℝ)) * (M₁ * M₂) < ε := by
    have hW_gt : M₁ * M₂ / ε < (W : ℝ) := by
      simpa [W] using hWs
    have hM_lt : M₁ * M₂ < ε * (W : ℝ) := by
      have h := (div_lt_iff₀ hε).mp hW_gt
      linarith
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hW_pos]
    exact hM_lt
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
    (∑ n ∈ S, (T2 (n + m i₁) : ℂ)) *
    starRingEnd ℂ (∑ n ∈ S, (T1 (n + m i₂) : ℂ))‖ < ε
  rw [hnorm_eq]
  exact lt_of_le_of_lt (le_trans hstep1 (hstep2.le.trans hstep3)) hstep4

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H1_R1
