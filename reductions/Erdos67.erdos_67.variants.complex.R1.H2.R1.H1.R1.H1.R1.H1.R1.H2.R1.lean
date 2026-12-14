import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2` (Matomäki–Radziwiłł Theorem 3 for `f = 1`)

Following Section 10 of Matomäki–Radziwiłł, *Multiplicative functions in short intervals* (arXiv:1501.04585):
1. (`H1`) **Lemma 14** (Parseval bound) compares the short average with the average over `h₂ = X/(log X)^{1/5}`,
2. (`H2`) **Proposition 1** (for `f = 1`) bounds the resulting Dirichlet-polynomial mean squares,
3. (`H3`) the long-window density estimate (9.1) (Lemmas 9 and 10 for `f = 1`, windows inside `[X, 2X]`).
`main` proves the splitting `|u - w|² ≤ 2|u - v|² + 2|v - w|²`, the identification of the Dirichlet polynomials,
the dyadic tail bound, the boundary windows near `2X`, measurability/integrability, and the constants.
-/

open Finset

namespace OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Matomäki–Radziwiłł Lemma 14 (Parseval bound, arXiv:1501.04585), for real `|a_m| ≤ 1`. -/
def H1 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X h₁ : ℝ, X₁ ≤ X → 1 ≤ h₁ → h₁ ≤ X / Real.log X ^ (1 / 5 : ℝ) →
    ∀ a : ℕ → ℝ, (∀ m, |a m| ≤ 1) → ∀ B : ℝ,
    (∀ T : ℝ, X / h₁ ≤ T → (X / h₁) / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤ B) →
    (1 / X) * ∫ x in X..(2 * X),
        |(1 / h₁) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₁⌋₊, a m -
          (1 / (X / Real.log X ^ (1 / 5 : ℝ))) *
            ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + X / Real.log X ^ (1 / 5 : ℝ)⌋₊, a m| ^ 2 ≤
      C * (1 / Real.log X ^ (2 / 15 : ℝ) +
        (∫ t in (Real.log X ^ (1 / 15 : ℝ))..(X / h₁),
          ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) + B)

/-- Matomäki–Radziwiłł Proposition 1 for `f = 1`, `η = 1/12`: the mean square of the Dirichlet polynomial
of the numbers with typical factorization, away from `t = 0`. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → Real.log X ^ (1 / 15 : ℝ) ≤ T →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∫ t in (Real.log X ^ (1 / 15 : ℝ))..T,
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n *
          (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))

/-- Matomäki–Radziwiłł, (9.1) (Lemma 9 with Lemma 10, `f = 1`), for windows inside `[X, 2X]`: the numbers
with typical factorization have the expected density in every interval of length `≥ X / (log X)^{1/5}`. -/
def H3 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ x y : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → X ≤ x → x + y ≤ 2 * X →
    X / Real.log X ^ (1 / 5 : ℝ) ≤ y →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    |(1 / y) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊, S.indicator (fun _ => (1 : ℝ)) n -
        (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℝ)) n| ≤
      C / Real.log X ^ (1 / 21 : ℝ)

/-! ## Analytic helpers -/

lemma dirpoly_cont (I : Finset ℕ) (c : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) :
    Continuous (fun t : ℝ => ‖∑ m ∈ I, c m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finset_sum
  intro m hm
  apply Continuous.mul continuous_const
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hI m hm).ne'
  have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log m * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hm0]
  rw [this]
  fun_prop

lemma integral_sub_le (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) : ∫ t in b..c, g t ≤ ∫ t in a..c, g t := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable a b) (hg.intervalIntegrable b c)
  have h0 : 0 ≤ ∫ t in a..b, g t := intervalIntegral.integral_nonneg hab (fun t _ => hg0 t)
  linarith

lemma step3_meas (F : ℕ → ℕ → ℕ → ℝ) (h h' : ℝ) :
    Measurable (fun x : ℝ => F ⌈x⌉₊ ⌊x + h⌋₊ ⌊x + h'⌋₊) := by
  have h1 : Measurable (fun x : ℝ => (⌈x⌉₊, ⌊x + h⌋₊, ⌊x + h'⌋₊)) :=
    Nat.measurable_ceil.prodMk ((Nat.measurable_floor.comp (measurable_id.add_const h)).prodMk
      (Nat.measurable_floor.comp (measurable_id.add_const h')))
  exact (measurable_of_countable (fun p : ℕ × ℕ × ℕ => F p.1 p.2.1 p.2.2)).comp h1

lemma ii_of_meas_bound (G : ℝ → ℝ) (hG : Measurable G) (B X : ℝ) (hX : X ≤ 2 * X)
    (hb : ∀ x ∈ Set.Ioc X (2 * X), |G x| ≤ B) :
    IntervalIntegrable G MeasureTheory.volume X (2 * X) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX]
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc X (2 * X))) := ⟨by simp⟩
  refine MeasureTheory.Integrable.of_bound hG.aestronglyMeasurable B ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)

lemma X_asymp : ∃ Xa : ℝ, ∀ X : ℝ, Xa ≤ X → 0 < X ∧ 1 ≤ Real.log X ∧
    Real.exp (Real.sqrt (Real.log X)) ≤ X / Real.log X ^ (1 / 5 : ℝ) ∧
    Real.exp (Real.sqrt (Real.log X)) ≤ X / Real.log X ^ (1 / 15 : ℝ) := by
  refine ⟨Real.exp 16, fun X hX => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set x := Real.log X with hx
  have hx16 : 16 ≤ x := by rw [hx, ← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos _) hX
  have hx1 : 1 ≤ x := by linarith
  have hs : Real.sqrt x ≤ x / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hl : Real.log x ≤ x / 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < x / 2 by linarith)
    have e : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → Real.exp (Real.sqrt x) * x ^ r ≤ X := by
    intro r hr0 hr1
    have h1 : x ^ r = Real.exp (r * Real.log x) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    rw [h1, ← Real.exp_add, ← Real.exp_log hX0]
    apply Real.exp_le_exp.2
    have : r * Real.log x ≤ Real.log x := by
      have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
      nlinarith
    linarith
  have hpos : ∀ r : ℝ, 0 < x ^ r := fun r => Real.rpow_pos_of_pos (by linarith) r
  refine ⟨hX0, hx1, ?_, ?_⟩
  · rw [le_div_iff₀ (hpos _)]; exact key _ (by norm_num) (by norm_num)
  · rw [le_div_iff₀ (hpos _)]; exact key _ (by norm_num) (by norm_num)

lemma card_window (x h : ℝ) (hx : 0 ≤ x) (hh : 1 ≤ h) :
    |(((Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊).card : ℕ) : ℝ) / h - 1| ≤ 1 / h := by
  have hh0 : 0 < h := by linarith
  have hc1 : (x : ℝ) ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hf1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
  have hf2 : x + h - 1 < (⌊x + h⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hle : ⌈x⌉₊ ≤ ⌊x + h⌋₊ + 1 := by
    have : (⌈x⌉₊ : ℝ) < ⌊x + h⌋₊ + 1 + 1 := by linarith
    have h2 : ⌈x⌉₊ < ⌊x + h⌋₊ + 1 + 1 := by exact_mod_cast this
    have h3 : (⌈x⌉₊ : ℝ) ≤ ⌊x + h⌋₊ + 1 := by linarith
    exact_mod_cast h3
  rw [Nat.card_Icc]
  have hcast : (((⌊x + h⌋₊ + 1 - ⌈x⌉₊ : ℕ)) : ℝ) = ⌊x + h⌋₊ + 1 - ⌈x⌉₊ := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hcast, abs_le]
  constructor
  · rw [show -(1 / h) = (h - 1) / h - 1 by field_simp; ring]
    have : h - 1 ≤ (⌊x + h⌋₊ : ℝ) + 1 - ⌈x⌉₊ := by linarith
    have := div_le_div_of_nonneg_right this hh0.le
    linarith
  · rw [show 1 / h = (h + 1) / h - 1 by field_simp; ring]
    have : (⌊x + h⌋₊ : ℝ) + 1 - ⌈x⌉₊ ≤ h + 1 := by linarith
    have := div_le_div_of_nonneg_right this hh0.le
    linarith

lemma ind_sum_le (S : Set ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) :
    0 ≤ ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊, S.indicator (fun _ => (1 : ℝ)) n ∧
    ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊, S.indicator (fun _ => (1 : ℝ)) n ≤ 2 * y := by
  have hy0 : 0 < y := by linarith
  have hc := card_window x y hx hy
  rw [abs_le] at hc
  have hcard : (((Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊).card : ℕ) : ℝ) ≤ y + 1 := by
    have := hc.2
    rw [div_sub_one hy0.ne', div_le_div_iff_of_pos_right hy0] at this
    linarith
  constructor
  · exact Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun _ _ => zero_le_one) n
  · calc ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊, S.indicator (fun _ => (1 : ℝ)) n
        ≤ ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => by by_cases hn : n ∈ S <;> simp [Set.indicator, hn]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ y + 1 := hcard
      _ ≤ 2 * y := by linarith

lemma I2_bound (S : Set ℕ) (X h₂ D K : ℝ) (hX : 0 < X) (hh₂ : 1 ≤ h₂) (hh₂X : h₂ ≤ X)
    (hD : 0 ≤ D ∧ D ≤ 2) (hK : 0 ≤ K)
    (hL3 : ∀ x, X ≤ x → x + h₂ ≤ 2 * X →
      |(1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ≤ K) :
    ∫ x in X..(2 * X), |(1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2
      ≤ X * K ^ 2 + 4 * h₂ := by
  have hh₂0 : 0 < h₂ := by linarith
  set g : ℝ → ℝ := fun x => |(1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2
    with hg
  have hgb : ∀ x, 0 ≤ x → g x ≤ 4 := by
    intro x hx
    obtain ⟨b1, b2⟩ := ind_sum_le S x h₂ hx hh₂
    have c1 : 0 ≤ (1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n := by positivity
    have c2 : (1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n ≤ 2 := by
      calc (1 / h₂) * _ ≤ (1 / h₂) * (2 * h₂) := by gcongr
        _ = 2 := by field_simp
    simp only [hg]
    rw [sq_abs]
    nlinarith [hD.1, hD.2]
  have hmeas : Measurable g := by
    have := step3_meas (fun a b _ => |(1 / h₂) * ∑ n ∈ Finset.Icc a b, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2)
      h₂ 0
    exact this
  have hii : IntervalIntegrable g MeasureTheory.volume X (2 * X) :=
    ii_of_meas_bound g hmeas 4 X (by linarith) (fun x hx => by
      rw [abs_of_nonneg (by positivity)]; exact hgb x (by linarith [hx.1]))
  set c := 2 * X - h₂ with hc
  have hXc : X ≤ c := by linarith
  have hc2 : c ≤ 2 * X := by linarith
  have hii1 : IntervalIntegrable g MeasureTheory.volume X c :=
    hii.mono_set (by rw [Set.uIcc_of_le hXc, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl hc2)
  have hii2 : IntervalIntegrable g MeasureTheory.volume c (2 * X) :=
    hii.mono_set (by rw [Set.uIcc_of_le hc2, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc hXc le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
  have h1 : ∫ x in X..c, g x ≤ ∫ x in X..c, K ^ 2 := by
    refine intervalIntegral.integral_mono_on hXc hii1 intervalIntegrable_const ?_
    intro x hx
    simp only [hg]
    rw [sq_abs]
    have := hL3 x hx.1 (by linarith [hx.2])
    have h0 := abs_nonneg ((1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D)
    nlinarith [sq_abs ((1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D)]
  have h2 : ∫ x in c..(2 * X), g x ≤ ∫ x in c..(2 * X), (4 : ℝ) := by
    refine intervalIntegral.integral_mono_on hc2 hii2 intervalIntegrable_const ?_
    intro x hx
    exact hgb x (by linarith [hx.1])
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  have : (c - X) * K ^ 2 ≤ X * K ^ 2 := by
    have : c - X ≤ X := by linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg K)
  have : (2 * X - c) * 4 = 4 * h₂ := by rw [hc]; ring
  linarith

lemma k2_final (C₁ C₂ C₃ E R l15 lK l5 l50 : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hE : 0 ≤ E)
    (h15 : l15 ≤ l50) (hK : lK ≤ l50) (h5 : l5 ≤ l50) (hER : E ≤ R) (h50 : l50 ≤ R) :
    2 * (C₁ * (l15 + 2 * C₂ * E + 3 * C₂ * E)) + 2 * (C₃ ^ 2 * lK + 4 * l5) ≤
      (2 * C₁ + 10 * C₁ * C₂ + 2 * C₃ ^ 2 + 8) * R := by
  have a1 : C₁ * l15 ≤ C₁ * R := mul_le_mul_of_nonneg_left (h15.trans h50) hC₁
  have a2 : C₁ * C₂ * E ≤ C₁ * C₂ * R := mul_le_mul_of_nonneg_left hER (mul_nonneg hC₁ hC₂)
  have a3 : C₃ ^ 2 * lK ≤ C₃ ^ 2 * R := mul_le_mul_of_nonneg_left (hK.trans h50) (sq_nonneg _)
  have a4 : l5 ≤ R := h5.trans h50
  nlinarith

lemma sq_split (u v w : ℝ) : |u - w| ^ 2 ≤ 2 * |u - v| ^ 2 + 2 * |v - w| ^ 2 := by
  rw [sq_abs, sq_abs, sq_abs]; nlinarith [sq_nonneg (u - 2 * v + w)]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C₁, X₁₁, hC₁, hL1⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hL2⟩ ⟨C₃, P₀₃, X₁₃, hC₃, hL3⟩
  obtain ⟨Xa, hXa⟩ := X_asymp
  refine ⟨2 * C₁ + 10 * C₁ * C₂ + 2 * C₃ ^ 2 + 8, max (max P₀₂ P₀₃) 3, max (max X₁₁ X₁₂) (max X₁₃ Xa),
    by positivity, fun X h P₁ Q₁ hX h3 hhX hP₀ hlogQ hPQ hQh hQX => ?_⟩
  intro S
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX13 : X₁₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  obtain ⟨hX0, ha1, ha2, ha3⟩ := hXa X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
  have hP2 : P₀₂ ≤ P₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀
  have hP3 : P₀₃ ≤ P₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
  have hP3' : 3 ≤ P₁ := le_trans (le_max_right _ _) hP₀
  set L := Real.log X with hLdef
  set h₂ := X / L ^ (1 / 5 : ℝ) with hh₂
  set T₀ := L ^ (1 / 15 : ℝ) with hT₀
  set E := Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / L ^ (1 / 50 : ℝ) with hE
  set a : ℕ → ℝ := S.indicator (fun _ => (1 : ℝ)) with ha
  have hh0 : 0 < h := by linarith
  have hhh₂ : h ≤ h₂ := hhX.trans ha2
  have hL1p : ∀ r : ℝ, 1 ≤ L ^ r ∨ r < 0 := fun r => by
    rcases lt_or_ge r 0 with hr | hr
    · exact Or.inr hr
    · exact Or.inl (Real.one_le_rpow ha1 hr)
  have hT₀pos : 0 < T₀ := Real.rpow_pos_of_pos (by linarith) _
  have hT0 : T₀ ≤ X / h := by
    have h1 : h ≤ X / T₀ := hhX.trans ha3
    rw [le_div_iff₀ hh0]; rw [le_div_iff₀ hT₀pos] at h1; linarith
  have hlQ : 0 ≤ Real.log Q₁ := Real.log_nonneg (by linarith)
  have hE0 : 0 ≤ E := by
    rw [hE]
    have : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlQ _
    have : 0 < P₁ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < L ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  -- the Dirichlet polynomial
  set F : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n *
    (n : ℂ) ^ (-(1 + Complex.I * t)) with hF
  have hterm : ∀ m, ((a m : ℝ) : ℂ) = S.indicator (fun _ => (1 : ℂ)) m := by
    intro m; by_cases hm : m ∈ S <;> simp [ha, Set.indicator, hm]
  have hAF : ∀ t : ℝ, ∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t)) = F t := by
    intro t
    simp only [hF, hterm]
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      exact ⟨hm.1, le_trans hm.2 (Nat.floor_le_floor (by linarith))⟩
    · intro m hm hm'
      have : m ∉ S := by
        intro hS
        apply hm'
        simp only [Finset.mem_Icc] at hm ⊢
        exact ⟨hm.1, Nat.le_floor hS.2.1⟩
      simp [Set.indicator, this]
  have hFc : Continuous (fun t : ℝ => ‖F t‖ ^ 2) := by
    simp only [hF]
    refine dirpoly_cont _ _ (fun m hm => ?_)
    simp only [Finset.mem_Icc] at hm
    have : 1 ≤ ⌈X⌉₊ := Nat.one_le_ceil_iff.2 hX0
    omega
  have hL2' : ∀ T, T₀ ≤ T → ∫ t in T₀..T, ‖F t‖ ^ 2 ≤ C₂ * (T / (X / Q₁) + 1) * E := by
    intro T hT
    have := hL2 X P₁ Q₁ T hX12 hP2 hlogQ hPQ hQX hT
    exact this
  have hQ1pos : 0 < Q₁ := by linarith
  have hI1a : ∫ t in T₀..(X / h), ‖F t‖ ^ 2 ≤ 2 * C₂ * E := by
    refine (hL2' (X / h) hT0).trans ?_
    have : X / h / (X / Q₁) ≤ 1 := by
      rw [div_div_div_cancel_left' _ _ hX0.ne', div_le_one hh0]; exact hQh
    have hCE : 0 ≤ C₂ * E := by positivity
    nlinarith
  have hB : ∀ T, X / h ≤ T → (X / h) / T * ∫ t in T..(2 * T),
      ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, (a m : ℂ) * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤ 3 * C₂ * E := by
    intro T hT
    simp only [hAF]
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
    have h1 : ∫ t in T..(2 * T), ‖F t‖ ^ 2 ≤ ∫ t in T₀..(2 * T), ‖F t‖ ^ 2 :=
      integral_sub_le _ hFc (fun t => by positivity) T₀ T (2 * T) (hT0.trans hT) (by linarith)
    have h2 := hL2' (2 * T) (by linarith [hT0.trans hT])
    have hXh : 0 ≤ X / h / T := by positivity
    calc X / h / T * ∫ t in T..(2 * T), ‖F t‖ ^ 2 ≤ X / h / T * (C₂ * (2 * T / (X / Q₁) + 1) * E) := by
          gcongr; exact h1.trans h2
      _ = C₂ * E * (2 * (Q₁ / h) + X / h / T) := by field_simp
      _ ≤ C₂ * E * (2 * 1 + 1) := by
          have hCE : 0 ≤ C₂ * E := by positivity
          have q1 : Q₁ / h ≤ 1 := by rw [div_le_one hh0]; exact hQh
          have q2 : X / h / T ≤ 1 := by rw [div_le_one hTpos]; exact hT
          gcongr
      _ = 3 * C₂ * E := by ring
  have hI1 := hL1 X h hX11 (by linarith) hhh₂ a (fun m => by
    by_cases hm : m ∈ S <;> simp [ha, Set.indicator, hm]) (3 * C₂ * E) hB
  simp only [hAF] at hI1
  -- the long-window term
  set D := (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℝ)) n with hD
  have hh₂1 : 1 ≤ h₂ := by linarith
  have hL5 : 1 ≤ L ^ (1 / 5 : ℝ) := Real.one_le_rpow ha1 (by norm_num)
  have hh₂X : h₂ ≤ X := by rw [hh₂, div_le_iff₀ (by linarith)]; nlinarith
  have hDb : 0 ≤ D ∧ D ≤ 2 := by
    obtain ⟨b1, b2⟩ := ind_sum_le S X X hX0.le (by linarith)
    rw [show X + X = 2 * X by ring] at b1 b2
    refine ⟨by rw [hD]; positivity, ?_⟩
    rw [hD]
    calc (1 / X) * _ ≤ (1 / X) * (2 * X) := by gcongr
      _ = 2 := by field_simp
  set K := C₃ / L ^ (1 / 21 : ℝ) with hK
  have hK0 : 0 ≤ K := by
    have : 0 < L ^ (1 / 21 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hI2 := I2_bound S X h₂ D K hX0 hh₂1 hh₂X hDb hK0 (fun x hx hxh => by
    have := hL3 X P₁ Q₁ x h₂ hX13 hP3 hlogQ hPQ hQX hx hxh le_rfl
    exact this)
  -- pointwise combination and integration
  set g : ℝ → ℝ := fun x => |(1 / h) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2
    with hgdef
  set g₁ : ℝ → ℝ := fun x => |(1 / h) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m -
      (1 / h₂) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, a m| ^ 2 with hg1def
  set g₂ : ℝ → ℝ := fun x => |(1 / h₂) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h₂⌋₊, S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2
    with hg2def
  have hbnd : ∀ y, 1 ≤ y → ∀ x, 0 ≤ x →
      0 ≤ (1 / y) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊, S.indicator (fun _ => (1 : ℝ)) n ∧
      (1 / y) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + y⌋₊, S.indicator (fun _ => (1 : ℝ)) n ≤ 2 := by
    intro y hy x hx
    obtain ⟨b1, b2⟩ := ind_sum_le S x y hx hy
    have hy0 : 0 < y := by linarith
    refine ⟨by positivity, ?_⟩
    calc (1 / y) * _ ≤ (1 / y) * (2 * y) := by gcongr
      _ = 2 := by field_simp
  have hgi : IntervalIntegrable g MeasureTheory.volume X (2 * X) :=
    ii_of_meas_bound g (step3_meas (fun a b _ => |(1 / h) * ∑ n ∈ Finset.Icc a b,
      S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2) h 0) 4 X (by linarith) (fun x hx => by
        obtain ⟨c1, c2⟩ := hbnd h (by linarith) x (by linarith [hx.1])
        rw [hgdef]; dsimp only
        rw [abs_of_nonneg (by positivity), sq_abs]; nlinarith [hDb.1, hDb.2])
  have hg1i : IntervalIntegrable g₁ MeasureTheory.volume X (2 * X) :=
    ii_of_meas_bound g₁ (step3_meas (fun a b c => |(1 / h) * ∑ m ∈ Finset.Icc a b, S.indicator (fun _ => (1 : ℝ)) m -
      (1 / h₂) * ∑ m ∈ Finset.Icc a c, S.indicator (fun _ => (1 : ℝ)) m| ^ 2) h h₂) 4 X (by linarith) (fun x hx => by
        obtain ⟨c1, c2⟩ := hbnd h (by linarith) x (by linarith [hx.1])
        obtain ⟨d1, d2⟩ := hbnd h₂ hh₂1 x (by linarith [hx.1])
        rw [hg1def, ha]; dsimp only
        rw [abs_of_nonneg (by positivity), sq_abs]; nlinarith)
  have hg2i : IntervalIntegrable g₂ MeasureTheory.volume X (2 * X) :=
    ii_of_meas_bound g₂ (step3_meas (fun a b _ => |(1 / h₂) * ∑ n ∈ Finset.Icc a b,
      S.indicator (fun _ => (1 : ℝ)) n - D| ^ 2) h₂ 0) 4 X (by linarith) (fun x hx => by
        obtain ⟨c1, c2⟩ := hbnd h₂ hh₂1 x (by linarith [hx.1])
        rw [hg2def]; dsimp only
        rw [abs_of_nonneg (by positivity), sq_abs]; nlinarith [hDb.1, hDb.2])
  have hpt : ∀ x ∈ Set.Icc X (2 * X), g x ≤ 2 * g₁ x + 2 * g₂ x := by
    intro x _
    rw [hgdef, hg1def, hg2def, ha]
    exact sq_split _ _ _
  have hint : ∫ x in X..(2 * X), g x ≤ 2 * (∫ x in X..(2 * X), g₁ x) + 2 * (∫ x in X..(2 * X), g₂ x) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith) hgi ((hg1i.const_mul 2).add (hg2i.const_mul 2)) hpt
    rw [intervalIntegral.integral_add (hg1i.const_mul 2) (hg2i.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    exact h1
  have hI1' : (1 / X) * ∫ x in X..(2 * X), g₁ x ≤
      C₁ * (1 / L ^ (2 / 15 : ℝ) + (∫ t in T₀..(X / h), ‖F t‖ ^ 2) + 3 * C₂ * E) := hI1
  have hI2' : ∫ x in X..(2 * X), g₂ x ≤ X * K ^ 2 + 4 * h₂ := hI2
  have hLpos : 0 < L := by linarith
  have hrp : ∀ r : ℝ, 0 < L ^ r := fun r => Real.rpow_pos_of_pos hLpos r
  have hcmp : ∀ r : ℝ, 1 / 50 ≤ r → 1 / L ^ r ≤ 1 / L ^ (1 / 50 : ℝ) := fun r hr =>
    one_div_le_one_div_of_le (hrp _) (Real.rpow_le_rpow_of_exponent_le ha1 hr)
  have hK2 : K ^ 2 = C₃ ^ 2 * (1 / L ^ (2 / 21 : ℝ)) := by
    rw [hK, div_pow, ← Real.rpow_natCast (L ^ (1 / 21 : ℝ)), ← Real.rpow_mul hLpos.le]; norm_num; ring
  have hh₂X' : h₂ / X = 1 / L ^ (1 / 5 : ℝ) := by rw [hh₂]; field_simp
  have hER : E ≤ Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / L ^ (1 / 50 : ℝ) := by
    rw [hE]
    have : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ Real.log h ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hlQ (Real.log_le_log (by linarith) hQh) (by norm_num)
    have : 0 < P₁ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    gcongr
  have h50R : 1 / L ^ (1 / 50 : ℝ) ≤ Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / L ^ (1 / 50 : ℝ) := by
    have : 0 ≤ Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) :=
      div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.rpow_nonneg (by linarith) _)
    linarith
  have hfin := k2_final C₁ C₂ C₃ E _ (1 / L ^ (2 / 15 : ℝ)) (1 / L ^ (2 / 21 : ℝ)) (1 / L ^ (1 / 5 : ℝ))
    (1 / L ^ (1 / 50 : ℝ)) hC₁.le hC₂.le hE0 (hcmp _ (by norm_num)) (hcmp _ (by norm_num))
    (hcmp _ (by norm_num)) hER h50R
  calc (1 / X) * ∫ x in X..(2 * X), g x ≤ (1 / X) * (2 * (∫ x in X..(2 * X), g₁ x) + 2 * (∫ x in X..(2 * X), g₂ x)) := by
        gcongr
    _ = 2 * ((1 / X) * ∫ x in X..(2 * X), g₁ x) + 2 * ((1 / X) * ∫ x in X..(2 * X), g₂ x) := by ring
    _ ≤ 2 * (C₁ * (1 / L ^ (2 / 15 : ℝ) + 2 * C₂ * E + 3 * C₂ * E)) + 2 * (C₃ ^ 2 * (1 / L ^ (2 / 21 : ℝ)) + 4 * (1 / L ^ (1 / 5 : ℝ))) := by
        have e1 : C₁ * (1 / L ^ (2 / 15 : ℝ) + (∫ t in T₀..(X / h), ‖F t‖ ^ 2) + 3 * C₂ * E) ≤
            C₁ * (1 / L ^ (2 / 15 : ℝ) + 2 * C₂ * E + 3 * C₂ * E) := by gcongr
        have e2 : (1 / X) * ∫ x in X..(2 * X), g₂ x ≤ C₃ ^ 2 * (1 / L ^ (2 / 21 : ℝ)) + 4 * (1 / L ^ (1 / 5 : ℝ)) := by
          calc (1 / X) * ∫ x in X..(2 * X), g₂ x ≤ (1 / X) * (X * K ^ 2 + 4 * h₂) := by gcongr
            _ = K ^ 2 + 4 * (h₂ / X) := by field_simp
            _ = _ := by rw [hK2, hh₂X']
        linarith
    _ ≤ _ := hfin

end OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
