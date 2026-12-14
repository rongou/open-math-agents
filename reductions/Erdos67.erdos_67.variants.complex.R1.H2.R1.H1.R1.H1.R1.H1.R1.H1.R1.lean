import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1` (MRT Theorem A.2)

Following the proof of Theorem A.2 in Appendix A of Matomäki–Radziwiłł–Tao (arXiv:1503.05121): the
S-restricted short-interval mean square is bounded by
1. (`H1`) the **Parseval bound** used there (as in Matomäki–Radziwiłł, Lemma 14), and
2. (`H2`) **MRT Proposition A.3**, the mean-square bound for the Dirichlet polynomial of `1_S f`.
`main` checks the support and size conditions, identifies the Dirichlet polynomials, bounds the integral over
`|t| ≤ X/h` and the dyadic tail term, and collects the constants.
-/

open Finset

namespace OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- The Parseval bound in the proof of MRT Theorem A.2 (as in Matomäki–Radziwiłł Lemma 14, without the
subtracted long average), for complex `|a_n| ≤ 1` supported on `[X, 4X]`. -/
def H1 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X h : ℝ, X₁ ≤ X → 1 ≤ h → h ≤ X →
    ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ m : ℕ, ((m : ℝ) < X ∨ 4 * X < m) → a m = 0) → ∀ B : ℝ,
    (∀ T : ℝ, X / h ≤ T → (X / h) / T * ((∫ t in (-(2 * T))..(-T),
        ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) +
      ∫ t in T..(2 * T), ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) ≤ B) →
    (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ m ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, a m‖ ^ 2 ≤
      C * ((∫ t in (-(X / h))..(X / h),
        ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) + B)

/-- MRT Proposition A.3 (`η = 1/12`): the mean square of the Dirichlet polynomial of `f` restricted to the
numbers with typical factorization. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-! ## Glue -/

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

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨C₁, X₁₁, hC₁, hP1⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hP2⟩
  refine ⟨5 * C₁ * C₂, max P₀₂ 3, max (max X₁₁ X₁₂) (Real.exp 1), by positivity,
    fun X h P₁ Q₁ hX h3 hhX hP₀ hlogQ hPQ hQh hQX => ?_⟩
  intro S f hf1 hfm hfb M hM1 hMhyp
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXe : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hPP2 : P₀₂ ≤ P₁ := le_trans (le_max_left _ _) hP₀
  have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) hP₀
  have hL1 : 1 ≤ Real.log X := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have hh0 : 0 < h := by linarith
  have hhX' : h ≤ X := by
    have hs : Real.sqrt (Real.log X) ≤ Real.log X := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ Real.log X by linarith)
      have h1 : 1 ≤ Real.sqrt (Real.log X) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hL1
      nlinarith
    calc h ≤ Real.exp (Real.sqrt (Real.log X)) := hhX
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.2 hs
      _ = X := Real.exp_log hX0
  have hXh1 : 1 ≤ X / h := by rw [le_div_iff₀ hh0]; linarith
  have hlQ : 0 ≤ Real.log Q₁ := Real.log_nonneg (by linarith)
  set a : ℕ → ℂ := S.indicator f with ha
  have hab : ∀ m, ‖a m‖ ≤ 1 := fun m => by by_cases hm : m ∈ S <;> simp [ha, Set.indicator, hm, hfb m]
  have hsupp : ∀ m : ℕ, ((m : ℝ) < X ∨ 4 * X < m) → a m = 0 := by
    intro m hm
    have : m ∉ S := by
      intro hS
      rcases hm with hm | hm
      · exact absurd hS.1 (not_le.2 hm)
      · have := hS.2.1; linarith
    simp [ha, Set.indicator, this]
  set F : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))
    with hF
  have hAF : ∀ t : ℝ, ∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a m * (m : ℂ) ^ (-(1 + Complex.I * t)) = F t := by
    intro t
    simp only [hF, ha]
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
  set E := Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)
    with hE
  have hE0 : 0 ≤ E := by
    rw [hE]
    have : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlQ _
    have : 0 < P₁ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < Real.log X ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have : 0 ≤ Real.exp (-M) * M := by positivity
    positivity
  have hP2' : ∀ T, 1 ≤ T → ∫ t in (-T)..T, ‖F t‖ ^ 2 ≤ C₂ * (T / (X / Q₁) + 1) * E := by
    intro T hT
    have := hP2 X P₁ Q₁ T hX12 hPP2 hlogQ hPQ hQX hT
    exact this f hf1 hfm hfb M hM1 hMhyp
  have hQpos : 0 < Q₁ := by linarith
  have hI1 : ∫ t in (-(X / h))..(X / h), ‖F t‖ ^ 2 ≤ 2 * C₂ * E := by
    refine (hP2' (X / h) hXh1).trans ?_
    have : X / h / (X / Q₁) ≤ 1 := by
      rw [div_div_div_cancel_left' _ _ hX0.ne', div_le_one hh0]; exact hQh
    have hCE : 0 ≤ C₂ * E := by positivity
    nlinarith
  have hB : ∀ T, X / h ≤ T → (X / h) / T * ((∫ t in (-(2 * T))..(-T),
      ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) +
      ∫ t in T..(2 * T), ‖∑ m ∈ Finset.Icc ⌈X⌉₊ ⌊4 * X⌋₊, a m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) ≤
        3 * C₂ * E := by
    intro T hT
    simp only [hAF]
    have hT1 : 1 ≤ T := hXh1.trans hT
    have hTpos : 0 < T := by linarith
    have hsplit : (∫ t in (-(2 * T))..(-T), ‖F t‖ ^ 2) + (∫ t in T..(2 * T), ‖F t‖ ^ 2) ≤
        ∫ t in (-(2 * T))..(2 * T), ‖F t‖ ^ 2 := by
      have e1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hFc.intervalIntegrable (-(2 * T)) (-T)) (hFc.intervalIntegrable (-T) T)
      have e2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hFc.intervalIntegrable (-(2 * T)) T) (hFc.intervalIntegrable T (2 * T))
      have h0 : 0 ≤ ∫ t in (-T)..T, ‖F t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
      linarith
    have h2 := hP2' (2 * T) (by linarith)
    have hXh : 0 ≤ X / h / T := by positivity
    calc X / h / T * ((∫ t in (-(2 * T))..(-T), ‖F t‖ ^ 2) + ∫ t in T..(2 * T), ‖F t‖ ^ 2)
        ≤ X / h / T * (C₂ * (2 * T / (X / Q₁) + 1) * E) := by gcongr; exact hsplit.trans h2
      _ = C₂ * E * (2 * (Q₁ / h) + X / h / T) := by field_simp
      _ ≤ C₂ * E * (2 * 1 + 1) := by
          have hCE : 0 ≤ C₂ * E := by positivity
          have q1 : Q₁ / h ≤ 1 := by rw [div_le_one hh0]; exact hQh
          have q2 : X / h / T ≤ 1 := by rw [div_le_one hTpos]; exact hT
          gcongr
      _ = 3 * C₂ * E := by ring
  have hmain := hP1 X h hX11 (by linarith) hhX' a hab hsupp (3 * C₂ * E) hB
  simp only [hAF] at hmain
  have hER : E ≤ Real.exp (-M) * M + Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
      1 / Real.log X ^ (1 / 50 : ℝ) := by
    rw [hE]
    have : Real.log Q₁ ^ (1 / 3 : ℝ) ≤ Real.log h ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hlQ (Real.log_le_log (by linarith) hQh) (by norm_num)
    have : 0 < P₁ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have : Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) ≤ Real.log h ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
      gcongr
    linarith
  calc (1 / X) * ∫ x in X..(2 * X), ‖(1 / (h : ℂ)) * ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊, S.indicator f n‖ ^ 2
      ≤ C₁ * ((∫ t in (-(X / h))..(X / h), ‖F t‖ ^ 2) + 3 * C₂ * E) := hmain
    _ ≤ C₁ * (2 * C₂ * E + 3 * C₂ * E) := by gcongr
    _ = 5 * C₁ * C₂ * E := by ring
    _ ≤ _ := by
        have : 0 ≤ 5 * C₁ * C₂ := by positivity
        exact mul_le_mul_of_nonneg_left hER this

end OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
