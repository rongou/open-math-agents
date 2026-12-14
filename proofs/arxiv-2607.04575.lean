import OMAStatements.S_arxiv_2607_04575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_04575.main := by
  intro pS hpS n hn μ hμ
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) with hNdef
  set z : ℝ := N + μ with hz
  set q : ℝ := 1 + 2 / N with hqdef
  have hz1 : 0 < z - 1 := by rw [hz]; linarith
  have hq : 0 < q := by rw [hqdef]; positivity
  set D : ℝ := z ^ 2 + 10 * z - 7 with hD
  have hD0 : 0 ≤ D := by rw [hD]; nlinarith
  set s : ℝ := Real.sqrt D with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = D := Real.sq_sqrt hD0
  set Φ : ℝ := (z - 1) * q ^ 2 - (z + 1) * q - 2 with hΦ
  have hL : (2 * (z - 1) * q - (z + 1)) ^ 2 - D = 4 * (z - 1) * Φ := by
    rw [hD, hΦ]; ring
  have hp : pS (N + μ) = (z + 1 + s) / (2 * (z - 1)) := by rw [hpS]
  have h2 : 0 < 2 * (z - 1) := by linarith
  have A : q ≤ pS (N + μ) ↔ Φ ≤ 0 := by
    rw [hp, le_div_iff₀ h2]
    constructor
    · intro h
      by_cases hL0 : 2 * (z - 1) * q - (z + 1) ≤ 0
      · rw [hΦ]; nlinarith
      · push Not at hL0
        have : (2 * (z - 1) * q - (z + 1)) ^ 2 ≤ s ^ 2 := by nlinarith
        nlinarith
    · intro h
      by_cases hL0 : 2 * (z - 1) * q - (z + 1) ≤ 0
      · nlinarith
      · push Not at hL0
        have : (2 * (z - 1) * q - (z + 1)) ^ 2 ≤ s ^ 2 := by nlinarith
        nlinarith
  have B : pS (N + μ) ≤ q ↔ 0 ≤ Φ := by
    rw [hp, div_le_iff₀ h2]
    constructor
    · intro h
      have hL0 : 0 ≤ 2 * (z - 1) * q - (z + 1) := by linarith
      have : s ^ 2 ≤ (2 * (z - 1) * q - (z + 1)) ^ 2 := by nlinarith
      nlinarith
    · intro h
      have hL0 : 0 < 2 * (z - 1) * q - (z + 1) := by
        have : 2 ≤ q * ((z - 1) * q - (z + 1)) := by rw [hΦ] at h; nlinarith
        have : 0 < (z - 1) * q - (z + 1) := by
          by_contra hc; push Not at hc; nlinarith
        nlinarith
      have : D ≤ (2 * (z - 1) * q - (z + 1)) ^ 2 := by nlinarith
      nlinarith
  have hN0 : 0 < N := by linarith
  have hΦμ : Φ = (2 * (N + 2) * μ - 2 * (N ^ 2 + N + 2)) / N ^ 2 := by
    rw [hΦ, hqdef, hz]; field_simp; ring
  have C : Φ ≤ 0 ↔ μ ≤ (N ^ 2 + N + 2) / (N + 2) := by
    rw [hΦμ, div_le_iff₀ (by positivity), zero_mul, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have C' : 0 ≤ Φ ↔ (N ^ 2 + N + 2) / (N + 2) ≤ μ := by
    rw [hΦμ, le_div_iff₀ (by positivity), zero_mul, div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  refine ⟨A.trans C, fun h => max_eq_left ((A.trans C).2 h), fun h => max_eq_right ?_⟩
  exact (B.trans C').2 h
