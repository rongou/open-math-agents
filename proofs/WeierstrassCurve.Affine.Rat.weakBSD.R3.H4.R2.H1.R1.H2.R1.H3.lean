import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1
import Mathlib

-- Proof of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2.R1.H3
-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2.R1.H3`

Factors `T^2 - a T + q = (T - r₁)(T - r₂)` over `ℂ` with `r₁ + r₂ = a`, `r₁ * r₂ = q`, and
`‖r₁‖ ≤ q`, `‖r₂‖ ≤ q` (using `1 ≤ q` and `|a| ≤ q` in both the complex-conjugate and real-root
regimes). Identifies `(x k : ℂ) = ∑ j ∈ Finset.range (k + 1), r₁ ^ j * r₂ ^ (k - j)` by induction
and applies the triangle inequality to conclude `|x k| ≤ (k + 1) * q ^ k`.
-/

private lemma symm_step (r₁ r₂ : ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 2), r₁ ^ j * r₂ ^ (k + 1 - j)) =
      r₁ * (∑ j ∈ Finset.range (k + 1), r₁ ^ j * r₂ ^ (k - j)) + r₂ ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_succ, pow_succ', mul_assoc]
  · simp

private lemma exists_roots_le {a q : ℝ} (hq : 1 ≤ q) (ha : |a| ≤ q) :
    ∃ r₁ r₂ : ℂ, r₁ + r₂ = (a : ℂ) ∧ r₁ * r₂ = (q : ℂ) ∧ ‖r₁‖ ≤ q ∧ ‖r₂‖ ≤ q := by
  have hq0 : 0 ≤ q := by linarith
  by_cases hdisc : a ^ 2 ≤ 4 * q
  · set s : ℝ := Real.sqrt (4 * q - a ^ 2)
    have hs : s ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨⟨a / 2, s / 2⟩, ⟨a / 2, -(s / 2)⟩, ?_, ?_, ?_, ?_⟩
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re]
        ring
      · simp only [Complex.add_im, Complex.ofReal_im]
        ring
    · apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]
        nlinarith [hs]
      · simp only [Complex.mul_im, Complex.ofReal_im]
        ring
    · have hsq : ‖(⟨a / 2, s / 2⟩ : ℂ)‖ ^ 2 = q := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        nlinarith [hs]
      nlinarith [hq0, norm_nonneg (⟨a / 2, s / 2⟩ : ℂ)]
    · have hsq : ‖(⟨a / 2, -(s / 2)⟩ : ℂ)‖ ^ 2 = q := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        nlinarith [hs]
      nlinarith [hq0, norm_nonneg (⟨a / 2, -(s / 2)⟩ : ℂ)]
  · push Not at hdisc
    set s : ℝ := Real.sqrt (a ^ 2 - 4 * q)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs : s ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
    have hs_le : s ≤ 2 * q - |a| := by
      have hsq : s ^ 2 ≤ (2 * q - |a|) ^ 2 := by
        have habs_sq : |a| ^ 2 = a ^ 2 := sq_abs a
        nlinarith [hq0, abs_nonneg a]
      nlinarith [abs_nonneg a, hs_nn]
    have ⟨ha1, ha2⟩ := abs_le.mp (le_refl |a|)
    refine ⟨(((a + s) / 2 : ℝ) : ℂ), (((a - s) / 2 : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
    · rw [← Complex.ofReal_add]
      congr 1
      ring
    · rw [← Complex.ofReal_mul]
      congr 1
      nlinarith [hs]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H3 := by
  intro a q x hq ha hx0 hx1 hrec k
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨r₁, r₂, hadd, hmul, hr1, hr2⟩ := exists_roots_le hq ha
  let y : ℕ → ℂ := fun n => ∑ j ∈ Finset.range (n + 1), r₁ ^ j * r₂ ^ (n - j)
  have hy_rec : ∀ n : ℕ, y (n + 2) = (a : ℂ) * y (n + 1) - (q : ℂ) * y n := by
    intro n
    have h1 : y (n + 2) = r₁ * y (n + 1) + r₂ * r₂ ^ (n + 1) := by
      rw [← pow_succ']
      exact symm_step r₁ r₂ (n + 1)
    have h2 : y (n + 1) = r₁ * y n + r₂ ^ (n + 1) := symm_step r₁ r₂ n
    rw [← hadd, ← hmul]
    linear_combination h1 - r₂ * h2
  have hxy : ∀ n : ℕ, (x n : ℂ) = y n ∧ (x (n + 1) : ℂ) = y (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [hx0, y]
      · change (x 1 : ℂ) = y 1
        simp only [hx1, y, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          pow_one, Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
        rw [← hadd, add_comm]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change (x (n + 2) : ℂ) = y (n + 2)
      rw [hrec n]
      push_cast
      rw [ih.1, ih.2, hy_rec n]
  have hxk : |x k| = ‖y k‖ := by
    rw [← (hxy k).1, Complex.norm_real, Real.norm_eq_abs]
  rw [hxk]
  calc
    ‖y k‖ ≤ ∑ j ∈ Finset.range (k + 1), ‖r₁ ^ j * r₂ ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), q ^ k := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [norm_mul, norm_pow, norm_pow]
      calc
        ‖r₁‖ ^ j * ‖r₂‖ ^ (k - j) ≤ q ^ j * q ^ (k - j) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr1 _)
            (pow_le_pow_left₀ (norm_nonneg _) hr2 _) (pow_nonneg (norm_nonneg _) _)
            (pow_nonneg hq0 _)
        _ = q ^ (j + (k - j)) := (pow_add q j (k - j)).symm
        _ = q ^ k := by rw [Nat.add_sub_of_le hjk]
    _ = ((k : ℝ) + 1) * q ^ k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
