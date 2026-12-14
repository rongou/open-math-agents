import OMAReductions.R_arxiv_2603_29973_R1
import Mathlib

/-! Geometric comparison for the value and first moment of the first series. -/

-- Source: reductions/arxiv-2603.29973.R1.lean
namespace OMA.R_arxiv_2603_29973_R1_H1_R1

open OMA.S_arxiv_2603_29973

private noncomputable def U : ℕ → ℝ :=
  term 0 1 1 (-12) 8 (-3) ((76 : ℝ) ^ 2)

private noncomputable def M (k : ℕ) : ℝ := (k : ℝ) * U k

private noncomputable def ratio : ℝ := 4 * 8 * 12 ^ 2 / 76 ^ 2

private lemma majorant (h1 : ∀ k : ℕ, |(trinomial k 1 (-12) : ℝ)| ≤ 8 ^ k)
    (h2 : ∀ k : ℕ, |(trinomial (2 * k) 8 (-3) : ℝ)| ≤ 12 ^ (2 * k)) (k : ℕ) : ‖U k‖ ≤ ratio ^ k := by
  have hc : (Nat.choose (2 * k) k : ℝ) ≤ 4 ^ k := by
    calc
      _ ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast Nat.choose_le_two_pow (2 * k) k
      _ = 4 ^ k := by rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hd : (0 : ℝ) < ((76 : ℝ) ^ 2) ^ k := by positivity
  simp only [U, term, Int.cast_zero, Int.cast_one, zero_mul, zero_add, one_mul, Real.norm_eq_abs]
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hd]
  calc
    _ ≤ 4 ^ k * 8 ^ k * 12 ^ (2 * k) / ((76 : ℝ) ^ 2) ^ k := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact mul_le_mul (mul_le_mul hc (h1 k) (abs_nonneg _) (by positivity))
        (h2 k) (abs_nonneg _) (by positivity)
    _ = ratio ^ k := by rw [ratio, div_pow, mul_pow, mul_pow, pow_mul (12 : ℝ) 2 k]

private lemma convergence (h1 : ∀ k : ℕ, |(trinomial k 1 (-12) : ℝ)| ≤ 8 ^ k)
    (h2 : ∀ k : ℕ, |(trinomial (2 * k) 8 (-3) : ℝ)| ≤ 12 ^ (2 * k)) : Summable U ∧ Summable M := by
  have h0 : 0 ≤ ratio := by unfold ratio; positivity
  have hr : ratio < 1 := by norm_num [ratio]
  have hn : ‖ratio‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hr
  have hm : Summable (fun k : ℕ => (k : ℝ) * ratio ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  refine ⟨(summable_geometric_of_lt_one h0 hr).of_norm_bounded (majorant h1 h2), ?_⟩
  apply hm.of_norm_bounded
  intro k
  rw [M, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (majorant h1 h2 k) (Nat.cast_nonneg k)

private lemma split_term (k : ℕ) :
    term 24 5 1 (-12) 8 (-3) ((76 : ℝ) ^ 2) k = 24 * M k + 5 * U k := by
  unfold M U term
  push_cast
  ring

/-- The unsigned polynomial at 3 gives the candidate bound (9 + 3 + 12) / 3. -/
def H1 : Prop :=
  ∀ k : ℕ, |(trinomial k 1 (-12) : ℝ)| ≤ 8 ^ k

/-- At 2 the corresponding unsigned bound is (4 + 16 + 3) / 2, below 12. -/
def H2 : Prop :=
  ∀ k : ℕ, |(trinomial (2 * k) 8 (-3) : ℝ)| ≤ 12 ^ (2 * k)

/-- The remaining evaluation of the value and its first moment. -/
def H3 : Prop :=
  let u := term 0 1 1 (-12) 8 (-3) ((76 : ℝ) ^ 2)
  24 * (∑' k : ℕ, (k : ℝ) * u k) + 5 * (∑' k : ℕ, u k) =
    Real.sqrt (38 * (120 + 73 * Real.sqrt 3)) / (6 * Real.pi)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_29973_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨hu, hm⟩ := convergence h1 h2
  change 24 * tsum M + 5 * tsum U =
    Real.sqrt (38 * (120 + 73 * Real.sqrt 3)) / (6 * Real.pi) at h3
  have hs := (hm.hasSum.mul_left (24 : ℝ)).add (hu.hasSum.mul_left (5 : ℝ))
  rw [h3] at hs
  unfold OMA.R_arxiv_2603_29973_R1.H1
  exact hs.congr_fun split_term

end OMA.R_arxiv_2603_29973_R1_H1_R1
