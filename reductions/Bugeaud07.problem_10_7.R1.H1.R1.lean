import OMAReductions.R_Bugeaud07_problem_10_7_R1

-- Reduction Bugeaud07.problem_10_7.R1.H1.R1 of step Bugeaud07.problem_10_7.R1.H1
-- Credit: @EN1AK

/-!
# Uniform confinement on an interval and choosing a non-Pisot point

The first hypothesis constructs a nondegenerate interval on which all power
fractional parts have one common confining interval.  Its length is measured
using the right endpoint, so it remains small enough at every point of the
interval.  The second hypothesis isolates the independent fact that Pisot
numbers do not fill a nondegenerate real interval.
-/

namespace OMA.R_Bugeaud07_problem_10_7_R1_H1_R1

/-- A nondegenerate interval of parameters with common power-fraction confinement. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ a b c : ℝ, M < a ∧ a < b ∧
    ∀ α ∈ Set.Icc a b, ∀ n : ℕ, 1 ≤ n →
      Int.fract (α ^ n) ∈ Set.Icc c (c + ε / (2 * b))

/-- Every nondegenerate real interval contains a number which is not Pisot. -/
def H2 : Prop :=
  ∀ a b : ℝ, a < b → ∃ α ∈ Set.Icc a b, ¬ IsPisot α

theorem main : H1 → H2 → OMA.R_Bugeaud07_problem_10_7_R1.H1 := by
  intro h1 h2 ε hε M
  obtain ⟨a, b, c, hMa, hab, hconf⟩ := h1 ε hε (max M 1)
  obtain ⟨α, hα, hαnp⟩ := h2 a b hab
  have h1a : 1 < a := (le_max_right M 1).trans_lt hMa
  have ha0 : 0 < a := zero_lt_one.trans h1a
  have hα0 : 0 < α := ha0.trans_le hα.1
  have hMα : M < α := ((le_max_left M 1).trans_lt hMa).trans_le hα.1
  have hlen : ε / (2 * b) ≤ ε / (2 * α) := by
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    nlinarith [hα.2]
  refine ⟨α, hMα, hαnp, c, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hconf α hα n hn
  exact ⟨hlo, by linarith⟩

end OMA.R_Bugeaud07_problem_10_7_R1_H1_R1
