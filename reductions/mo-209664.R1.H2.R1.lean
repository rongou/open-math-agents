import OMAReductions.R_mo_209664_R1
import Mathlib.Analysis.SpecificLimits.Basic

-- Source: reductions/mo-209664.R1.lean
/-! A rational point and inverse doubling reduce approximation to the integers. -/

namespace OMA.R_mo_209664_R1_H2_R1

open Filter Topology

private def Approach (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℤ), |(2 : ℝ) ^ n * x - z - y| < ε

private theorem approach_dyadic {x y : ℝ} (hy : Approach x y)
    {m : ℕ} {k : ℤ} (hk : (2 : ℝ) ^ m * y = k) : Approach x 0 := by
  intro ε hε
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨n, z, hn⟩ := hy (ε / 2 ^ m) (div_pos hε hp)
  refine ⟨n + m, (2 : ℤ) ^ m * z + k, ?_⟩
  have eq : (2 : ℝ) ^ (n + m) * x - (((2 : ℤ) ^ m * z + k : ℤ) : ℝ) - 0 =
      2 ^ m * (2 ^ n * x - z - y) := by
    rw [pow_add]
    push_cast
    rw [← hk]
    ring
  rw [eq, abs_mul, abs_of_pos hp, mul_comm]
  exact (lt_div_iff₀ hp).mp hn

private theorem approach_zero {x : ℝ} {q : ℚ} (start : Approach x (q : ℝ))
    (halve : ∀ r : ℚ, (¬ ∃ (m : ℕ) (k : ℤ), (2 : ℝ) ^ m * (r : ℝ) = k) →
      Approach x (r : ℝ) → Approach x ((r / 2 : ℚ) : ℝ)) : Approach x 0 := by
  by_contra noZero
  have each (m : ℕ) : Approach x ((q / 2 ^ m : ℚ) : ℝ) := by
    induction m with
    | zero => simpa only [pow_zero, div_one] using start
    | succ m ih =>
      have nd : ¬ ∃ (j : ℕ) (k : ℤ), (2 : ℝ) ^ j * ((q / 2 ^ m : ℚ) : ℝ) = k := by
        rintro ⟨j, k, hk⟩
        exact noZero (approach_dyadic ih hk)
      simpa only [pow_succ, div_div] using halve (q / 2 ^ m) nd ih
  have lim : Tendsto (fun m : ℕ => (q : ℝ) / 2 ^ m) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul (q : ℝ)
    simpa only [div_eq_mul_inv, one_mul, inv_pow, mul_zero] using h
  apply noZero
  intro ε hε
  have half : 0 < ε / 2 := by linarith
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp lim (ε / 2) half
  have small : |(q : ℝ) / 2 ^ m| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hm m le_rfl
  let y : ℝ := (q : ℝ) / 2 ^ m
  have near : Approach x y := by
    simpa only [y, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using each m
  obtain ⟨n, z, hn⟩ := near (ε / 2) half
  refine ⟨n, z, ?_⟩
  have eq : (2 : ℝ) ^ n * x - z - 0 = ((2 : ℝ) ^ n * x - z - y) + y := by ring
  rw [eq]
  exact (abs_add_le _ _).trans_lt (by linarith [show |y| < ε / 2 from small])

/-- At least one of the two orbits approaches a rational point modulo integers. -/
def H1 : Prop :=
  ∃ (x : ℝ) (q : ℚ), (x = Real.sqrt 3 - Real.sqrt 2 ∨ x = Real.sqrt 3 + Real.sqrt 2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℤ), |(2 : ℝ) ^ n * x - z - (q : ℝ)| < ε

/-- A nondyadic rational point in either orbit's closure can be halved
while staying in that orbit's closure. -/
def H2 : Prop :=
  let Near (x y : ℝ) :=
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℤ), |(2 : ℝ) ^ n * x - z - y| < ε
  ∀ (x : ℝ) (q : ℚ), (x = Real.sqrt 3 - Real.sqrt 2 ∨ x = Real.sqrt 3 + Real.sqrt 2) →
    (¬ ∃ (m : ℕ) (k : ℤ), (2 : ℝ) ^ m * (q : ℝ) = k) →
    Near x (q : ℝ) → Near x ((q / 2 : ℚ) : ℝ)

theorem main : H1 → H2 → OMA.R_mo_209664_R1.H2 := by
  rintro ⟨x, q, sign, near⟩ h
  have hz : Approach x 0 := approach_zero near (fun r nd hr => h x r sign nd hr)
  intro ε hε
  obtain ⟨n, z, hn⟩ := hz ε hε
  refine ⟨n, z, ?_⟩
  rcases sign with hx | hx
  · exact Or.inl (by simpa only [hx, sub_zero] using hn)
  · exact Or.inr (by simpa only [hx, sub_zero] using hn)

end OMA.R_mo_209664_R1_H2_R1
