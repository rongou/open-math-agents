import OMAReductions.R_Bugeaud08_problem_10_8_R1_H2_R1
import Mathlib

/-!
# Step `Bugeaud08.problem_10_8.R1.H2.R1.H1`

The unit-interval, integer-threshold form implies the `sInf` form.
* `distToNearestInt (q * ξ)` only depends on `Int.fract ξ`, because `q * ⌊ξ⌋` is an integer.
* A real constant `ε > 0` is replaced by the integer `k = ⌈1/ε⌉`.
* The set of values is bounded below by `0` and has elements below `1/m` for every `m ≥ 1`,
  so its infimum is `0`.
-/

namespace OMAStepBugeaudR1H2R1H1

theorem dshift (x : ℝ) (n : ℤ) : distToNearestInt (x + n) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_add_intCast]
  congr 1
  push_cast
  ring

theorem dfract (q : ℕ) (ξ : ℝ) :
    distToNearestInt (q * ξ) = distToNearestInt (q * Int.fract ξ) := by
  have h : (q : ℝ) * ξ = q * Int.fract ξ + ((q * ⌊ξ⌋ : ℤ) : ℝ) := by
    simp only [Int.fract]
    push_cast
    ring
  rw [h, dshift]

end OMAStepBugeaudR1H2R1H1

open OMAStepBugeaudR1H2R1H1 in
theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_R1_H2_R1.H1 := by
  intro h2 ξ p hp hbad
  obtain ⟨ε, hε, hεq⟩ := hbad
  set k : ℕ := ⌈1 / ε⌉₊ with hk
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.one_le_ceil_iff]
    positivity
  have hkε : 1 / ε ≤ (k : ℝ) := Nat.le_ceil _
  have hfin := h2 (Int.fract ξ) p (Int.fract_nonneg ξ) (Int.fract_lt_one ξ) hp
    ⟨k, hk1, fun q hq => by
      rw [← dfract]
      have h1 := hεq q hq
      calc (1 : ℝ) = 1 / ε * ε := by field_simp
        _ ≤ k * (q * distToNearestInt (q * ξ)) := mul_le_mul hkε h1 hε.le (by positivity)⟩
  set S : Set ℝ := {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧
      x = q * padicNorm p q * distToNearestInt (q * ξ)} with hS
  have hnn : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    rintro x ⟨q, -, rfl⟩
    have : (0 : ℝ) ≤ ((padicNorm p q : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    exact mul_nonneg (mul_nonneg (by positivity) this) (distToNearestInt_nonneg _)
  have hbdd : BddBelow S := ⟨0, hnn⟩
  apply le_antisymm _ (Real.sInf_nonneg hnn)
  by_contra hcon
  push_neg at hcon
  set m : ℕ := ⌈1 / sInf S⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmS : 1 / sInf S < (m : ℝ) := by
    rw [hm]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  obtain ⟨q, hq1, hqlt⟩ := hfin m hm1
  rw [← dfract] at hqlt
  have hmem : (q : ℝ) * ((padicNorm p q : ℚ) : ℝ) * distToNearestInt (q * ξ) ∈ S :=
    ⟨q, hq1, rfl⟩
  have hle := csInf_le hbdd hmem
  have h1 : (1 : ℝ) < m * sInf S := by
    rw [div_lt_iff₀ hcon] at hmS
    linarith
  have h2' : (m : ℝ) * sInf S ≤ m * ((q : ℝ) * ((padicNorm p q : ℚ) : ℝ) *
      distToNearestInt (q * ξ)) := mul_le_mul_of_nonneg_left hle (by positivity)
  linarith
