import OMAStatements.S_mo_209236
import Mathlib

/-!
# Hexagonal minimum and resonances

A sum of two squares gives the exact minimum for the hexagonal wave.
For a general wave the natural split is whether the direction vectors
satisfy an integral relation. In its absence the expected density statement
would give the negative sum of absolute amplitudes as the infimum.
-/

namespace OMA.R_mo_209236_R1

open OMA.S_mo_209236

/-- Independent frequencies. Kronecker density should make all phases
simultaneously approach their individual minima. -/
def H1 : Prop :=
  ∀ N : ℕ, ∀ a θ φ : Fin N → ℝ,
    (¬ ∃ z : Fin N → ℤ, z ≠ 0 ∧
      (∑ i, (z i : ℝ) * Real.cos (θ i)) = 0 ∧
      (∑ i, (z i : ℝ) * Real.sin (θ i)) = 0) →
    bottom a θ φ = -(∑ i, |a i|)

/-- The remaining estimate for resonant directions. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ a θ φ : Fin N → ℝ,
    Function.Injective θ → (∀ i, θ i ∈ Set.Ico 0 Real.pi ∧ φ i ∈ Set.Ico 0 Real.pi) →
    (∑ i, a i ^ 2) = 1 →
    (∃ z : Fin N → ℤ, z ≠ 0 ∧
      (∑ i, (z i : ℝ) * Real.cos (θ i)) = 0 ∧
      (∑ i, (z i : ℝ) * Real.sin (θ i)) = 0) →
    bottom a θ φ ≤ -(Real.sqrt 3) / 2

section Helpers

private theorem triangle (u v : ℝ) :
    -(3 : ℝ) / 2 ≤ Real.cos u + Real.cos v + Real.cos (v - u) := by
  rw [Real.cos_sub]
  nlinarith [sq_nonneg (1 + Real.cos u + Real.cos v),
    sq_nonneg (Real.sin u + Real.sin v),
    Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v]

private theorem hex_min : IsLeast (Set.range hex) (-(Real.sqrt 3) / 2) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · refine ⟨(4 * Real.pi / 3, 0), ?_⟩
    have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have h2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
      rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      ring
    change (Real.cos (4 * Real.pi / 3) + Real.cos (4 * Real.pi / 3 / 2 + Real.sqrt 3 * 0 / 2) +
      Real.cos (-(4 * Real.pi / 3) / 2 + Real.sqrt 3 * 0 / 2)) / Real.sqrt 3 = _
    rw [mul_zero, zero_div, add_zero, add_zero,
      show 4 * Real.pi / 3 / 2 = 2 * Real.pi / 3 by ring,
      show -(4 * Real.pi / 3) / 2 = -(2 * Real.pi / 3) by ring,
      Real.cos_neg, h1, h2, div_eq_iff hs.ne']
    nlinarith
  · rintro _ ⟨x, rfl⟩
    unfold hex
    apply (le_div_iff₀ hs).2
    have h := triangle x.1 (x.1 / 2 + Real.sqrt 3 * x.2 / 2)
    rw [show x.1 / 2 + Real.sqrt 3 * x.2 / 2 - x.1 =
        -x.1 / 2 + Real.sqrt 3 * x.2 / 2 by ring] at h
    nlinarith

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_209236.main := by
  intro density resonant
  refine ⟨hex_min, ?_⟩
  intro N hN a θ φ inj angles unit
  by_cases rel : ∃ z : Fin N → ℤ, z ≠ 0 ∧
      (∑ i, (z i : ℝ) * Real.cos (θ i)) = 0 ∧
      (∑ i, (z i : ℝ) * Real.sin (θ i)) = 0
  · exact resonant N hN a θ φ inj angles unit rel
  rw [density N a θ φ rel]
  have bound : 1 ≤ ∑ i, |a i| := by
    rw [← unit]
    apply Finset.sum_le_sum
    intro i hi
    have h : a i ^ 2 ≤ 1 := by
      rw [← unit]
      exact Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) hi
    have hu : |a i| ≤ 1 := by nlinarith [sq_abs (a i), sq_nonneg (|a i| - 1)]
    nlinarith [sq_abs (a i), mul_nonneg (abs_nonneg (a i)) (sub_nonneg.mpr hu)]
  have sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (Real.sqrt 3 - 2)]

end OMA.R_mo_209236_R1
