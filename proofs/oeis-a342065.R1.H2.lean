import OMAReductions.R_oeis_a342065_R1
import Mathlib

/-! `X` and `2 X + 1` are irreducible (degree one); `y ^ 2 + y + 1 = 4 X ^ 2 + 6 X + 3` has no real
root; `y ^ 6 + y ^ 3 + 1` is the 9th cyclotomic polynomial `X ^ 6 + X ^ 3 + 1` (irreducible over `ℚ`)
transported by the automorphism `p(X) ↦ p(2 X + 1)`. No prime `r` divides all values: `t = 1` gives
`3 · 13 · 757`, and for `r ∈ {3, 13, 757}` the choice `t = 2` works. -/

namespace OMA.Helpers.A342065H2

open Polynomial

theorem cyc9 : cyclotomic 9 ℚ = X ^ 6 + X ^ 3 + 1 := by
  rw [show (9 : ℕ) = 3 ^ (1 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp [Finset.sum_range_succ]
  ring

theorem irr6 : Irreducible (((2 : ℚ[X]) * X + 1) ^ 6 + (2 * X + 1) ^ 3 + 1) := by
  have hc : Irreducible (cyclotomic 9 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  rw [cyc9] at hc
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have h := hc.map (algEquivCMulXAddC (2 : ℚ) 1)
  rw [algEquivCMulXAddC_apply] at h
  have e : (aeval (C (2 : ℚ) * X + C 1)) (X ^ 6 + X ^ 3 + 1 : ℚ[X]) =
      ((2 : ℚ[X]) * X + 1) ^ 6 + (2 * X + 1) ^ 3 + 1 := by
    simp only [map_add, map_pow, aeval_X, map_one, map_ofNat]
  rw [e] at h
  exact h

theorem irr2 : Irreducible (((2 : ℚ[X]) * X + 1) ^ 2 + (2 * X + 1) + 1) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have : (((2 : ℚ[X]) * X + 1) ^ 2 + (2 * X + 1) + 1).natDegree = 2 := by compute_degree!
    rw [this]; simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_mul, eval_X, eval_one, eval_ofNat] at hx
    nlinarith [sq_nonneg (2 * x + 1 + 1 / 2)]

theorem irr1 : Irreducible ((2 : ℚ[X]) * X + 1) := by
  apply irreducible_of_degree_eq_one
  compute_degree!

theorem nofix : ∀ r : ℕ, r.Prime → ∃ t : ℕ,
    let p := 2*t+1
    ¬ r ∣ t*p*(p^2+p+1)*(p^6+p^3+1) := by
  intro r hr
  by_cases h : r = 3 ∨ r = 13 ∨ r = 757
  · refine ⟨2, ?_⟩
    rcases h with rfl | rfl | rfl <;> norm_num
  · refine ⟨1, ?_⟩
    show ¬ r ∣ 1 * 3 * (3 ^ 2 + 3 + 1) * (3 ^ 6 + 3 ^ 3 + 1)
    intro hd
    rw [show 1 * 3 * (3 ^ 2 + 3 + 1) * (3 ^ 6 + 3 ^ 3 + 1) = 3 * (13 * 757) by norm_num] at hd
    have p757 : Nat.Prime 757 := by norm_num
    rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
    · exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h1))
    rcases (Nat.Prime.dvd_mul hr).mp h1 with h2 | h2
    · exact h (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h2)))
    · exact h (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr p757).mp h2)))

end OMA.Helpers.A342065H2

open OMA.Helpers.A342065H2 Polynomial in
theorem OMA.solution : OMA.R_oeis_a342065_R1.H2 := by
  refine ⟨?_, nofix⟩
  intro y
  exact ⟨irreducible_X, irr1, irr2, irr6⟩
