import OMAReductions.R_oeis_a108897_R1
import Mathlib

/-! Each quadratic `a X ^ 2 + b X + c` is primitive (`gcd(b, c) = 1`), so by Gauss's lemma it is
irreducible over `ℤ` iff over `ℚ`; there a quadratic is irreducible iff it has no root, and a root
`x` would give `(2 a x + b) ^ 2 = b ^ 2 - 4 a c`, while the discriminants `8340` and `7860` are not
squares of rationals. -/

namespace OMA.Helpers.A108897H2

open Polynomial

theorem irr_quad (a b c : ℤ) (ha : a ≠ 0) (hprim : IsPrimitive (C a * X ^ 2 + C b * X + C c))
    (hdisc : ¬ IsSquare ((b ^ 2 - 4 * a * c : ℤ) : ℚ)) :
    Irreducible (C a * X ^ 2 + C b * X + C c) := by
  rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have hmap : (C a * X ^ 2 + C b * X + C c).map (algebraMap ℤ ℚ) =
      C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmap]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic (by exact_mod_cast ha)]
    simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    apply hdisc
    refine ⟨2 * a * x + b, ?_⟩
    push_cast
    linear_combination (-4 * (a : ℚ)) * hx

theorem prim (a b c : ℤ) (h : IsUnit (Int.gcd b c : ℤ) ∨ ∀ r : ℤ, r ∣ b → r ∣ c → IsUnit r) :
    IsPrimitive (C a * X ^ 2 + C b * X + C c) := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 := hr 0
  have h1 := hr 1
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h1
  norm_num at h0 h1
  rcases h with h | h
  · exact isUnit_of_dvd_unit (Int.dvd_coe_gcd h1 h0) h
  · exact h r h1 h0

theorem p1 : Irreducible ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31) := by
  have e : (60 : ℤ[X]) * X ^ 2 + 30 * X - 31 = C 60 * X ^ 2 + C 30 * X + C (-31) := by
    simp only [map_neg, map_ofNat] <;> ring
  rw [e]
  exact irr_quad 60 30 (-31) (by norm_num) (prim _ _ _ (Or.inl (by norm_num))) (by norm_num)

theorem p2 : Irreducible ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29) := by
  have e : (60 : ℤ[X]) * X ^ 2 + 30 * X - 29 = C 60 * X ^ 2 + C 30 * X + C (-29) := by
    simp only [map_neg, map_ofNat] <;> ring
  rw [e]
  exact irr_quad 60 30 (-29) (by norm_num) (prim _ _ _ (Or.inl (by norm_num))) (by norm_num)

theorem p3 : Irreducible ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59) := by
  have e : (60 : ℤ[X]) * X ^ 2 + 150 * X + 59 = C 60 * X ^ 2 + C 150 * X + C (59) := by
    simp only [map_neg, map_ofNat] <;> ring
  rw [e]
  exact irr_quad 60 150 (59) (by norm_num) (prim _ _ _ (Or.inl (by norm_num))) (by norm_num)

theorem p4 : Irreducible ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61) := by
  have e : (60 : ℤ[X]) * X ^ 2 + 150 * X + 61 = C 60 * X ^ 2 + C 150 * X + C (61) := by
    simp only [map_neg, map_ofNat] <;> ring
  rw [e]
  exact irr_quad 60 150 (61) (by norm_num) (prim _ _ _ (Or.inl (by norm_num))) (by norm_num)

end OMA.Helpers.A108897H2

open OMA.Helpers.A108897H2 in
theorem OMA.solution : OMA.R_oeis_a108897_R1.H2 := ⟨p1, p2, p3, p4⟩
