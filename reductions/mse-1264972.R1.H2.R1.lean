import OMAReductions.R_mse_1264972_R1
import Mathlib

/-!
Separate the one-variable transcendence of a cosine at an irrational
quadratic multiple of π from the additional independence needed with π.
A rational normalized cotangent would annihilate a polynomial whose
value at (1,1) is one.
-/
-- Source: reductions/mse-1264972.R1.lean
namespace OMA.R_mse_1264972_R1_H2_R1

private theorem sin_ne {x : ℝ} (hx : Irrational x) :
    Real.sin (Real.pi * x) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  rw [mul_comm] at hn
  have e : x = (n : ℝ) := mul_left_cancel₀ Real.pi_ne_zero hn.symm
  apply hx.ne_rat (n : ℚ)
  simpa using e

open MvPolynomial in
private theorem exclude (m : ℕ) (hm : 0 < m) (hx : Irrational (Real.sqrt m))
    (hi : AlgebraicIndependent ℚ
      (![Real.pi, Real.cos (Real.pi * Real.sqrt m)] : Fin 2 → ℝ)) :
    Irrational (Real.pi * Real.cot (Real.pi * Real.sqrt m) / Real.sqrt m) := by
  rintro ⟨q, hq⟩
  let t := Real.sqrt m
  let s := Real.sin (Real.pi * t)
  let c := Real.cos (Real.pi * t)
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  have hs : s ≠ 0 := sin_ne hx
  rw [Real.cot_eq_cos_div_sin] at hq
  change (q : ℝ) = Real.pi * (c / s) / t at hq
  have e : (q : ℝ) * t * s = Real.pi * c := by
    rw [hq, div_mul_cancel₀ _ ht, mul_assoc, div_mul_cancel₀ _ hs]
  have ht2 : t ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hs2 : 1 - c ^ 2 = s ^ 2 :=
    (sub_eq_iff_eq_add.mpr (Real.sin_sq_add_cos_sq (Real.pi * t)).symm)
  let P : MvPolynomial (Fin 2) ℚ :=
    X 0 ^ 2 * X 1 ^ 2 - C ((m : ℚ) * q ^ 2) * (1 - X 1 ^ 2)
  have hp : P = 0 := hi.eq_zero_of_aeval_eq_zero P (by
    simp [P]
    change Real.pi ^ 2 * c ^ 2 - (m : ℝ) * (q : ℝ) ^ 2 * (1 - c ^ 2) = 0
    rw [← ht2, hs2, ← mul_pow, ← e]
    ring)
  have bad := congrArg (eval (fun _ => (1 : ℚ))) hp
  norm_num [P] at bad

/-- The cosine form of the Gelfond-Schneider input for real quadratic arguments. -/
def H1 : Prop := ∀ x : ℝ, Irrational x → IsAlgebraic ℚ x →
  Transcendental ℚ (Real.cos (Real.pi * x))

/-- Joint independence in the case of a transcendental cosine. -/
def H2 : Prop := ∀ m : ℕ, 0 < m →
  Transcendental ℚ (Real.cos (Real.pi * Real.sqrt m)) →
  AlgebraicIndependent ℚ (![Real.pi, Real.cos (Real.pi * Real.sqrt m)] : Fin 2 → ℝ)

theorem main : H1 → H2 → OMA.R_mse_1264972_R1.H2 := by
  intro h1 h2 m hm hns
  have hx := irrational_sqrt_natCast_iff.mpr hns
  have ha : IsAlgebraic ℚ (Real.sqrt m) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    exact isAlgebraic_natCast m
  exact exclude m hm hx (h2 m hm (h1 _ hx ha))

end OMA.R_mse_1264972_R1_H2_R1
