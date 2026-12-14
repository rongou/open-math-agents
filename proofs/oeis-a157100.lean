import OMAStatements.S_oeis_a157100
import Mathlib

open OMA.S_oeis_a157100
open PowerSeries

namespace Pa157100

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

noncomputable def cat : PowerSeries ℚ := map (Nat.castRingHom ℚ) catalanSeries

theorem cat_eq : cat ^ 2 * X + 1 = cat := by
  have := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa [cat] using this

theorem catalan_subst (u : PowerSeries ℚ) (hu : constantCoeff u = 0) :
    (catalanSeries.map (Nat.castRingHom ℚ)).subst u ^ 2 * u + 1 =
      (catalanSeries.map (Nat.castRingHom ℚ)).subst u := by
  have ha := HasSubst.of_constantCoeff_zero' hu
  have hc := congrArg (substAlgHom ha) cat_eq
  rw [map_add, map_mul, map_pow, map_one, substAlgHom_X, coe_substAlgHom] at hc
  exact hc


theorem quad : X * (1 - X) * A ^ 2 - A + (1 + X) = 0 := by
  have hc := catalan_subst (X * (1 - X ^ 2)) (by simp)
  have hFactor : (1 + X : PowerSeries ℚ) ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  refine (mul_eq_zero.mp ?_).resolve_left hFactor
  unfold A
  linear_combination (1 + X) ^ 2 * hc

theorem ode : (X - 5 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5) * d⁄dX ℚ A + (1 - 4 * X + 6 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) * A = 1 - 3 * X ^ 2 := by
  have hd : (1 - 2 * X) * A ^ 2 + (2 * X * (1 - X) * A - 1) * d⁄dX ℚ A + 1 = 0 := by
    have h := congrArg (d⁄dX ℚ) quad
    simp [Derivation.leibniz, smul_eq_mul] at h
    linear_combination h
  have hFactor : (2 * X * (1 - X) * A - 1 : PowerSeries ℚ) ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  -- Multiply by the coefficient of the derivative in hd and eliminate A ^ 2.
  refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hFactor)
  linear_combination (X - 5 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5) * hd +
    (1 - 2 * X + 4 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4) * quad

end Pa157100

theorem OMA.solution : type_of% @OMA.S_oeis_a157100.main := by
  intro n hn
  have e := congrArg (coeff n) Pa157100.ode
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
  simp only [Pa157100.nC, sub_mul, add_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, coeff_C_mul, Pa157100.cXd, coeff_succ_X_mul, coeff_derivative, coeff_X,
    coeff_one] at e
  simp at e
  push_cast at e ⊢
  linarith
