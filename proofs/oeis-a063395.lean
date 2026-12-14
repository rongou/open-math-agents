import OMAStatements.S_oeis_a063395
import Mathlib
open PowerSeries OMA.S_oeis_a063395

noncomputable abbrev D := d⁄dX ℚ

lemma d (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  simp [← map_ofNat C n]

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  simp [q]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a063395.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 - 11 * X + 18 * X ^ 2 + 4 * X * S) * (1 - 10 * X + 9 * X ^ 2)⁻¹ with e
  have q : -8 * D A * X + 88 * D A * X ^ 2 - 152 * D A * X ^ 3 + 72 * D A * X ^ 4 + 8 * A - 48 * A * X + 40 * A * X ^ 2 =
      8 - 48 * X + 8 * X ^ 2 := mul_left_cancel₀ (a := -1 + 9 * X) (fun z => by have := congrArg constantCoeff z; simp [map_ofNat] at this) (by
    have h := o S (4 * X) (A * (1 - 10 * X + 9 * X ^ 2) - (1 - 11 * X + 18 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp)
    simp [s, R, d] at h
    linear_combination h)
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative, ← map_ofNat C] at c ⊢ <;> linear_combination c / 8
