import OMAReductions.R_EulerBrick_perfect_euler_brick_existence_R1
import Mathlib

/-!
Step `EulerBrick.perfect_euler_brick_existence.R1.H1`: clear denominators. Take positive rational
square roots `U, V, W, Z` of `x^2 + 1`, `y^2 + 1`, `x^2 + y^2`, `x^2 + y^2 + 1` and let `D` be the product
of the denominators of `x, y, U, V, W, Z`. Then `a = xD`, `b = yD`, `c = D` are positive integers and
`UD, VD, WD, ZD` are positive integer square roots of `a^2 + c^2`, `b^2 + c^2`, `a^2 + b^2`,
`a^2 + b^2 + c^2`.
-/

namespace OMA.EulerBrickClear

theorem pos_root {q : ℚ} (hq : 0 < q) (h : IsSquare q) : ∃ r : ℚ, 0 < r ∧ q = r * r := by
  obtain ⟨r, hr⟩ := h
  refine ⟨|r|, ?_, by rw [hr, ← abs_mul_abs_self r]⟩
  rcases (abs_nonneg r).lt_or_eq with h | h
  · exact h
  · exfalso
    have : r = 0 := abs_eq_zero.mp h.symm
    rw [hr, this, mul_zero] at hq
    exact lt_irrefl 0 hq

theorem scale {q : ℚ} (hq : 0 < q) {D : ℕ} (hD : q.den ∣ D) (hD0 : 0 < D) :
    ∃ n : ℕ+, ((n : ℕ) : ℚ) = q * D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hD0)
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨⟨q.num.toNat * m, Nat.mul_pos (by omega) hm⟩, ?_⟩
  have h1 : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg hnum.le]
  have h2 : q * (q.den : ℚ) = q.num := Rat.mul_den_eq_num q
  simp only [PNat.mk_coe, Nat.cast_mul]
  rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) by norm_cast, h1, ← h2]
  ring

end OMA.EulerBrickClear

open OMA.EulerBrickClear in
theorem OMA.solution : OMA.R_EulerBrick_perfect_euler_brick_existence_R1.H1 := by
  intro x y hx hy hu hv hw hz
  obtain ⟨U, hU0, hU⟩ := pos_root (by positivity) hu
  obtain ⟨V, hV0, hV⟩ := pos_root (by positivity) hv
  obtain ⟨W, hW0, hW⟩ := pos_root (by nlinarith [mul_pos hx hx, mul_pos hy hy]) hw
  obtain ⟨Z, hZ0, hZ⟩ := pos_root (by positivity) hz
  set D : ℕ := x.den * y.den * U.den * V.den * W.den * Z.den with hDdef
  have hD0 : 0 < D := by
    rw [hDdef]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.pos_of_ne_zero x.den_nz) (Nat.pos_of_ne_zero y.den_nz)) (Nat.pos_of_ne_zero U.den_nz))
      (Nat.pos_of_ne_zero V.den_nz)) (Nat.pos_of_ne_zero W.den_nz)) (Nat.pos_of_ne_zero Z.den_nz)
  obtain ⟨a, ha⟩ := scale hx (Dvd.intro (y.den * U.den * V.den * W.den * Z.den) (by rw [hDdef]; ring)) hD0
  obtain ⟨b, hb⟩ := scale hy (Dvd.intro (x.den * U.den * V.den * W.den * Z.den) (by rw [hDdef]; ring)) hD0
  obtain ⟨u, hu'⟩ := scale hU0 (Dvd.intro (x.den * y.den * V.den * W.den * Z.den) (by rw [hDdef]; ring)) hD0
  obtain ⟨v, hv'⟩ := scale hV0 (Dvd.intro (x.den * y.den * U.den * W.den * Z.den) (by rw [hDdef]; ring)) hD0
  obtain ⟨w, hw'⟩ := scale hW0 (Dvd.intro (x.den * y.den * U.den * V.den * Z.den) (by rw [hDdef]; ring)) hD0
  obtain ⟨z, hz'⟩ := scale hZ0 (Dvd.intro (x.den * y.den * U.den * V.den * W.den) (by rw [hDdef]; ring)) hD0
  let c : ℕ+ := ⟨D, hD0⟩
  have hc : ((c : ℕ) : ℚ) = D := rfl
  refine ⟨a, b, c, ⟨⟨w, ?_⟩, ⟨u, ?_⟩, ⟨v, ?_⟩⟩, ⟨z, ?_⟩⟩
  · apply PNat.eq
    apply Nat.cast_injective (R := ℚ)
    simp only [PNat.add_coe, PNat.pow_coe, PNat.mul_coe, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
    rw [ha, hb, hw']
    linear_combination (D : ℚ) ^ 2 * hW
  · apply PNat.eq
    apply Nat.cast_injective (R := ℚ)
    simp only [PNat.add_coe, PNat.pow_coe, PNat.mul_coe, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
    rw [ha, hc, hu']
    linear_combination (D : ℚ) ^ 2 * hU
  · apply PNat.eq
    apply Nat.cast_injective (R := ℚ)
    simp only [PNat.add_coe, PNat.pow_coe, PNat.mul_coe, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
    rw [hb, hc, hv']
    linear_combination (D : ℚ) ^ 2 * hV
  · apply PNat.eq
    apply Nat.cast_injective (R := ℚ)
    simp only [PNat.add_coe, PNat.pow_coe, PNat.mul_coe, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
    rw [ha, hb, hc, hz']
    linear_combination (D : ℚ) ^ 2 * hZ
