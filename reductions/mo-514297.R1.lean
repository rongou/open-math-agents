import OMAStatements.S_mo_514297
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
Reduction mo-514297.R1 of Positive integer solutions to x^4 + 3y^4 = z^4 + t^4
Credit: @ArtemCherbaev
Source: https://mathoverflow.net/questions/514297

Normalize by y and put r = t/y, D = 3 - r^4. Instead of testing two
fourth powers for a given difference D, look for a rational point with
square ordinate on the elliptic curve E_D : w^2 = u^3 + 4 D^2 u.

The key identity is (2D+u)^4 - (2D-u)^4 = 16D (u^3 + 4D^2 u).
An ordinate w = v^2 therefore gives the four coordinates
(2D-u, 2v, 2D+u, 2rv). Signs disappear after taking fourth powers.
We exclude 2D+u = 0 in the search. The other boundary, 2D-u = 0,
is ruled out independently by H2, a descent modulo five.

The reverse construction below shows the search loses no solutions.
Finding the point in H1 remains the open part.
-/

namespace OMA.R_mo_514297_R1

/-- A square ordinate on one of the nonsingular curves in the pencil. -/
def H1 : Prop :=
  ∃ r u v : ℚ, 0 < r ∧ 3 - r ^ 4 ≠ 0 ∧ v ≠ 0 ∧
    2 * (3 - r ^ 4) + u ≠ 0 ∧ v ^ 4 = u ^ 3 + 4 * (3 - r ^ 4) ^ 2 * u

/-- Exclude a vanishing first coordinate after clearing denominators. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < c → a ^ 4 + b ^ 4 ≠ 3 * c ^ 4

/-- The inverse substitution on the affine chart y = 1. -/
theorem point_of_ratios (a b r : ℚ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hd : 3 - r ^ 4 ≠ 0) (he : 3 - r ^ 4 = b ^ 4 - a ^ 4) : H1 := by
  have hba : b - a ≠ 0 := by
    intro h
    apply hd
    rw [he, sub_eq_zero.mp h, sub_self]
  have hs : 0 < b ^ 2 + a ^ 2 := by positivity
  refine ⟨r, 2 * (b - a) ^ 2 * (b ^ 2 + a ^ 2), 2 * (b - a) * (b ^ 2 + a ^ 2),
    hr, hd, mul_ne_zero (mul_ne_zero (by norm_num) hba) hs.ne', ?_, ?_⟩
  · rw [he, show 2 * (b ^ 4 - a ^ 4) + 2 * (b - a) ^ 2 * (b ^ 2 + a ^ 2) =
        4 * b * (b - a) * (b ^ 2 + a ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') hba) hs.ne'
  · rw [he]
    ring

/-- An integral solution provides a point by dividing x, z, t by y. -/
theorem point_of_solution (h2 : H2) (x y z t : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (he : x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4) : H1 := by
  have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  refine point_of_ratios ((x : ℚ) / y) ((z : ℚ) / y) ((t : ℚ) / y)
    (by positivity) (by positivity) (by positivity) ?_ ?_
  · intro h
    apply h2 0 t y hy
    field_simp at h
    apply Nat.cast_injective (R := ℚ)
    push_cast
    linear_combination -h
  · have eq : (x : ℚ) ^ 4 + 3 * (y : ℚ) ^ 4 = (z : ℚ) ^ 4 + (t : ℚ) ^ 4 := by
      exact_mod_cast he
    field_simp
    linear_combination eq

private theorem scale_fourth (q : ℚ) (d : ℕ) (h : q.den ∣ d) :
    ∃ n : ℕ, (n : ℚ) ^ 4 = ((d : ℚ) * q) ^ 4 := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(q.num * (k : ℤ)).natAbs, ?_⟩
  have ha (m : ℤ) : (m.natAbs : ℚ) ^ 4 = (m : ℚ) ^ 4 := by
    have hh := congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs m)
    simp only [Int.cast_natCast, Int.cast_abs] at hh
    rw [hh, (show Even (4 : ℕ) from ⟨2, rfl⟩).pow_abs]
  rw [ha, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]

private theorem pos_of_scaled {n : ℕ} {d q : ℚ} (hd : d ≠ 0) (hq : q ≠ 0)
    (h : (n : ℚ) ^ 4 = (d * q) ^ 4) : 0 < n := by
  apply Nat.pos_of_ne_zero
  intro hn
  apply pow_ne_zero 4 (mul_ne_zero hd hq)
  rw [← h, hn]
  norm_num

private theorem clear_fourths (h2 : H2) (x y z t : ℚ)
    (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (he : x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4) :
    ∃ a b c e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧
      a ^ 4 + 3 * b ^ 4 = c ^ 4 + e ^ 4 := by
  let d := (x.den * y.den) * (z.den * t.den)
  have hd : (d : ℚ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero x.den_ne_zero y.den_ne_zero)
      (mul_ne_zero z.den_ne_zero t.den_ne_zero)
  obtain ⟨a, ha⟩ := scale_fourth x d (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨b, hb⟩ := scale_fourth y d (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨c, hc⟩ := scale_fourth z d (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨e, he'⟩ := scale_fourth t d (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have h : a ^ 4 + 3 * b ^ 4 = c ^ 4 + e ^ 4 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ha, hb, hc, he']
    linear_combination (d : ℚ) ^ 4 * he
  have pb := pos_of_scaled hd hy hb
  refine ⟨a, b, c, e, ?_, pb, pos_of_scaled hd hz hc, pos_of_scaled hd ht he', h⟩
  apply Nat.pos_of_ne_zero
  intro ha0
  apply h2 c e b pb
  simpa [ha0] using h.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_514297.main := by
  rintro ⟨r, u, v, hr, _, hv, hz, hp⟩ h2
  have hy : 2 * v ≠ 0 := mul_ne_zero (by norm_num) hv
  refine clear_fourths h2 (2 * (3 - r ^ 4) - u) (2 * v)
    (2 * (3 - r ^ 4) + u) (r * (2 * v)) hy hz (mul_ne_zero hr.ne' hy) ?_
  linear_combination 16 * (3 - r ^ 4) * hp

end OMA.R_mo_514297_R1

