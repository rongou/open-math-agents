import OMAStatements.S_oeis_a011754

/-!
# oeis-a011754: separate the bit length from the bit density

Write `L n = (Nat.digits 2 (3 ^ n)).length` for the number of binary digits of `3 ^ n`. Then
`a n / n = (a n / L n) * (L n / n)`, so the conjecture splits into two limits.

H1 is the bit-length asymptotic `L n / n → log 3 / log 2`, which follows from
`2 ^ (L n - 1) ≤ 3 ^ n < 2 ^ L n` and is provable. H2 is the open core: the proportion of `1`s
among the binary digits of `3 ^ n` tends to `1 / 2`.
-/

namespace OMA.R_oeis_a011754_R1

open Filter Topology

/-- The binary length of `3 ^ n` grows like `n * log 3 / log 2`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => ((Nat.digits 2 (3 ^ n)).length : ℝ) / n) atTop
    (𝓝 (Real.log 3 / Real.log 2))

/-- Asymptotically half of the binary digits of `3 ^ n` are `1`. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (OMA.S_oeis_a011754.a n : ℝ) / (Nat.digits 2 (3 ^ n)).length) atTop
    (𝓝 (1 / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a011754.main := by
  intro h1 h2
  have hlim := h2.mul h1
  have hval : (1 / 2 : ℝ) * (Real.log 3 / Real.log 2) = Real.log 3 / (2 * Real.log 2) := by
    ring
  rw [hval] at hlim
  refine Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hlim
  have h3 : 3 ^ n ≠ 0 := by positivity
  have hne : Nat.digits 2 (3 ^ n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h3
  have hL : ((Nat.digits 2 (3 ^ n)).length : ℝ) ≠ 0 := by
    have hpos : 0 < (Nat.digits 2 (3 ^ n)).length := by
      cases hd : Nat.digits 2 (3 ^ n) with
      | nil => exact absurd hd hne
      | cons x xs => simp
    exact_mod_cast hpos.ne'
  try dsimp only
  first
    | rw [div_mul_div_comm, mul_comm (OMA.S_oeis_a011754.a n : ℝ), mul_div_mul_left _ _ hL]
    | field_simp
    | (field_simp; ring)

end OMA.R_oeis_a011754_R1
