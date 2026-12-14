import OMAStatements.S_oeis_a165722

namespace OMA.R_oeis_a165722_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma initial_range : ∀ k : Fin 603, 223 < k.val → (Nat.digits 10 (16 ^ k.val - 1)).sum < 6 * k.val := by
  decide +kernel

/-- Lower positions, up to three fifths of the exponent. -/
def H1 : Prop := ∀ k : ℕ, 602 < k →
  9 * ∑ j ∈ Finset.range (3 * k / 5),
    ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) ≤ 3 * (k : ℚ)

/-- The remaining positions through the guaranteed decimal cutoff. -/
def H2 : Prop := ∀ k : ℕ, 602 < k →
  9 * ∑ j ∈ Finset.Ico (3 * k / 5) (2 * k),
    ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) ≤ 3 * (k : ℚ)

lemma step (y : ℕ) : (Nat.digits 10 y).sum = y % 10 + (Nat.digits 10 (y / 10)).sum := by
  by_cases e : y = 0
  · simp [e]
  · rw [Nat.digits_eq_cons_digits_div (by decide) e, List.sum_cons]

lemma fractional_step (y h : ℕ) :
    10 * ((y % 10 ^ (h + 1) : ℕ) : ℚ) / 10 ^ (h + 1) =
    ((y % 10 ^ h : ℕ) : ℚ) / 10 ^ h + ((y / 10 ^ h % 10 : ℕ) : ℚ) := by
  rw [Nat.pow_succ, Nat.mod_mul]
  push_cast
  rw [pow_succ]
  field_simp

lemma digit_area (y h : ℕ) :
    ((Nat.digits 10 y).sum : ℚ) =
      ((Nat.digits 10 (y / 10 ^ h)).sum : ℚ) +
      9 * ∑ j ∈ Finset.range h, ((y % 10 ^ (j + 1) : ℕ) : ℚ) / 10 ^ (j + 1) +
      ((y % 10 ^ h : ℕ) : ℚ) / 10 ^ h := by
  induction h with
  | zero => simp [Nat.mod_one]
  | succ h ih =>
    have e := congrArg (fun z : ℕ => (z : ℚ)) (step (y / 10 ^ h))
    simp only [Nat.cast_add] at e
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at e
    rw [Finset.sum_range_succ]
    have f := fractional_step y h
    rw [mul_div_assoc] at f
    linarith only [ih,e,f]

lemma power_remainder {k j : ℕ} (hj : j ≤ 4 * k) :
    ((16 ^ k % 10 ^ j : ℕ) : ℚ) / 10 ^ j =
    ((2 ^ (4 * k - j) % 5 ^ j : ℕ) : ℚ) / 5 ^ j := by
  have split : 16 ^ k = 2 ^ j * 2 ^ (4 * k - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj, pow_mul]
    rfl
  rw [split, show (10 : ℕ) ^ j = 2 ^ j * 5 ^ j from mul_pow 2 5 j, Nat.mul_mod_mul_left]
  push_cast
  rw [show (10 : ℚ) ^ j = 2 ^ j * 5 ^ j by norm_num [← mul_pow]]
  field_simp


lemma subtract_one {y : ℕ} (hu : y % 10 ≠ 0) :
    (Nat.digits 10 (y - 1)).sum + 1 = (Nat.digits 10 y).sum := by
  rw [step (y - 1), step y, show (y - 1) / 10 = y / 10 by omega]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a165722.main := by
  intro low high k hk
  by_cases early : k ≤ 602
  · exact initial_range ⟨k, by omega⟩ hk
  have late : 602 < k := by omega
  let y := 16 ^ k
  let h := 3 * k / 5
  let r (j : ℕ) : ℚ := ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1)
  have lo : 9 * ∑ j ∈ Finset.range h, r j ≤ 3 * k := low k late
  have hi : 9 * ∑ j ∈ Finset.Ico h (2 * k), r j ≤ 3 * k := high k late
  have cut : h ≤ 2 * k := by dsimp [h]; omega
  rw [Finset.sum_Ico_eq_sub r cut] at hi
  have mass : 9 * ∑ j ∈ Finset.range (2 * k), r j ≤ 6 * k := by linarith only [lo,hi]
  have size : y < 10 ^ (2 * k) := by
    dsimp [y]
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have area := digit_area y (2 * k)
  rw [Nat.div_eq_of_lt size, Nat.digits_zero, List.sum_nil, Nat.cast_zero, zero_add,
    Nat.mod_eq_of_lt size] at area
  have eq : (∑ j ∈ Finset.range (2 * k), ((y % 10 ^ (j + 1) : ℕ) : ℚ) / 10 ^ (j + 1)) =
      ∑ j ∈ Finset.range (2 * k), r j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact power_remainder (by have := Finset.mem_range.mp hj; omega)
  rw [eq] at area
  have tail : (y : ℚ) / 10 ^ (2 * k) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast size)
  have upper : ((Nat.digits 10 y).sum : ℚ) < (6 * k + 1 : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith only [mass,area,tail]
  have bound : (Nat.digits 10 y).sum < 6 * k + 1 := by exact_mod_cast upper
  have units : y % 10 ≠ 0 := by
    intro e
    have divide : 5 ∣ y := dvd_trans (by decide : 5 ∣ 10) (Nat.dvd_iff_mod_eq_zero.mpr e)
    exact (by decide : ¬5 ∣ 16) ((by decide : Nat.Prime 5).dvd_of_dvd_pow divide)
  change (Nat.digits 10 (y - 1)).sum < 6 * k
  have one := subtract_one units
  omega

end OMA.R_oeis_a165722_R1
