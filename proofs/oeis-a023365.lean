import OMAStatements.S_oeis_a023365
open OMA.S_oeis_a023365

-- b n = p / 2^(3^n) with p odd, by Nat.rec in term mode; then Rat.den_div_eq_of_coprime gives the denominator.
theorem OMA.solution : type_of% @OMA.S_oeis_a023365.main := fun n => by
  obtain ⟨p, o, c⟩ : ∃ p : ℤ, Odd p ∧ b n = p / 2 ^ 3 ^ n := n.rec ⟨1, odd_one, by simp [b]⟩ fun n ⟨p, o, c⟩ =>
    let ⟨e, d⟩ := Nat.exists_eq_add_one.2 (pow_pos three_pos n)
    ⟨p * (2 * (3 * (2 ^ e) ^ 2) - p ^ 2), o.mul (by simp [Int.odd_sub', o.pow]), by simp [b, c, pow_succ, d]; field_simp; ring⟩
  rw [c, a]
  exact_mod_cast Rat.den_div_eq_of_coprime (pow_pos two_pos _) (by simpa using o)

