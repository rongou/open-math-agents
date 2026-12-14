import OMAStatements.S_oeis_a166272

open Finset OMA.S_oeis_a166272

theorem OMA.solution : type_of% @OMA.S_oeis_a166272.main := by
  rintro (_ | k) h0
  · simp [quotient] at h0
  set m := 2 * (k + 1) + 1
  have hm : Odd m := ⟨k + 1, rfl⟩
  have Z : ∀ x : ℕ, x % m = 0 → jacobiSym x m ≠ 1 := fun x hx => by
    rw [jacobiSym.mod_left, ← Int.natCast_mod, hx, Nat.cast_zero, jacobiSym.zero_left (by omega)]
    decide
  have M : ∀ x, x ∈ positiveResidues m ↔ 1 ≤ x ∧ x ≤ m ∧ jacobiSym x m = 1 := by
    simp [positiveResidues, and_assoc]
  have L : ∀ x ∈ positiveResidues m, x < m := fun x hx => by
    have := (M x).1 hx
    exact this.2.1.lt_of_ne fun h => Z x (by simp [h]) this.2.2
  have A : Set.MapsTo (fun x => 4 * x % m) (positiveResidues m) (positiveResidues m) := fun x hx => by
    have hJ : jacobiSym ((4 * x % m : ℕ) : ℤ) m = 1 := by
      rw [Int.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ← jacobiSym.mod_left,
        jacobiSym.mul_left, jacobiSym.at_four hm, ((M x).1 hx).2.2, one_mul]
    exact (M _).2 ⟨Nat.pos_of_ne_zero fun h => Z _ (by simpa using h) hJ, (Nat.mod_lt _ hm.pos).le, hJ⟩
  have B : Set.InjOn (fun x => 4 * x % m) (positiveResidues m) := fun x hx y hy he =>
    (Nat.ModEq.cancel_left_of_coprime (by simpa using hm.coprime_two_right.pow_right 2) he).eq_of_lt_of_lt
      (L x hx) (L y hy)
  have S : (4 : ZMod m) * jacobiSum m = jacobiSum m := by
    simp only [jacobiSum, Nat.cast_sum, mul_sum]
    exact sum_nbij _ A B (surjOn_of_injOn_of_card_le _ A B le_rfl) (by simp)
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (3 * jacobiSum m) m).1 (by push_cast; linear_combination S)
  rw [show quotient (k + 1) = Rat.divInt t 3 by
    rw [Rat.divInt_eq_div, quotient, div_eq_div_iff (by positivity) (by norm_num)]
    exact_mod_cast (by linarith : jacobiSum m * 3 = t * m)] at h0 ⊢
  exact (Nat.prime_three.eq_one_or_self_of_dvd _ (by exact_mod_cast Rat.den_dvd t 3)).resolve_left h0
