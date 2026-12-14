import OMAStatements.S_oeis_a240920

open OMA.S_oeis_a240920 in
theorem OMA.solution : type_of% @OMA.S_oeis_a240920.main := by
  intro p hp
  rw [IsTerm, and_iff_right hp, Nat.even_iff, show p / 10 % 10 % 2 = 0 ↔ p % 20 < 10 by omega]
  rcases hp.eq_two_or_odd' with rfl | ho
  · exact ⟨fun _ => by norm_num, fun _ => ⟨1, by norm_num⟩⟩
  obtain rfl | h5 := eq_or_ne p 5
  · exact ⟨fun _ => by norm_num, fun _ => ⟨0, by norm_num⟩⟩
  have := Fact.mk hp
  have h2 : p % 2 = 1 := Nat.odd_iff.1 ho
  have h5' : ¬ 5 ∣ p := fun h => h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 h).symm
  have hne : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (by exact_mod_cast dvd_neg.1 h))
  have e : (∃ m : ℕ, p ∣ m ^ 2 + 5) ↔ legendreSym p (-5) = 1 := by
    rw [legendreSym.eq_one_iff p hne]
    constructor
    · rintro ⟨m, hm⟩
      have := (ZMod.natCast_eq_zero_iff _ _).2 hm
      push_cast at *
      exact ⟨m, by linear_combination -this⟩
    · rintro ⟨r, hr⟩
      refine ⟨r.val, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
      push_cast at *
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      linear_combination -hr
  rw [e, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right _ ho, show 4 * (-5 : ℤ).natAbs = 20 from rfl]
  have : p % 20 % 5 ≠ 0 := by omega
  have : p % 20 % 2 = 1 := by omega
  have : p % 20 < 20 := by omega
  generalize p % 20 = r at *
  interval_cases r <;> norm_num at *
