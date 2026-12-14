import OMAStatements.S_oeis_a019337

theorem OMA.z : (7 : ZMod 7) = 0 := by decide

theorem OMA.s : ∀ r < 7, IsSquare ((r : ℕ) : ZMod 7) ↔ (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4) := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a019337.main := by
  rintro p ⟨i, k⟩ j
  have := Fact.mk i
  have := i.two_le
  have a : p ≠ 7 := by
    rintro rfl
    rw [OMA.z, orderOf_eq_zero_iff'.mpr] at k
    · norm_num at k
    · intro n hn h
      rw [zero_pow hn.ne'] at h
      exact zero_ne_one h
  have b : ¬ 7 ∣ p := fun h => a ((Nat.prime_dvd_prime_iff_eq (by norm_num) i).1 h).symm
  have c : (7 : ZMod p) ≠ 0 := fun h => a ((Nat.prime_dvd_prime_iff_eq i (by norm_num)).1
    ((ZMod.natCast_eq_zero_iff 7 p).1 (by exact_mod_cast h)))
  have d : ¬ IsSquare (7 : ZMod p) := by
    intro f
    rw [ZMod.euler_criterion p c] at f
    have := Nat.le_of_dvd (by omega) (k ▸ orderOf_dvd_of_pow_eq_one f)
    omega
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have := Nat.odd_iff.mp (i.odd_of_ne_two j)
  have e := OMA.s (p % 7) (Nat.mod_lt _ (by norm_num))
  rw [ZMod.natCast_mod] at e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · have g := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 7) h (by norm_num)
    rw [Nat.cast_ofNat, e] at g
    have := mt g.2 d
    omega
  · have g := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 7) h
      (by norm_num) a
    rw [Nat.cast_ofNat, e] at g
    have := not_not.1 (mt g.2 d)
    omega

