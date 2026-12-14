import OMAStatements.S_oeis_a308090

theorem OMA.solution : type_of% @OMA.S_oeis_a308090.main := by
  intro n hn e
  by_contra h
  obtain ⟨d,D,l,u⟩ := Nat.exists_dvd_of_not_prime2 (by omega) h
  rw [←e] at D
  obtain ⟨uD,vD⟩ := Nat.dvd_gcd_iff.1 (D.trans (Nat.gcd_dvd_left _ _))
  have f := Nat.dvd_factorial (by omega : 0<d) (Nat.lt_succ_iff.1 u)
  have := Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow n n)
    ((Nat.dvd_add_iff_left f).2 uD)
    ((Nat.dvd_add_iff_left f).2 vD)
  omega
