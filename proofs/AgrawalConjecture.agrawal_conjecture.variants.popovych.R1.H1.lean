import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1

open Polynomial

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1.H1 := by
  intro n r hn
  dsimp only
  intro h p hp hd
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have he := congrArg (eval (1 : ZMod n)) hg
  norm_num at he
  have h3 : (3 : ZMod (p ^ 2)) ^ n = 3 := by
    simpa only [map_pow, map_ofNat] using congrArg (ZMod.castHom hd (ZMod (p ^ 2))) (sub_eq_zero.mp he)
  have hne : p ≠ 3 := by
    rintro rfl
    rw [show n = (n - 2) + 2 by omega, pow_add, show (3 : ZMod (3 ^ 2)) ^ 2 = 0 by decide, mul_zero] at h3
    exact absurd h3 (by decide)
  have c := ((Nat.coprime_primes (by decide) hp).2 hne.symm).pow_right 2
  have h1 : (3 : ZMod (p ^ 2)) ^ (n - 1) = 1 := ((ZMod.isUnit_iff_coprime 3 _).2 c).mul_left_cancel (by simp only [Nat.cast_ofNat]; rw [← pow_succ', Nat.sub_add_cancel (by omega), h3, mul_one])
  have h2 := Nat.ModEq.pow_totient c
  rw [Nat.totient_prime_pow hp two_pos, ← ZMod.natCast_eq_natCast_iff] at h2
  push_cast at h2
  have o := orderOf_dvd_of_pow_eq_one h1
  have : (orderOf (3 : ZMod (p ^ 2))).Coprime p := Nat.Coprime.coprime_dvd_left o (Nat.Coprime.coprime_dvd_right ((dvd_pow_self p two_ne_zero).trans hd) ((Nat.coprime_self_sub_left (by omega)).2 (Nat.coprime_one_left _)))
  exact ⟨hne, orderOf_dvd_iff_pow_eq_one.1 ((this.pow_right 1).dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one h2))⟩
