import OMAReductions.R_BetrothedNumbers_infinitely_many_betrothed_R1

open ArithmeticFunction

lemma sigma_even_of_mod3 (A : ℕ) (hodd : A % 2 = 1) (h3 : A % 3 = 2) :
    ((sigma 1 A : ℕ) : ZMod 2) = 0 := by
  rw [sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => A / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    obtain ⟨e, he⟩ := hdv
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [he, Nat.mul_div_cancel_left _ hd0]
    have hA : Odd (d * e) := by rw [← he]; exact Nat.odd_iff.mpr hodd
    have hd2 : d % 2 = 1 := Nat.odd_iff.mp (Nat.Odd.of_mul_left hA)
    have he2 : e % 2 = 1 := Nat.odd_iff.mp (Nat.Odd.of_mul_right hA)
    rw [← ZMod.natCast_mod d 2, ← ZMod.natCast_mod e 2, hd2, he2]
    decide
  · intro d hd _ heq
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [he, Nat.mul_div_cancel_left _ hd0] at heq
    rw [he, heq, Nat.mul_mod] at h3
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h <;> simp [h] at h3
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), (Nat.mem_divisors.mp hd).2⟩
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.mp hd).2

theorem OMA.solution : OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1.H2 := by
  intro A p hp hpA hb
  have h := hb.left
  have hcop : Nat.Coprime A p := (hp.coprime_iff_not_dvd.mpr hpA).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have hsp : sigma 1 p = p + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at this
    rw [this, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one]
    omega
  rw [hsp] at h
  rcases hp.eq_two_or_odd' with rfl | ⟨k, hk⟩
  · have := sigma_even_of_mod3 A (by omega) (by omega)
    have h2 : ((sigma 1 A * 3 : ℕ) : ZMod 2) = ((A * 2 + A * 2 + 1 : ℕ) : ZMod 2) := by rw [h]
    push_cast at h2
    rw [this] at h2
    have h22 : (2 : ZMod 2) = 0 := rfl
    rw [h22] at h2
    simp at h2
  · subst hk
    have : (sigma 1 A * (2 * k + 1 + 1)) % 2 = (A * (2 * k + 1) + A * (2 * k + 1) + 1) % 2 := by rw [h]
    rw [Nat.mul_mod, show (2 * k + 1 + 1) % 2 = 0 by omega] at this
    omega
