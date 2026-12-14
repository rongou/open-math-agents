import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2

/-! A prime divisor of the cofactor after removing three has the required congruence. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2.H1 := by
  intro p hp large
  have oddp := hp.odd_of_ne_two (by omega)
  have n3 : ¬ 3 ∣ p := fun h => (by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega : False)
  have residues : p % 6 = 1 ∨ p % 6 = 5 := by
    obtain ⟨t, ht⟩ := oddp
    omega
  have modnine : (2^p+1 : ZMod 9) = 3 ∨ (2^p+1 : ZMod 9) = 6 := by
    have split : p = 6*(p/6) + p%6 := by omega
    rcases residues with h | h
    · left
      rw [split, pow_add, pow_mul, h, show (2 : ZMod 9)^6 = 1 by decide, one_pow]
      decide
    · right
      rw [split, pow_add, pow_mul, h, show (2 : ZMod 9)^6 = 1 by decide, one_pow]
      decide
  have dvd3 : 3 ∣ 2^p+1 := by
    simpa only [one_pow] using oddp.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m, hm⟩ := dvd3
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) large.le
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hd : q ∣ 2^p+1 := hm ▸ dvd_mul_of_dvd_right hqm 3
  have nq3 : q ≠ 3 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hqm
    have hz : (2^p+1 : ZMod 9) = 0 := by
      have eq : 2^p+1 = 9*t := by omega
      exact_mod_cast (show ((2^p+1 : ℕ) : ZMod 9) = 0 from
        (CharP.cast_eq_zero_iff _ 9 _).mpr ⟨t, eq⟩)
    rw [hz] at modnine
    exact (by decide : ¬ ((0 : ZMod 9) = 3 ∨ (0 : ZMod 9) = 6)) modnine
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hz : (2^p+1 : ZMod q) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ZMod q) q (2^p+1)).mpr hd
  have powone : (-2 : ZMod q)^p = 1 := by
    rw [oddp.neg_pow]
    linear_combination -hz
  have nonone : (-2 : ZMod q) ≠ 1 := by
    intro eq
    have z : (3 : ZMod q) = 0 := by linear_combination -eq
    have d := (CharP.cast_eq_zero_iff (ZMod q) q 3).mp z
    exact nq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp d)
  have nz : (-2 : ZMod q) ≠ 0 := by
    intro eq
    simp [eq, hp.ne_zero] at powone
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [orderOf_eq_prime powone nonone] at d
  have nq2 : q ≠ 2 := by
    rintro rfl
    have bound := Nat.le_of_dvd (by decide : 0 < 2-1) d
    omega
  obtain ⟨s, hs⟩ := hq.odd_of_ne_two nq2
  have ds : p ∣ 2*s := by rwa [show 2*s = q-1 by omega]
  obtain ⟨k,hk⟩ := (hp.dvd_mul.mp ds).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  refine ⟨q,k,hq,?_,?_,hd⟩
  · by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    have := hq.two_le
    omega
  · rw [hs, hk]
    ring
