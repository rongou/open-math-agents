import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H4.R1.H1`

Normalizes `(2^(p-3))^2 = 2^k` with `k = 2*(p-3)`, then proves all seven local invariants for
`(u^2)^p + 2^k * (v^2)^p = w^p` (`p ≥ 5` prime, `u.Coprime v`) via elementary 2-adic descent,
mod-8 odd-power preservation, coprimality algebra (`Nat.coprime_self_add_right`), `ZMod p` Fermat
cancellation `16 * 2^k = (2^(p-1))^2 = 1`, and mod-3 quadratic residues.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H4_R1.H1 := by
  intro p u v w hp hp5 _ hv _ huv heq
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  set k := 2 * (p - 3)
  have heq' : (u ^ 2) ^ p + 2 ^ k * (v ^ 2) ^ p = w ^ p := by
    rw [← pow_mul 2 (p - 3) 2, mul_comm (p - 3) 2] at heq; exact heq
  have hsq8 : ∀ {x : ℕ}, x % 2 = 1 → x ^ 2 % 8 = 1 := fun {x} hx => by
    rw [Nat.pow_mod]
    rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with h | h | h | h <;> rw [h]
  have huOdd : Odd u := by
    by_contra hno
    have hu2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.not.mp hno; omega)
    have h2u : 2 ^ (2 * p) ∣ (u ^ 2) ^ p := by rw [← pow_mul]; exact pow_dvd_pow_of_dvd hu2 _
    have h2u1 : 2 ^ (k + 1) ∣ (u ^ 2) ^ p := (pow_dvd_pow 2 (by omega)).trans h2u
    have h2w : 2 ^ k ∣ w ^ p :=
      heq' ▸ dvd_add ((pow_dvd_pow 2 (by omega)).trans h2u) (dvd_mul_right _ _)
    have hw2 : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow ((pow_dvd_pow 2 (by omega : 1 ≤ k)).trans h2w)
    have h2w1 : 2 ^ (k + 1) ∣ w ^ p := by
      by_cases h5 : p = 5
      · rw [show k + 1 = p by omega]; exact pow_dvd_pow_of_dvd hw2 p
      · obtain ⟨m, rfl⟩ := hw2
        have hm2 : 2 ∣ m := Nat.prime_two.dvd_of_dvd_pow
          ((Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) p)).mp
            (by rw [← pow_succ, ← mul_pow]; exact (pow_dvd_pow 2 (by omega : p + 1 ≤ k)).trans h2w))
        exact (pow_dvd_pow 2 (by omega : k + 1 ≤ 2 * p)).trans
          (by rw [two_mul, pow_add, mul_pow]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hm2 p))
    have h2v : 2 ^ k * 2 ∣ 2 ^ k * (v ^ 2) ^ p := by
      rw [← pow_succ]; exact (Nat.dvd_add_right h2u1).mp (heq'.symm ▸ h2w1)
    have hv2 : 2 ∣ v := Nat.prime_two.dvd_of_dvd_pow
      (Nat.prime_two.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_left (by positivity)).mp h2v))
    have hg := Nat.dvd_gcd hu2 hv2; rw [huv.gcd_eq_one] at hg; omega
  have hu2c : u.Coprime 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    (by have := Nat.odd_iff.mp huOdd; omega)).symm
  have hAB : ((u ^ 2) ^ p).Coprime (2 ^ k * (v ^ 2) ^ p) :=
    (((hu2c.pow_right k).mul_right ((huv.pow_right 2).pow_right p)).pow_left 2).pow_left p
  have hw8 : w % 8 = 1 := by
    have h8 : 8 ∣ 2 ^ k := show 2 ^ 3 ∣ 2 ^ k from pow_dvd_pow 2 (by omega)
    have hwp8 : w ^ p % 8 = 1 := by
      rw [← heq', Nat.add_mod, Nat.pow_mod (u ^ 2), hsq8 (Nat.odd_iff.mp huOdd), one_pow,
        Nat.mul_mod, Nat.mod_eq_zero_of_dvd h8]; simp
    have hw_odd : w % 2 = 1 := by
      by_contra h
      have h0 : w ^ p % 2 = 0 := by rw [Nat.pow_mod, show w % 2 = 0 by omega, zero_pow hp.ne_zero]; rfl
      omega
    obtain ⟨m, hm⟩ := hodd
    have hwp : w ^ p % 8 = w % 8 := by
      rw [hm, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (w ^ 2), hsq8 hw_odd]; simp
    omega
  have huw : ((u ^ 2) ^ p).Coprime (w ^ p) := heq' ▸ Nat.coprime_self_add_right.mpr hAB
  have hvw : ((v ^ 2) ^ p).Coprime (w ^ p) :=
    (show (2 ^ k * (v ^ 2) ^ p).Coprime (w ^ p) by
      rw [← heq', add_comm]; exact Nat.coprime_self_add_right.mpr hAB.symm).coprime_dvd_left
      (dvd_mul_left _ _)
  refine ⟨huOdd, hw8,
    (Nat.coprime_pow_right_iff hp.pos _ _).mp
      ((Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
        ((Nat.coprime_pow_left_iff hp.pos _ _).mp huw)),
    (Nat.coprime_pow_right_iff hp.pos _ _).mp
      ((Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
        ((Nat.coprime_pow_left_iff hp.pos _ _).mp hvw)),
    (Nat.pow_lt_pow_iff_left hp.ne_zero).mp
      (heq' ▸ lt_add_of_pos_right _ (by positivity)), ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have hZ := congrArg (Nat.cast (R := ZMod p)) heq'
    push_cast at hZ
    rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at hZ
    have h2ne : (2 : ZMod p) ≠ 0 := fun h => by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
    have h2f : (16 : ZMod p) * (2 : ZMod p) ^ k = 1 := by
      rw [show (16 : ZMod p) = 2 ^ 4 by norm_num, ← pow_add,
        show 4 + k = (p - 1) * 2 by omega, pow_mul, ZMod.pow_card_sub_one_eq_one h2ne, one_pow]
    exact (ZMod.natCast_eq_natCast_iff' (16 * w) (16 * u ^ 2 + v ^ 2) p).mp
      (by push_cast; rw [← hZ]; linear_combination (v : ZMod p) ^ 2 * h2f)
  · by_cases hu3 : 3 ∣ u; · exact Or.inl hu3
    by_cases hv3 : 3 ∣ v; · exact Or.inr (Or.inl hv3)
    right; right
    have hsq3 : ∀ {x : ℕ}, ¬ 3 ∣ x → x ^ 2 % 3 = 1 := fun {x} hx => by
      rw [Nat.pow_mod]; rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h | h <;> rw [h]
    have h43 : 2 ^ k % 3 = 1 := by
      rw [show k = 2 * (p - 3) by rfl, pow_mul, Nat.pow_mod, show 2 ^ 2 % 3 = 1 by decide, one_pow]
      decide
    have hwp3 : w ^ p % 3 = 2 := by
      rw [← heq', Nat.add_mod, Nat.pow_mod (u ^ 2), hsq3 hu3, one_pow,
        Nat.mul_mod, h43, Nat.pow_mod (v ^ 2), hsq3 hv3, one_pow]; decide
    by_contra hw2
    rcases (by omega : w % 3 = 0 ∨ w % 3 = 1) with h | h
    · rw [Nat.pow_mod, h, zero_pow hp.ne_zero] at hwp3; omega
    · rw [Nat.pow_mod, h, one_pow] at hwp3; omega
