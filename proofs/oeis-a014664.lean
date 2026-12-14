import OMAStatements.S_oeis_a014664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a014664.main := by
  intro p k r s t u
  have := Fact.mk r
  have a := r.odd_iff.mp s
  have E (N n : ℕ) : (2 : ZMod N) ^ n = 1 ↔ N ∣ 2 ^ n - 1 := by
    rw [← Nat.modEq_iff_dvd' Nat.one_le_two_pow, ← ZMod.natCast_eq_natCast_iff]; push_cast; exact eq_comm
  have b : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have Z (n : ℕ) (h : n ≠ 0) : 2 ^ n - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow h
    omega
  set d := orderOf (2 : ZMod p)
  have c (n) : p ∣ 2 ^ n - 1 ↔ d ∣ n := by rw [← E, orderOf_dvd_iff_pow_eq_one]
  obtain ⟨e, i⟩ : d ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one (by exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).1 b))
  have z : d * e ≠ 0 := by omega
  obtain ⟨f, g⟩ := mul_ne_zero_iff.mp z
  have j (m) (l : m ≠ 0) :
      padicValNat p (2 ^ (d * m) - 1) = padicValNat p (2 ^ d - 1) + padicValNat p m := by
    have := padicValNat.pow_sub_pow s (Nat.one_lt_two_pow f) ((c d).2 dvd_rfl)
      (fun h => b (r.dvd_of_dvd_pow h)) l
    rwa [one_pow, ← pow_mul] at this
  have o : ¬ p ∣ e := fun h => by
    have := Nat.le_of_dvd (by omega) (i ▸ dvd_mul_of_dvd_right h d)
    omega
  have q := j e g
  rw [← i, padicValNat.eq_zero_of_not_dvd o, add_zero] at q
  rw [padicValNat_dvd_iff_le (Z _ (by omega)), q] at t
  have := one_le_padicValNat_of_dvd (Z d f) ((c d).2 dvd_rfl)
  have K (n) : p ^ k ∣ 2 ^ n - 1 ↔ d * p ^ (k - 1) ∣ n := by
    by_cases v : d ∣ n
    · obtain ⟨m, rfl⟩ := v
      by_cases l : m = 0
      · simp [l]
      rw [Nat.mul_dvd_mul_iff_left (by omega), padicValNat_dvd_iff_le (Z _ (by positivity)),
        padicValNat_dvd_iff_le l, j m l]
      omega
    · exact iff_of_false (fun h => v ((c n).1 ((dvd_pow_self p (by omega)).trans h)))
        (fun h => v ((dvd_mul_right _ _).trans h))
  exact Nat.dvd_right_iff_eq.1 fun n => by rw [orderOf_dvd_iff_pow_eq_one, E, K]
