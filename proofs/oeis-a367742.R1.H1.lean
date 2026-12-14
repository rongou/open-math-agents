import OMAReductions.R_oeis_a367742_R1

namespace OMA.A367742H1

def g (n : ℕ) : ℕ := if n = 0 then 0 else if n % 2 = 0 then 2 ^ n else 3 * n

lemma g_zero : g 0 = 0 := by
  unfold g
  rw [if_pos rfl]

lemma g_even {n : ℕ} (h0 : n ≠ 0) (h : n % 2 = 0) : g n = 2 ^ n := by
  unfold g
  rw [if_neg h0, if_pos h]

lemma g_odd {n : ℕ} (h : n % 2 = 1) : g n = 3 * n := by
  have h0 : n ≠ 0 := by omega
  have h2 : ¬ n % 2 = 0 := by omega
  unfold g
  rw [if_neg h0, if_neg h2]

lemma g_inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : g i = g j) : i = j := by
  rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
  · rw [g_even (by omega) hi2, g_even (by omega) hj2] at h
    exact Nat.pow_right_injective (le_refl 2) h
  · rw [g_even (by omega) hi2, g_odd hj2] at h
    have hd : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
    rw [h] at hd
    omega
  · rw [g_odd hi2, g_even (by omega) hj2] at h
    have hd : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    rw [← h] at hd
    omega
  · rw [g_odd hi2, g_odd hj2] at h
    omega

lemma g_pos (n : ℕ) (hn : 1 ≤ n) : 0 < g n := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [g_even (by omega) h2]
    positivity
  · rw [g_odd h2]
    omega

lemma g_gcd (n : ℕ) (hn : 3 < n) :
    1 < Nat.gcd (g n) (g (n - 2)) ∧ 1 < Nat.gcd (g n) n ∧ Nat.gcd (g n) (g (n - 1)) = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [g_even (by omega) h2, g_even (by omega) (by omega : (n - 2) % 2 = 0),
      g_odd (by omega : (n - 1) % 2 = 1)]
    have hpos : 0 < Nat.gcd (2 ^ n) n := Nat.gcd_pos_of_pos_left _ (by positivity)
    have hpos' : 0 < Nat.gcd (2 ^ n) (2 ^ (n - 2)) := Nat.gcd_pos_of_pos_left _ (by positivity)
    have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2m : 2 ∣ 2 ^ (n - 2) := dvd_pow_self 2 (by omega)
    have hdn : 2 ∣ n := Nat.dvd_of_mod_eq_zero h2
    have a1 := Nat.le_of_dvd hpos' (Nat.dvd_gcd h2n h2m)
    have a2 := Nat.le_of_dvd hpos (Nat.dvd_gcd h2n hdn)
    have hodd : Odd (3 * (n - 1)) := Nat.odd_iff.mpr (by omega)
    have hc : Nat.Coprime (2 ^ n) (3 * (n - 1)) :=
      Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hodd)
    exact ⟨by omega, by omega, hc⟩
  · rw [g_odd h2, g_odd (by omega : (n - 2) % 2 = 1),
      g_even (by omega) (by omega : (n - 1) % 2 = 0)]
    have hpos' : 0 < Nat.gcd (3 * n) (3 * (n - 2)) := Nat.gcd_pos_of_pos_left _ (by omega)
    have a1 := Nat.le_of_dvd hpos' (Nat.dvd_gcd (dvd_mul_right 3 n) (dvd_mul_right 3 (n - 2)))
    have hodd : Odd (3 * n) := Nat.odd_iff.mpr (by omega)
    have hc : Nat.Coprime (3 * n) (2 ^ (n - 1)) :=
      (Nat.Coprime.pow_left (n - 1) (Nat.coprime_two_left.mpr hodd)).symm
    refine ⟨by omega, ?_, hc⟩
    rw [Nat.gcd_mul_left_left]
    omega

end OMA.A367742H1

theorem OMA.solution : OMA.R_oeis_a367742_R1.H1 := by
  unfold OMA.R_oeis_a367742_R1.H1 OMA.S_oeis_a367742.Valid
  exact ⟨OMA.A367742H1.g, OMA.A367742H1.g_zero, OMA.A367742H1.g_inj,
    OMA.A367742H1.g_pos, OMA.A367742H1.g_gcd⟩
