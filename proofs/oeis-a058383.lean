import OMAStatements.S_oeis_a058383

namespace OeisA058383Proof

private theorem totient_prime_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p * m).totient ≤ (p - 1) * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  rw [← mul_assoc, ← pow_succ', Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hr).pow_left _),
    Nat.totient_prime_pow_succ hp]
  calc
    p ^ k * (p - 1) * r.totient ≤ p ^ k * (p - 1) * r :=
      Nat.mul_le_mul_left _ r.totient_le
    _ = (p - 1) * (p ^ k * r) := by ring

private theorem totient_two_three (a b r : ℕ) (h2 : Nat.Coprime 2 r)
    (h3 : Nat.Coprime 3 r) :
    (2 ^ (a + 1) * (3 ^ (b + 1) * r)).totient = 2 * (2 ^ a * 3 ^ b) * r.totient := by
  have h23 : Nat.Coprime 2 3 := by decide
  rw [Nat.totient_mul (((h23.pow_right _).mul_right h2).pow_left _),
    Nat.totient_mul (h3.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.totient_prime_pow_succ Nat.prime_three]
  ring

private theorem totient_six (m : ℕ) (hm : 0 < m) :
    (6 * m).totient ≤ 2 * m ∧
      ((6 * m).totient = 2 * m → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 6 * m = 2 ^ a * 3 ^ b) := by
  obtain ⟨a, s, hs, hms⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  obtain ⟨b, r, hr, hsr⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show s ≠ 0 by rintro rfl; simp_all) 3 (by decide)
  have h2 : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    hs (hsr ▸ dvd_mul_of_dvd_right h _)
  have h3 : Nat.Coprime 3 r := Nat.prime_three.coprime_iff_not_dvd.mpr hr
  have hx : 6 * m = 2 ^ (a + 1) * (3 ^ (b + 1) * r) := by rw [hms, hsr]; ring
  have ht := hx ▸ totient_two_three a b r h2 h3
  have he : 2 * m = 2 * (2 ^ a * 3 ^ b) * r := by rw [hms, hsr]; ring
  refine ⟨?_, fun h => ?_⟩
  · rw [ht, he]
    exact Nat.mul_le_mul_left _ r.totient_le
  · rw [ht, he] at h
    have hc : 0 < (2 * (2 ^ a * 3 ^ b) : ℕ) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
    have hf := Nat.eq_of_mul_eq_mul_left hc h
    have hr0 : r ≠ 0 := by rintro rfl; simp_all
    have hr1 : r = 1 := by
      by_contra hn
      have := Nat.totient_lt r (by omega)
      omega
    exact ⟨a + 1, b + 1, Nat.succ_pos _, Nat.succ_pos _, by simpa [hr1] using hx⟩

end OeisA058383Proof

open OeisA058383Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a058383.main := by
  intro x hx
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Nat.totient_even (by omega : 2 < x)
    obtain ⟨v, hv⟩ := Nat.totient_even (by omega : 2 < x - 1)
    have hm : x % 6 = 1 ∨ x % 6 = 4 := by omega
    let m := x / 6
    rcases hm with hm | hm
    · have hsub : x - 1 = 6 * m := by dsimp [m]; omega
      obtain ⟨hle, hcase⟩ := totient_six m (by dsimp [m]; omega)
      have hlt := Nat.totient_lt x (by omega)
      rw [hsub] at h
      have hp := (Nat.totient_eq_iff_prime (by omega : 0 < x)).mp (by omega)
      obtain ⟨a, b, ha, hb, hab⟩ := hcase (by dsimp [m] at *; omega)
      exact ⟨hp, a, b, ha, hb, by omega⟩
    · have hx2 : x = 2 * (3 * m + 2) := by dsimp [m]; omega
      have hx3 : x - 1 = 3 * (2 * m + 1) := by dsimp [m]; omega
      have h2 := totient_prime_mul_le Nat.prime_two (3 * m + 2)
      have h3 := totient_prime_mul_le Nat.prime_three (2 * m + 1)
      norm_num at h2 h3
      rw [hx3] at h
      nth_rw 1 [hx2] at h
      dsimp [m] at *
      omega
  · rintro ⟨hp, a, b, ha, hb, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
    have hf : (2 ^ (c + 1) * 3 ^ (d + 1)).totient = 2 * (2 ^ c * 3 ^ d) := by
      simpa using totient_two_three c d 1 (Nat.coprime_one_right _) (Nat.coprime_one_right _)
    have h6 : 2 ^ (c + 1) * 3 ^ (d + 1) = 6 * (2 ^ c * 3 ^ d) := by ring
    rw [Nat.totient_prime hp, Nat.add_sub_cancel_left, hf, h6]
    omega
