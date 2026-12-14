import OMAStatements.S_oeis_a182142

open OMA.S_oeis_a182142 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182142.main) := fun h => by
  have M {m n : ℕ} (c : m.Coprime n) : sigma (m * n) = sigma m * sigma n := c.sum_divisors_mul
  have P {p : ℕ} (hp : p.Prime) : sigma p = 1 + p := by
    simpa [sigma, Finset.sum_range_succ] using Nat.sum_divisors_prime_pow (k := 1) (f := id) hp
  have s : sigma 136 = 270 := by decide
  obtain ⟨k, hk⟩ := h 136 9112 172923592 (by decide)
    (by rw [OMA.S_oeis_a182142.Ab, show 9112 = 136 * 67 by rfl, M (by decide), s, P (by norm_num : Nat.Prime 67)]; decide)
    (by rw [OMA.S_oeis_a182142.Ab, show 172923592 = 136 * 137 * 9281 by rfl, M (by decide), M (by decide : Nat.Coprime 136 137), s,
      P (by norm_num : Nat.Prime 137), P (by norm_num : Nat.Prime 9281)]; decide)
  exact absurd ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow (hk ▸ (by decide : 17 ∣ 136))) (by decide)
