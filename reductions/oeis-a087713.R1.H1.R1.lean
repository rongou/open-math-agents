import OMAReductions.R_oeis_a087713_R1

-- Reduction oeis-a087713.R1.H1.R1 of step oeis-a087713.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a087713_R1_H1_R1

open OMA.S_oeis_a087713

/-- A record cannot first attain the odd prime `q` after all the candidates
`2 * q - 1` and `2 * q + 1`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q ≠ 2 → termAtPrime p = q →
    (∀ r < p, r.Prime → termAtPrime r < q) → ¬ 4 * q ≤ p + 1

/-- A greatest prime factor of the product of the two neighbours divides that product. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → termAtPrime p = q →
    q ∣ (p - 1) * (p + 1)

theorem main : H1 → H2 → OMA.R_oeis_a087713_R1.H1 := by
  intro hlate hfactor p q hp hq hq2 hterm hrecord
  by_cases hp2 : p = 2
  · subst p
    rw [OMA.R_oeis_a087713_R1.term_two] at hterm
    subst q
    left
    norm_num
  have hp' : 2 < p := by
    have := hp.two_le
    omega
  by_cases hm : (2 * q - 1).Prime
  · exact Or.inl hm
  by_cases hp'q : (2 * q + 1).Prime
  · exact Or.inr hp'q
  exfalso
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have even_of_eq_add_one : ∀ {k : ℕ}, k * q + 1 = p → Even k := by
    intro k hk
    by_contra hke
    have hkodd : Odd k := Nat.not_even_iff_odd.mp hke
    have hkqodd : Odd (k * q) := hkodd.mul hqodd
    have hpeven : Even p := by
      rw [← hk]
      exact hkqodd.add_one
    exact (Nat.not_even_iff_odd.mpr hpodd) hpeven
  have even_of_eq_succ : ∀ {k : ℕ}, k * q = p + 1 → Even k := by
    intro k hk
    by_contra hke
    have hkodd : Odd k := Nat.not_even_iff_odd.mp hke
    have hkqodd : Odd (k * q) := hkodd.mul hqodd
    have hpodd' : Odd (p + 1) := by
      rw [← hk]
      exact hkqodd
    exact (Nat.not_odd_iff_even.mpr hpodd.add_one) hpodd'
  have two_le_of_even_pos : ∀ {k : ℕ}, 0 < k → Even k → 2 ≤ k := by
    intro k hk hke
    obtain ⟨j, hj⟩ := hke
    omega
  have eq_two_of_bound : ∀ {k : ℕ}, 0 < k → Even k → k * q < 4 * q → k = 2 := by
    intro k hk hke hbound
    have hk2 := two_le_of_even_pos hk hke
    by_contra hkne
    have hk4 : 4 ≤ k := by
      obtain ⟨j, hj⟩ := hke
      omega
    have hmul := Nat.mul_le_mul_right q hk4
    omega
  apply hlate p q hp hq hq2 hterm hrecord
  by_contra! hsmall
  rcases (Nat.Prime.dvd_mul hq).mp (hfactor p q hp hq hterm) with hd | hd
  · obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := by
      by_contra! hk0
      have hkz : k = 0 := by omega
      subst k
      simp at hk
      omega
    have hke : Even k := even_of_eq_add_one (by rw [mul_comm]; omega)
    have hk2 : k = 2 := eq_two_of_bound hkpos hke (by
      rw [mul_comm k q, mul_comm 4 q]
      omega)
    apply hp'q
    have heq : p = 2 * q + 1 := by
      rw [hk2] at hk
      omega
    rw [← heq]
    exact hp
  · obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := by
      by_contra! hk0
      have hkz : k = 0 := by omega
      subst k
      simp at hk
    have hke : Even k := even_of_eq_succ (by rw [mul_comm]; exact hk.symm)
    have hk2 : k = 2 := eq_two_of_bound hkpos hke (by
      rw [mul_comm k q, mul_comm 4 q]
      omega)
    apply hm
    have heq : p = 2 * q - 1 := by
      rw [hk2] at hk
      have := hq.two_le
      omega
    rw [← heq]
    exact hp

end OMA.R_oeis_a087713_R1_H1_R1
