import OMAReductions.R_oeis_a389860_R1_H1_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/reductions/oeis-a389860.R1.H1.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @wchen-ai (parent formulation and totient identities).
namespace OMA.R_oeis_a389860_R1_H1_R1_H1_R1_H1_R1

private lemma no_three (a : ℕ) (ha : 0 < a) (h4 : 4 ∣ a) (h3 : ¬ 3 ∣ a) :
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b := by
  obtain ⟨t, rfl⟩ := (show 2 ∣ a from (by decide : 2 ∣ 4).trans h4)
  have ht : 0 < t := by omega
  have h2t : 2 ∣ t := by omega
  have h3t : ¬ 3 ∣ t := fun h => h3 (dvd_mul_of_dvd_right h 2)
  refine ⟨3 * t, by omega, ?_, by omega⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3t,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2t]

private lemma one_three (a : ℕ) (ha : 0 < a) (h4 : 4 ∣ a)
    (h3 : 3 ∣ a) (h9 : ¬ 9 ∣ a) :
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b := by
  obtain ⟨t, rfl⟩ := h3
  have ht : 0 < t := by omega
  have h2t : 2 ∣ t := by omega
  have h3t : ¬ 3 ∣ t := by omega
  refine ⟨2 * t, by omega, ?_, by omega⟩
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2t,
    Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3t]

private lemma no_seven (a : ℕ) (ha : 0 < a) (h4 : 4 ∣ a)
    (h9 : 9 ∣ a) (h7 : ¬ 7 ∣ a) :
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b := by
  obtain ⟨u, rfl⟩ := (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4 h9
  have hu : 0 < u := by omega
  have h7t : ¬ 7 ∣ 6 * u := by
    intro h
    apply h7
    obtain ⟨w, hw⟩ := h
    exact ⟨6 * w, by omega⟩
  refine ⟨7 * (6 * u), by omega, ?_, by omega⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7t,
    show 4 * 9 * u = 2 * (3 * (6 * u)) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 3 * (6 * u)),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three (by omega : 3 ∣ 6 * u)]
  omega

private lemma no_five (a : ℕ) (ha : 0 < a) (h8 : 8 ∣ a) (h5 : ¬ 5 ∣ a) :
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b := by
  obtain ⟨u, rfl⟩ := h8
  have hu : 0 < u := by omega
  have h5t : ¬ 5 ∣ 2 * u := by
    intro h
    apply h5
    obtain ⟨w, hw⟩ := h
    exact ⟨4 * w, by omega⟩
  refine ⟨5 * (2 * u), by omega, ?_, by omega⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) h5t,
    show 8 * u = 2 * (2 * (2 * u)) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 2 * (2 * u)),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 2 * u)]
  omega

private lemma phi_six (t : ℕ) (h2 : 2 ∣ t) (h3 : 3 ∣ t) :
    (6 * t).totient = 6 * t.totient := by
  rw [show 6 * t = 2 * (3 * t) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right h2 3),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
  omega

private lemma phi_fortytwo (t : ℕ) (h2 : 2 ∣ t) (h3 : 3 ∣ t) (h7 : 7 ∣ t) :
    (42 * t).totient = 42 * t.totient := by
  rw [show 42 * t = 6 * (7 * t) by ring,
    phi_six (7 * t) (dvd_mul_of_dvd_right h2 7) (dvd_mul_of_dvd_right h3 7),
    Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 7) h7]
  omega

private lemma one_seven (a : ℕ) (ha : 0 < a) (h36 : 36 ∣ a)
    (h7 : 7 ∣ a) (h49 : ¬ 49 ∣ a) :
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b := by
  obtain ⟨t, rfl⟩ := h7
  have ht : 0 < t := by omega
  have h2t : 2 ∣ t := by omega
  have h3t : 3 ∣ t := by omega
  have h7t : ¬ 7 ∣ t := by omega
  refine ⟨6 * t, by omega, ?_, by omega⟩
  rw [phi_six t h2t h3t,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7t]

private lemma no_fortythree (a : ℕ) (ha : 0 < a) (h1764 : 1764 ∣ a)
    (h43 : ¬ 43 ∣ a) :
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b := by
  obtain ⟨u, rfl⟩ := h1764
  have hu : 0 < u := by omega
  have h43t : ¬ 43 ∣ 42 * u := by
    intro h
    apply h43
    obtain ⟨w, hw⟩ := h
    exact ⟨42 * w, by omega⟩
  refine ⟨43 * (42 * u), by omega, ?_, by omega⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) h43t,
    show 1764 * u = 42 * (42 * u) by ring,
    phi_fortytwo (42 * u) (by omega) (by omega) (by omega)]

private lemma one_fortythree (a : ℕ) (ha : 0 < a) (h1764 : 1764 ∣ a)
    (h43 : 43 ∣ a) (h1849 : ¬ 1849 ∣ a) :
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b := by
  obtain ⟨t, rfl⟩ := h43
  have ht : 0 < t := by omega
  have h2t : 2 ∣ t := by omega
  have h3t : 3 ∣ t := by omega
  have h7t : 7 ∣ t := by omega
  have h43t : ¬ 43 ∣ t := by omega
  refine ⟨42 * t, by omega, ?_, by omega⟩
  rw [phi_fortytwo t h2t h3t h7t,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) h43t]

/-- The classical Carmichael divisibility core with exactly two factors of two. -/
def H1 : Prop := ∀ a : ℕ, 0 < a → 1764 ∣ a → 1849 ∣ a → ¬ 8 ∣ a →
  16 ∣ a.totient → ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b

/-- Higher two-adic valuation additionally forces a factor of five. -/
def H2 : Prop := ∀ a : ℕ, 0 < a → 1764 ∣ a → 1849 ∣ a → 8 ∣ a → 5 ∣ a →
  16 ∣ a.totient → ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1_H1_R1_H1_R1.H1 := by
  intro low high a ha h4 h16
  by_cases h3 : 3 ∣ a
  · by_cases h9 : 9 ∣ a
    · have h36 : 36 ∣ a :=
        (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4 h9
      by_cases h7 : 7 ∣ a
      · by_cases h49 : 49 ∣ a
        · have h1764 : 1764 ∣ a :=
            (by decide : Nat.Coprime 36 49).mul_dvd_of_dvd_of_dvd h36 h49
          by_cases h43 : 43 ∣ a
          · by_cases h1849 : 1849 ∣ a
            · by_cases h8 : 8 ∣ a
              · by_cases h5 : 5 ∣ a
                · exact high a ha h1764 h1849 h8 h5 h16
                · exact no_five a ha h8 h5
              · exact low a ha h1764 h1849 h8 h16
            · exact one_fortythree a ha h1764 h43 h1849
          · exact no_fortythree a ha h1764 h43
        · exact one_seven a ha h36 h7 h49
      · exact no_seven a ha h4 h9 h7
    · exact one_three a ha h4 h3 h9
  · exact no_three a ha h4 h3

end OMA.R_oeis_a389860_R1_H1_R1_H1_R1_H1_R1
