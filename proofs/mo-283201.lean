import OMAStatements.S_mo_283201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hdisc hL hF
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  have hA : (p : ℤ) * s₂ = p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 := by
    linear_combination -(hF 1 0)
  have hC : (p : ℤ) * s₀ = p * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 := by
    linear_combination -(hF 0 1)
  have hB : (p : ℤ) * s₁ = 2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ := by
    linear_combination -(hF 1 1) + hF 1 0 + hF 0 1
  set D := u₁ * v₂ - u₂ * v₁ with hD
  have hkey : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (m ^ 2 - 4 * p * n) * D ^ 2 := by
    linear_combination ((p : ℤ) * s₁ + (2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) +
      2 * n * v₁ * v₂)) * hB - 4 * ((p : ℤ) * s₀) * hA -
      4 * (p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2) * hC
  -- p does not divide m
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro h
    apply hdisc
    exact dvd_sub (by rw [pow_two]; exact dvd_mul_of_dvd_left h m)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) 4) n)
  -- the basis vectors lie in the lattice
  have h1 : (p : ℤ) ∣ m * u₁ + n * v₁ := (hL u₁ v₁).2 ⟨1, 0, by ring, by ring⟩
  have h2 : (p : ℤ) ∣ m * u₂ + n * v₂ := (hL u₂ v₂).2 ⟨0, 1, by ring, by ring⟩
  have hpD : (p : ℤ) ∣ D := by
    have : (p : ℤ) ∣ m * D := by
      have e : m * D = v₂ * (m * u₁ + n * v₁) - v₁ * (m * u₂ + n * v₂) := by rw [hD]; ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    rcases hpZ.dvd_or_dvd this with h | h
    · exact absurd h hpm
    · exact h
  obtain ⟨k, hk⟩ := hpD
  -- a lattice vector (x0, 1)
  have hcop : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd hpZ).2 hpm
  obtain ⟨s, t, hst⟩ := hcop
  have hx0 : (p : ℤ) ∣ m * (-n * t) + n * 1 := ⟨n * s, by linear_combination (-n) * hst⟩
  obtain ⟨c, d, hc1, hc2⟩ := (hL (-n * t) 1).1 hx0
  have hp1 : (p : ℤ) ∣ m * p + n * 0 := ⟨m, by ring⟩
  obtain ⟨a, b, ha1, ha2⟩ := (hL p 0).1 hp1
  have hdet : (p : ℤ) = D * (a * d - b * c) := by
    rw [hD]
    linear_combination (p : ℤ) * hc2 + (c * v₁ + d * v₂) * ha1 - (c * u₁ + d * u₂) * ha2
  rw [hk] at hdet
  have hk1 : k * (a * d - b * c) = 1 := by
    have : (p : ℤ) * (k * (a * d - b * c)) = p * 1 := by linear_combination -hdet
    exact mul_left_cancel₀ hp0 this
  have hD2 : D ^ 2 = (p : ℤ) ^ 2 := by
    rw [hk]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk1 with h | h <;> rw [h] <;> ring
  rw [hD2] at hkey
  have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (p : ℤ) ^ 2 * (m ^ 2 - 4 * p * n) := by
    linear_combination hkey
  exact mul_left_cancel₀ hp2 this
