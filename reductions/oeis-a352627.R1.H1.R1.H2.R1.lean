import OMAReductions.R_oeis_a352627_R1_H1_R1

-- Credit: @Aranduil

namespace OMA.R_oeis_a352627_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) →
    ∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = p

def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → 2000 < n →
    ∃ c d s t : ℕ,
      s ^ 2 * t + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3

lemma normProduct {m n : ℕ} (hm : ∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = m)
    (hn : ∃ c d : ℕ, c ^ 2 + 2 * d ^ 2 = n) :
    ∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = m * n := by
  obtain ⟨a, b, hm⟩ := hm
  obtain ⟨c, d, hn⟩ := hn
  refine ⟨((a : ℤ) * c - 2 * b * d).natAbs, a * d + b * c, ?_⟩
  rw [← hm, ← hn]
  zify
  simp only [sq_abs]
  ring

lemma normFromFactors (split : H1) (t : ℕ)
    (ht : ∀ p : ℕ, p.Prime → p ∣ t → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = t := by
  induction t using Nat.recOnMul with
  | zero => exact ⟨0, 0, rfl⟩
  | one => exact ⟨1, 0, rfl⟩
  | prime p hp =>
    rcases ht p hp (dvd_refl p) with rfl | h
    · exact ⟨0, 1, rfl⟩
    · exact split p hp h
  | mul a b ha hb =>
    exact normProduct (ha fun p hp h => ht p hp (dvd_mul_of_dvd_left h b))
      (hb fun p hp h => ht p hp (dvd_mul_of_dvd_right h a))

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H1_R1.H2 := by
  intro split shift n hn hn'
  obtain ⟨c, d, s, t, hs, ht⟩ := shift n hn hn'
  obtain ⟨a, b, hab⟩ := normFromFactors split t ht
  refine ⟨s * a, s * b, c, d, ?_⟩
  rw [← hs, ← hab]
  ring

end OMA.R_oeis_a352627_R1_H1_R1_H2_R1