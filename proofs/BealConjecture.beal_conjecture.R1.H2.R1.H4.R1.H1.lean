import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

private lemma pow_even_mod8 {x e : ℕ} (he : 3 ≤ e) (hx : x % 2 = 0) : x ^ e % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 8 ∣ 2 ^ 3)
    (dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero hx) 3) (pow_dvd_pow x he)))

private lemma pow_odd_mod8 {x e : ℕ} (ho : e % 2 = 1) (hx : x % 2 = 1) : x ^ e % 8 = x % 8 := by
  have hsq : x ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]; generalize h : x % 8 = r
    rcases (by omega : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) with rfl | rfl | rfl | rfl <;> decide
  rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2),
    hsq, one_pow, show (1 : ℕ) % 8 = 1 by decide, one_mul, Nat.mod_mod]

private lemma pow4_mod8 (c : ℕ) : (c % 2 = 0 ∧ c ^ 4 % 8 = 0) ∨ (c % 2 = 1 ∧ c ^ 4 % 8 = 1) := by
  have h : c ^ 4 % 8 = (c % 8) ^ 4 % 8 := Nat.pow_mod c 4 8
  have h2 : c % 2 = (c % 8) % 2 := by omega
  have hr : c % 8 < 8 := Nat.mod_lt c (by decide)
  generalize c % 8 = r at h h2 hr
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [h, h2]; decide)

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1.H1 := by
  intro A B C p q hcop hp hp2 hq hq2 heq
  have hmod : (A ^ p % 8 + B ^ q % 8) % 8 = C ^ 4 % 8 := by rw [← Nat.add_mod, heq]
  rcases Nat.mod_two_eq_zero_or_one A with hA | hA <;>
  rcases Nat.mod_two_eq_zero_or_one B with hB | hB
  · exact absurd (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hA)
      (Nat.dvd_of_mod_eq_zero hB)) (by decide)
  · rw [pow_even_mod8 hp hA, pow_odd_mod8 hq2 hB] at hmod
    rcases pow4_mod8 C with ⟨_, hC⟩ | ⟨_, hC⟩
    · omega
    · exact Or.inr (Or.inl ⟨Nat.dvd_of_mod_eq_zero hA, by omega⟩)
  · rw [pow_odd_mod8 hp2 hA, pow_even_mod8 hq hB] at hmod
    rcases pow4_mod8 C with ⟨_, hC⟩ | ⟨_, hC⟩
    · omega
    · exact Or.inr (Or.inr ⟨Nat.dvd_of_mod_eq_zero hB, by omega⟩)
  · rw [pow_odd_mod8 hp2 hA, pow_odd_mod8 hq2 hB] at hmod
    rcases pow4_mod8 C with ⟨hC2, hC⟩ | ⟨_, hC⟩
    · exact Or.inl ⟨Nat.dvd_of_mod_eq_zero hC2, Nat.dvd_of_mod_eq_zero (by omega)⟩
    · omega
