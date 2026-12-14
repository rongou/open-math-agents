import OMAReductions.R_mo_144208_R1_H4_R1
import Mathlib

-- Reduction mo-144208.R1.H4.R1.H3.R2 of step mo-144208.R1.H4.R1.H3
-- Credit: @vikrant1998

namespace OMA.R_mo_144208_R1_H4_R1_H3_R2

open Finset

/-- The fourth-power case, in which c is 4a+1 or 4a+2. -/
def H1 : Prop := ∀ a c n : ℕ,
  0 < a → 5 ≤ n → n % 4 = 2 → a * 4 < c → c + 2 ≤ a * 4 + 4 →
  (∑ k ∈ Icc 1 n, k ^ a)^4 ≠ ∑ k ∈ Icc 1 n, k ^ c

/-- Higher powers with n congruent to 2 modulo 8. -/
def H2 : Prop := ∀ a b c n : ℕ,
  0 < a → 5 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 2 → 5 ≤ n →
  (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c

/-- Higher powers with n congruent to 6 modulo 8. -/
def H3 : Prop := ∀ a b c n : ℕ,
  0 < a → 5 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 6 →
  (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c

theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1_H4_R1.H3 := by
  intro h1 h2 h3 a b c n ha hb hc hgap hn hn5 he
  rcases (show b = 4 ∨ 5 ≤ b by omega) with rfl | hb5
  · exact h1 a c n ha hn5 hn hc hgap he
  · rcases (show n % 8 = 2 ∨ n % 8 = 6 by omega) with h | h
    · exact h2 a b c n ha hb5 hc hgap h hn5 he
    · exact h3 a b c n ha hb5 hc hgap h he

end OMA.R_mo_144208_R1_H4_R1_H3_R2
