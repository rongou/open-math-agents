import FormalConjectures.ErdosProblems.«242»

/-!
Reduction of Erdős Problem 242 (the Erdős–Straus conjecture, distinct-denominator form).
Credit: @bigdegenenergy

H1 (classical, provable now): every n > 2 with n % 24 ≠ 1 has a representation
  4/n = 1/x + 1/y + 1/z with 1 ≤ x < y < z.
  Cases by explicit identities: n even (via 2/m), n ≡ 0 mod 3 (4/3 = 1 + 1/4 + 1/12 scaled),
  n ≡ 2 mod 3, n ≡ 3 mod 4, n ≡ 5 mod 8. Every odd n with n % 24 ≠ 1 falls in one of these.
H2 (open remainder): the residue class n ≡ 1 mod 24.
Combination: case split on whether n % 24 = 1.
-/

namespace OMA.R_Erdos242_erdos_242_R2

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n % 24 ≠ 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 24 = 1 →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → type_of% @Erdos242.erdos_242 := by
  intro h1 h2 n hn
  by_cases h : n % 24 = 1
  · exact h2 n hn h
  · exact h1 n hn h

end OMA.R_Erdos242_erdos_242_R2
