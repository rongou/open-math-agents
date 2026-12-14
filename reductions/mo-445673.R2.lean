import OMAStatements.S_mo_445673

-- Credit: @bigdegenenergy

namespace OMA.R_mo_445673_R2

open Polynomial
open OMA.S_mo_445673 (f U)

/-- In dimensions three and four the zero eigenvalue can be removed, leaving an
irreducible quadratic and cubic respectively. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 3 → X ∣ f n ∧ Irreducible (f n /ₘ X)

/-- In larger dimensions with nonzero constant term the whole polynomial must
be irreducible: there is no factor `X` to remove. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → (f n).coeff 0 ≠ 0 → Irreducible (f n)

/-- In larger dimensions with zero constant term only the quotient is tested. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → (f n).coeff 0 = 0 → Irreducible (f n /ₘ X)

/-- The Galois-group remainder for either irreducible polynomial. -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (Irreducible (f n) → Nat.card (f n).Gal = (f n).natDegree.factorial) ∧
    (X ∣ f n → Irreducible (f n /ₘ X) →
      Nat.card (f n /ₘ X).Gal = (f n /ₘ X).natDegree.factorial)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_445673.main := by
  intro low nonsingular singular galois n hn
  refine ⟨?_, galois n hn⟩
  by_cases hsmall : n ≤ 3
  · exact Or.inr (low n hn hsmall)
  · have hlarge : 4 ≤ n := by omega
    by_cases hzero : (f n).coeff 0 = 0
    · exact Or.inr ⟨X_dvd_iff.mpr hzero, singular n hlarge hzero⟩
    · exact Or.inl (nonsingular n hlarge hzero)

end OMA.R_mo_445673_R2
