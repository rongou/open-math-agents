import OMAStatements.S_oeis_a218465

-- Reduction oeis-a218465.R1 of A218465: Least integer b>2n+1 such that the numbers written as [1,3,...,2n+1] in base b are both prime.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a218465_R1

open OMA.S_oeis_a218465 Polynomial

/-- Infinitely many bases give simultaneous prime values for the two digit polynomials. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    {b : ℕ | 2 * n + 1 < b ∧ (forward n b).Prime ∧ (backward n b).Prime}.Infinite

/-- A prime modulus below the stated bound makes the odd-coefficient polynomial irreducible. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p < (n + 1) * (n + 2) ∧
      Irreducible ((S n).map (Int.castRingHom (ZMod p)))

/-- The rational Galois group is the full symmetric group on the roots. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Nonempty (((S n).map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a218465.main := by
  intro h1 h2 h3 n hn
  exact ⟨h1 n hn, h2 n hn, h3 n hn⟩

end OMA.R_oeis_a218465_R1
