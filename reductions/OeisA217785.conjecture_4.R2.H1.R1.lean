import OMAReductions.R_OeisA217785_conjecture_4_R2
import Mathlib

/-! In prime degree, rational irreducibility gives irreducible reductions
through the prime-order Frobenius argument. Odd composite degrees remain. -/
namespace OMA.R_OeisA217785_conjecture_4_R2_H1_R1
open Polynomial OeisA217785

/-- Rational irreducibility of Sun's polynomial in odd prime degrees above three. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n.Prime → Irreducible ((polyS n).map (Int.castRingHom ℚ))

/-- The composite odd degrees in the original problem. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → ¬ n.Prime →
  ∃ p : ℕ, p.Prime ∧ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))

/-- Prime-degree irreducible integer polynomials have irreducible reductions. -/
def H3 : Prop := ∀ P : ℤ[X], P.natDegree.Prime → Irreducible (P.map (Int.castRingHom ℚ)) →
  ∃ p : ℕ, p.Prime ∧ Irreducible (P.map (Int.castRingHom (ZMod p)))

section
open private series_coeff series_degree_le from OMAReductions.R_OeisA217785_conjecture_4_R2

theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R2.H1 := by
  intro rat comp lift n hn ho
  by_cases hp : n.Prime
  · apply lift (polyS n) _ (rat n hn hp)
    have hd : (polyS n).natDegree = n := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · simpa using series_degree_le ℤ n
      · have h := series_coeff ℤ n n
        simp at h
        rw [h]
        positivity
    rwa [hd]
  · exact comp n hn ho hp
end
end OMA.R_OeisA217785_conjecture_4_R2_H1_R1
