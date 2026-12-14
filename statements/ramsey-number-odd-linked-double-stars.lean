import Mathlib

/-!
# Ramsey numbers of odd-linked double stars

Source: https://arxiv.org/html/2611.19632v1#Thmconjecture2
Credit: @Eloitor

Karamchedu, Karamchedu, Klawe and Vindas-Meléndez, Conjecture 2 in Section 4.
Reversing the path interchanges the stars, so we allow both orders of n and m
as in the conjecture.
-/

namespace OMA.S_ramsey_number_odd_linked_double_stars

open SimpleGraph

/-- The path includes both star centres. The other two summands index their
respective leaves. The relation is symmetrized by `fromRel`. -/
def oddLinkedDoubleStar (n m p : ℕ) :
    SimpleGraph (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl i, .inl j => (pathGraph (2 * p + 1)).Adj i j
    | .inl i, .inr (.inl _) => i = 0
    | .inl i, .inr (.inr _) => i = Fin.last (2 * p)
    | _, _ => False

/-- The red edges form G and the blue edges form its complement.
Containment via an injective homomorphism allows extra edges in either colour. -/
def ramseyOrders {V : Type} (T : SimpleGraph V) : Set ℕ :=
  {N | 0 < N ∧ ∀ G : SimpleGraph (Fin N), T ⊑ G ∨ T ⊑ Gᶜ}

/-- The proposed value is the least positive order forcing a monochromatic copy. -/
theorem main :
    ∀ n m p : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ p →
      IsLeast (ramseyOrders (oddLinkedDoubleStar n m p))
        (max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1)) := by
  sorry

end OMA.S_ramsey_number_odd_linked_double_stars
