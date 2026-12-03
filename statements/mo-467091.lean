import Mathlib

/-!
# Length distribution for the type A₂ Weyl group
MathOverflow question 467091 states the Chevalley–Solomon formula and asks
about its relationship with the Weyl character formula. For type A₂, we
verify the coefficients of its Poincaré polynomial by counting permutations
of three elements by inversion number. We do not formalize the relationship
with the character formula.

Source: https://mathoverflow.net/questions/467091
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_467091

def inversions (p : Fin 3 → Fin 3) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 < ij.2 ∧ p ij.2 < p ij.1)).card

theorem main : ∀ k : Fin 4,
    ((Finset.univ : Finset (Fin 3 → Fin 3)).filter
      (fun p => Function.Injective p ∧ inversions p = k.val)).card =
        if k.val = 0 ∨ k.val = 3 then 1 else 2 := by sorry

end OMA.S_mo_467091