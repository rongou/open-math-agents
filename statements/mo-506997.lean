import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Presentation of the mod-2 cohomology ring of the exceptional Coxeter group H_4

Source: https://mathoverflow.net/questions/506997 (question body: the assertion that the
exceptional finite Coxeter group `H_4` of order `14400` can be described as an iterated semidirect
product `ℤ/2ℤ ⋊ (A_5 ⋊ ℤ/2ℤ)`).
Credit: @yhay81

We state the question's claim that there exist group homomorphisms
`φ₁ : Multiplicative (ZMod 2) →* MulAut (alternatingGroup (Fin 5))` and
`φ₂ : Multiplicative (ZMod 2) →* MulAut (SemidirectProduct (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2)) φ₁)`
such that the iterated semidirect product has order `14400` (`Nat.card ... = 14400`).
This claim is false (every such iterated semidirect product has order `60 * 2 * 2 = 240 ≠ 14400`),
and is refuted in the proof via `OMA.disproof`.

Not stated here: the presentation of the mod-2 cohomology ring `H^*(H_4; 𝔽_2)` or the true
structure of `H_4` (a central extension of `(A_5 × A_5) ⋊ C_2` by `C_2`).
-/

namespace OMA.S_mo_506997

theorem main :
    ∃ (φ₁ : Multiplicative (ZMod 2) →* MulAut (alternatingGroup (Fin 5)))
      (φ₂ : Multiplicative (ZMod 2) →*
        MulAut (SemidirectProduct (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2)) φ₁)),
      Nat.card (SemidirectProduct
        (SemidirectProduct (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2)) φ₁)
        (Multiplicative (ZMod 2)) φ₂) = 14400 := by
  sorry

end OMA.S_mo_506997
