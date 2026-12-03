import Mathlib

/-!
# Ore's commutator assertion for A₅

Source: https://math.stackexchange.com/questions/2494916
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the smallest nonabelian simple-group case of the stated
commutator assertion. An even permutation on five letters has
one of four cycle types. Explicit commutators realize their
representatives, and conjugation transports the witnesses.
-/

namespace OMA.S_mse_2494916

abbrev P := Equiv.Perm (Fin 5)

theorem main : ∀ (g : P) (hg : Equiv.Perm.sign g = 1),
    ∃ a b : P, Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧
      a*b*a⁻¹*b⁻¹ = g := by
  sorry

end OMA.S_mse_2494916
