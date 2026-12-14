import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic

/-!
# Full conditional ultrafilter probabilities (FCU) on power sets

Source: https://mathoverflow.net/questions/149532, question body
("FCU: for any nonempty `Ω`, there is a full conditional probability `P` on `2^Ω` with every
`P(- | A)` being an ultrafilter.").

We formalize FCU in Lean (which uses classical choice): for every nonempty type `Ω`, there
exists `P : Set Ω → Set Ω → ℝ` such that:
1. For every nonempty `A : Set Ω`, `P (·) A` is a `{0, 1}`-valued finitely additive
   probability on `Set Ω` with `P A A = 1` (specifically: `P X A = 0 ∨ P X A = 1`,
   `P ∅ A = 0`, `P A A = 1`, `P Set.univ A = 1`, and `P (X ∪ Y) A = P X A + P Y A` for
   disjoint `X, Y`).
2. For all `A ⊆ B ⊆ C` with `B` and `C` nonempty, `P A B * P B C = P A C`.

Credit: @yhay81

Not stated here: the ZF reverse-mathematics questions comparing FCP, FCU, BPI, and the
Hahn-Banach theorem, and the generalization to arbitrary Boolean algebras.
-/

namespace OMA.S_mo_149532

/-- For every nonempty type `Ω`, there exists a `{0, 1}`-valued full conditional probability
on `Set Ω` (FCU). -/
theorem main :
    ∀ {Ω : Type} [Nonempty Ω],
      ∃ P : Set Ω → Set Ω → ℝ,
        (∀ A : Set Ω, A.Nonempty →
          (∀ X : Set Ω, P X A = 0 ∨ P X A = 1) ∧
          P ∅ A = 0 ∧
          P A A = 1 ∧
          P Set.univ A = 1 ∧
          (∀ X Y : Set Ω, Disjoint X Y → P (X ∪ Y) A = P X A + P Y A)) ∧
        (∀ A B C : Set Ω, A ⊆ B → B ⊆ C → B.Nonempty → C.Nonempty →
          P A B * P B C = P A C) := by
  sorry

end OMA.S_mo_149532
