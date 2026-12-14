import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Connected components of (ℝ \ {0})^n

Source: https://mathoverflow.net/questions/510007 (comment (4) on the question).
In describing the regular CW structure of real toric varieties, the comment notes that there are
`2^n` top cells, corresponding to the connected components of `(ℝ_{>0} ∪ ℝ_{<0})^n`.

Conventions:
* `(ℝ \ {0})^n` is represented as `NonzeroVec n := {x : Fin n → ℝ // ∀ i, x i ≠ 0}` with the
  subspace topology inherited from the product topology on `Fin n → ℝ`.
* The sign pattern of `x : NonzeroVec n` is `fun i : Fin n => decide (0 < x.1 i)`.
* We prove that this sign pattern induces an equivalence
  `ConnectedComponents (NonzeroVec n) ≃ (Fin n → Bool)`, and hence
  `Nat.card (ConnectedComponents (NonzeroVec n)) = 2 ^ n`.

Credit: @yhay81

Not stated here: Bruhat/Schubert cells, Coxeter elements, Bott towers, or CW structures on
real toric varieties.
-/

namespace OMA.S_mo_510007

/-- The space `(ℝ \ {0})^n` of `n`-tuples of nonzero real numbers. -/
abbrev NonzeroVec (n : ℕ) : Type := {x : Fin n → ℝ // ∀ i : Fin n, x i ≠ 0}

theorem main :
    ∀ (n : ℕ),
      (∃ e : ConnectedComponents (NonzeroVec n) ≃ (Fin n → Bool),
        ∀ x : NonzeroVec n, e (ConnectedComponents.mk x) = fun i => decide (0 < x.1 i)) ∧
      Nat.card (ConnectedComponents (NonzeroVec n)) = 2 ^ n := by
  sorry

end OMA.S_mo_510007
