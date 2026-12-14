import Mathlib
/-! # Multidimensional hook length formula (direct coordinate-ray proposal)

Source: https://mathoverflow.net/questions/281537

This formalizes the natural direct generalization suggested by the question:
for a finite down-set in a three-dimensional grid, use the cells on the three
positive coordinate rays as the hook.  The theorem asserts the proposed hook
quotient for every such shape; its negation is witnessed by the nondegenerate
2 × 2 × 2 cube.
-/
namespace OMA.S_mo_281537
abbrev Cell (b : ℕ) := Fin b × Fin b × Fin b
def hook {b : ℕ} (S : Finset (Cell b)) (x : Cell b) : ℕ :=
  (S.filter fun y => x ≤ y ∧ ((x.1 = y.1 ∧ x.2.1 = y.2.1) ∨
    (x.1 = y.1 ∧ x.2.2 = y.2.2) ∨ (x.2.1 = y.2.1 ∧ x.2.2 = y.2.2))).card
abbrev Fill {b : ℕ} (S : Finset (Cell b)) :=
  {f : (↥S ≃ Fin S.card) // StrictMono f}
theorem main : ∀ (b : ℕ) (S : Finset (Cell b)), S.Nonempty →
    (∀ x ∈ S, ∀ y ≤ x, y ∈ S) →
    Nat.factorial S.card = Nat.card (Fill S) * ∏ x ∈ S, hook S x := by sorry
end OMA.S_mo_281537
