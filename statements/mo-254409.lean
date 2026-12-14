import Mathlib

/-!
# A rigidly moved fern over another fern

Source: https://mathoverflow.net/questions/254409

A planar fern is considered through its compact geometric support. The base is
uncountable and the fiber is nonempty. This covers fern supports given by
turtle realizations of L-systems with these properties.

In the construction below the base retains its planar metric. The fiber is
placed in a finite-dimensional space with a fern plane and auxiliary planes.
At each base point, the placement rotates the fern plane and each auxiliary
plane about its origin. Each individual fiber is isometric to the original
one, and the projection is a topological fiber bundle with the displayed
trivialization. The metric on the total space is inherited from the ambient
product. Its Hausdorff dimension can exceed both the sum and the dimension of
the ordinary product. The Euclidean norm gives the same dimensions as the
finite product norm used here, since the two norms are bi-Lipschitz equivalent.
-/

namespace OMA.S_mo_254409

open Set MeasureTheory
open scoped ENNReal unitInterval

noncomputable section

/-- The unit complex number in the first quadrant with imaginary part `a`. -/
def phase (a : I) : ℂ :=
  ⟨Real.sqrt (1 - (a : ℝ) ^ 2), a⟩

/-- Rotate the fern plane and each of the auxiliary planes of the reference
configuration `(z, fun _ ↦ 1)`. -/
def rotateFiber {k : ℕ} [NeZero k] (u : Fin k → I) (z : ℂ) :
    ℂ × (Fin k → ℂ) :=
  (phase (u 0) * z, fun i => phase (u i))

/-- The point over `b` associated with the original fiber point `z`. -/
def placement {k : ℕ} [NeZero k] {B F : Set ℂ}
    (u : C(ℂ, Fin k → I)) (p : B × F) : ℂ × (ℂ × (Fin k → ℂ)) :=
  (p.1, rotateFiber (u p.1) p.2)

/-- A rigid-motion fibration, with projection to the first coordinate. -/
def total {k : ℕ} [NeZero k] (B F : Set ℂ) (u : C(ℂ, Fin k → I)) :
    Set (ℂ × (ℂ × (Fin k → ℂ))) :=
  range (placement (B := B) (F := F) u)

/-- Rigidly moved copies give a fiber bundle with arbitrarily large Hausdorff
dimension while preserving the individual fiber metric. -/
theorem main :
    ∀ B F : Set ℂ, IsCompact B → ¬B.Countable → IsCompact F → F.Nonempty → ∀ n : ℕ,
    ∃ u : C(ℂ, Fin (n + 5) → I),
      (∀ x, Isometry (rotateFiber (u x))) ∧
      (∃ e : (B × F) ≃ₜ total B F u, ∀ p, (e p).val = placement u p) ∧
      (n + 5 : ℝ≥0∞) ≤ dimH (total B F u) ∧
      dimH B + dimH F < dimH (total B F u) ∧
      dimH (B ×ˢ F) < dimH (total B F u) := by sorry

end
end OMA.S_mo_254409
