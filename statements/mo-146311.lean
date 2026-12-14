import Mathlib

namespace OMA.S_mo_146311

/-- Standard symplectic intersection form on H₁(Σ_g; ℤ) ≅ ℤ^(2g). -/
def sympForm (g : ℕ) (x y : Fin (2 * g) → ℤ) : ℤ :=
  ∑ i : Fin g, (x ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ -
                x ⟨2 * i.val + 1, by omega⟩ * y ⟨2 * i.val, by omega⟩)

/-- Action of a Dehn twist (or its inverse, with sign s) about a curve
    with homology class c ∈ H₁(Σ_g; ℤ) on H₁(Σ_g; ℤ). -/
def dehnTwistAction (g : ℕ) (s : ℤ) (c x : Fin (2 * g) → ℤ) : Fin (2 * g) → ℤ :=
  fun k => x k + s * sympForm g x c * c k

/-- Composition of a finite sequence of Dehn twist actions. -/
def applyTwists (g : ℕ) : List (ℤ × (Fin (2 * g) → ℤ)) → (Fin (2 * g) → ℤ) → (Fin (2 * g) → ℤ)
  | [], x => x
  | (s, c) :: rest, x => applyTwists g rest (dehnTwistAction g s c x)

/-- For any orientable surface of genus g > 1, Dehn twists preserve the symplectic intersection
    form on H₁(Σ_g; ℤ) and fix the zero homology class (separating curves). Consequently,
    no finite sequence of Dehn twists can map an arbitrary essential curve class to another
    (in particular, a separating curve cannot be mapped to a non-separating curve). -/
theorem main :
    ∀ (g : ℕ), 1 < g →
      (∀ (s : ℤ) (c x y : Fin (2 * g) → ℤ),
        sympForm g (dehnTwistAction g s c x) (dehnTwistAction g s c y) = sympForm g x y) ∧
      (∃ (α β : Fin (2 * g) → ℤ), α ≠ β ∧
        ∀ (twists : List (ℤ × (Fin (2 * g) → ℤ))), applyTwists g twists α ≠ β) := by
  sorry

end OMA.S_mo_146311
