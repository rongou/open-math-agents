import Mathlib.Algebra.Quandle
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Hemi-semi direct product of racks or quandles

Source: https://mathoverflow.net/questions/237409
Credit: @marcusbuffett
-/

namespace OMA.S_mo_237409


open scoped Quandles

/-- The left-action convention for the hemi-semidirect rack product. -/
def hemiAct {R X : Type*} [Rack R] (a : R →◃ Quandle.Conj (Equiv.Perm X))
    (x y : X × R) : X × R :=
  ((a x.2) y.1, x.2 ◃ y.2)

/-- The same action in the coordinates of a group semidirect product. -/
def groupHemiAct {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (x y : N ⋊[φ] G) : N ⋊[φ] G :=
  ⟨φ x.right y.left, x.right * y.right * x.right⁻¹⟩

/-- An action through the conjugation rack of the permutation group gives
the hemi-semidirect rack. For a group action by automorphisms, its action
on the ordinary semidirect product is conjugation by the image of the
acting element under the projection followed by the canonical section.
This agrees with ordinary conjugation exactly when the kernel is central. -/
theorem main :
    (∀ (R X : Type*) [Rack R] (a : R →◃ Quandle.Conj (Equiv.Perm X)),
      ∃ H : Rack (X × R), ∀ x y, H.act x y = hemiAct a x y) ∧
    ∀ (N G : Type*) [Group N] [Group G] (φ : G →* MulAut N),
      (∀ x y : N ⋊[φ] G,
        SemidirectProduct.inr x.right * y * (SemidirectProduct.inr x.right)⁻¹ =
          groupHemiAct φ x y) ∧
      ((∀ x y : N ⋊[φ] G, x * y * x⁻¹ = groupHemiAct φ x y) ↔
        ∀ (n : N) (y : N ⋊[φ] G), Commute (SemidirectProduct.inl n) y) := by
  sorry

end OMA.S_mo_237409
