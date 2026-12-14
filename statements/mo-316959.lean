import Mathlib

/-!
# Topology of connected subsets of the 3-torus

Credit: @evnsnclr
-/

namespace OMA.S_mo_316959

open Set
open scoped ContDiff

abbrev R3 := Fin 3 → ℝ

abbrev Torus := UnitAddTorus (Fin 3)

/-- The coordinatewise projection modulo the integer lattice. -/
def torusCover (x : R3) : Torus :=
  fun i => (x i : UnitAddCircle)

/-- Near each lifted boundary point the domain is the negative side of a
smooth local defining function with nonzero derivative at the point. -/
def SmoothlyBounded (U : Set Torus) : Prop :=
  ∀ x ∈ frontier (torusCover ⁻¹' U),
    ∃ (V : Set R3) (ρ : R3 → ℝ),
      IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ ρ V ∧
      ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      (∀ y ∈ V, torusCover y ∈ U ↔ ρ y < 0)

/-- A covector belongs to the restriction kernel if its constant one-form
has a single-valued primitive on the open set. The function on the torus
may have arbitrary values outside that set. -/
def restrictionKernel (U : Set Torus) : Submodule ℝ (R3 →L[ℝ] ℝ) where
  carrier := {a | ∃ f : Torus → ℝ,
    ∀ x : R3, torusCover x ∈ U → HasFDerivAt (f ∘ torusCover) a x}
  zero_mem' := ⟨fun _ => 0, fun x _ => hasFDerivAt_const 0 x⟩
  add_mem' := by
    rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨fun y => f y + g y, fun x hx => (hf x hx).add (hg x hx)⟩
  smul_mem' := by
    rintro c a ⟨f, hf⟩
    exact ⟨fun y => c • f y, fun x hx => (hf x hx).const_smul c⟩

/--
Klaas, https://mathoverflow.net/questions/316959.

For an open, connected, smoothly bounded subset of the 3-torus whose exterior
has the same properties, at least one of the two first real de Rham restriction
kernels vanishes, or they coincide and have real dimension one.

The opening sentence gives the torus and defines the exterior as the complement
of the closure. We use the standard unit-period model `ℝ³/ℤ³`. In the next
sentence, connected means nonempty and preconnected, and smoothly bounded means
that the domain lies locally on one side of a smooth boundary. The local
defining functions express that condition in the Euclidean covering charts.

The question explicitly uses first de Rham cohomology, and its gradient
discussion identifies ambient classes with vectors in `ℝ³`. We use the
equivalent covector description via constant one-forms. On an open set a
representative is exact precisely when it has a primitive there. The lifted
primitive has the given constant derivative, so locally it is affine and
hence smooth. This realizes each restriction kernel as a real subspace.

Controls used exact rational row reduction of winding generators. For a small
embedded ball and its exterior in either order, the zero winding space and
the full coordinate winding space gave kernel dimensions `(3,0)` and
`(0,3)`. For slabs cut out by an open arc in the first coordinate or in
the sum of the first two coordinates, both sides gave the same kernel, with
basis `(1,0,0)` or `(1,1,0)`, respectively. These matches exercise all three
alternatives.

Not stated here: the follow-up question on the number of boundary components,
which is separate from the three alternatives for the restriction kernels.
-/
theorem main :
    ∀ U : Set Torus,
      let Uext := (closure U)ᶜ
      IsOpen U → IsConnected U → SmoothlyBounded U →
      IsOpen Uext → IsConnected Uext → SmoothlyBounded Uext →
      let A := restrictionKernel U
      let B := restrictionKernel Uext
      A = ⊥ ∨ B = ⊥ ∨ (A = B ∧ Module.finrank ℝ A = 1) := by
  sorry

end OMA.S_mo_316959
