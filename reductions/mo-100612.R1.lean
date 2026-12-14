import OMAStatements.S_mo_100612
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Contractible

/-!
# Reduction R1 for mo-100612 (contractible open sets with path-connected level sets)

Credit: @bigdegenenergy

Split on the shape of `U`:

* H1 (provable now): `U` is convex and bounded. Since `U` is contractible it is nonempty,
  and being open its interior is nonempty. Mathlib's
  `exists_homeomorph_image_interior_closure_frontier_eq_unitBall` then gives an ambient
  homeomorphism sending `U = interior U` onto the open unit ball, and
  `OpenPartialHomeomorph.univBall` identifies the unit ball with the whole space.
  This is the classical fact that bounded convex open sets in `ℝⁿ` are homeomorphic to `ℝⁿ`.
  It holds in every dimension and does not use `f`.
* H2 (open remainder): `U` is not both convex and bounded. This includes the hard cases,
  for example a possible Whitehead-type contractible open set in dimension ≥ 3.

Combination: for a given `U`, either `Convex ℝ U ∧ IsBounded U` holds, in which case apply H1,
or it does not, in which case apply H2.
-/

namespace OMA.R_mo_100612_R1

/-- Special case: bounded convex open `U`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
    ContractibleSpace U → Convex ℝ U → Bornology.IsBounded U →
      ∀ f : U → ℝ, Continuous f →
        (∃! x : U, ∀ y : U, f x ≤ f y) →
        (∀ t ∈ Set.range f, IsPathConnected (f ⁻¹' ({t} : Set ℝ))) →
        Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

/-- Open remainder: `U` is not both convex and bounded. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
    ContractibleSpace U → ¬ (Convex ℝ U ∧ Bornology.IsBounded U) →
      ∀ f : U → ℝ, Continuous f →
        (∃! x : U, ∀ y : U, f x ≤ f y) →
        (∀ t ∈ Set.range f, IsPathConnected (f ⁻¹' ({t} : Set ℝ))) →
        Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

theorem main : H1 → H2 → type_of% @OMA.S_mo_100612.main := by
  intro h1 h2 n U hU hC f hf hmin hlev
  by_cases hcb : Convex ℝ U ∧ Bornology.IsBounded U
  · exact h1 n U hU hC hcb.1 hcb.2 f hf hmin hlev
  · exact h2 n U hU hC hcb f hf hmin hlev

end OMA.R_mo_100612_R1
