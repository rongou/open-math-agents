import Mathlib

/-!
# The topological version of Bogomolov's question

Source: https://mathoverflow.net/questions/8724/topological-version-of-bogomolov-s-question
The statement is the domination question quoted from Gromov,
"Singularities, Expanders and Topology of Maps", p. 753.

Use the connected convention for the degree of a map of closed manifolds.
An orientation is encoded by the choice of generator of top integral
homology. A surjective smooth submersion from a compact manifold is
proper and hence gives a smooth fibre bundle by Ehresmann's theorem.
The dimension of the base is n − 2, so its fibres are surfaces.
-/

open CategoryTheory
open scoped Manifold ContDiff

namespace OMA.S_mo_8724

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure ManifoldData (n : ℕ) where
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [hausdorff : T2Space Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [charts : ChartedSpace (Model n) Carrier]

instance {n : ℕ} (X : ManifoldData n) : TopologicalSpace X.Carrier := X.topology

instance {n : ℕ} (X : ManifoldData n) : ChartedSpace (Model n) X.Carrier := X.charts

noncomputable def integerHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

structure ClosedOrientedManifold (n : ℕ) extends ManifoldData n where
  compact : CompactSpace Carrier
  connected : ConnectedSpace Carrier
  orientation : (integerHomology n).obj (TopCat.of Carrier) ≃ₗ[ℤ] ℤ

noncomputable def degree {n : ℕ} (X X₀ : ClosedOrientedManifold n)
    (f : C(X.Carrier, X₀.Carrier)) : ℤ :=
  X₀.orientation (((integerHomology n).map (TopCat.ofHom f)) (X.orientation.symm 1))

def IsSmooth {n : ℕ} (X : ManifoldData n) : Prop :=
  IsManifold 𝓘(ℝ, Model n) ∞ X.Carrier

def HasSurfaceFibration {n : ℕ}
    (X : ManifoldData n) (Y : ManifoldData (n - 2)) : Prop :=
  ∃ π : X.Carrier → Y.Carrier,
    Function.Surjective π ∧
      ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model (n - 2)) ∞ π ∧
      ∀ x, Function.Surjective (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model (n - 2)) π x)

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ X₀ : ClosedOrientedManifold n,
      ∃ (X : ClosedOrientedManifold n) (Y : ManifoldData (n - 2)),
        IsSmooth X.toManifoldData ∧ IsSmooth Y ∧
          HasSurfaceFibration X.toManifoldData Y ∧
          ∃ f : C(X.Carrier, X₀.Carrier), 0 < degree X X₀ f := by
  sorry

end OMA.S_mo_8724
