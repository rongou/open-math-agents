import Mathlib

namespace OMA.S_mo_314704

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicTopology

universe u

noncomputable section

/-- The usual half-space in positive dimension and the Euclidean point in dimension zero. -/
abbrev HalfSpaceModel (n : ℕ) : Type :=
  match n with
  | 0 => EuclideanSpace ℝ (Fin 0)
  | d + 1 => EuclideanHalfSpace (d + 1)

instance (n : ℕ) : TopologicalSpace (HalfSpaceModel n) :=
  match n with
  | 0 => inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 0)))
  | d + 1 => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace (d + 1)))

/-- The intrinsic boundary read from half-space charts. In dimension zero it is empty. -/
def manifoldBoundary (M : Type u) [TopologicalSpace M] (n : ℕ)
    [ChartedSpace (HalfSpaceModel n) M] : Set M := by
  cases n with
  | zero => exact ∅
  | succ d => exact (modelWithCornersEuclideanHalfSpace (d + 1)).boundary M

/-- Viewed contravariantly in the open set, its complement is a subspace of the ambient space. -/
def openComplement (X : TopCat.{u}) : (Opens X)ᵒᵖ ⥤ TopCat.{u} where
  obj U := TopCat.of (((unop U : Opens X) : Set X)ᶜ : Set X)
  map f := TopCat.ofHom ⟨Set.inclusion (Set.compl_subset_compl.mpr (leOfHom f.unop)),
    continuous_inclusion _⟩
  map_id _ := TopCat.ext fun _ => rfl
  map_comp _ _ := TopCat.ext fun _ => rfl

/-- The inclusion of each complement into the ambient space. -/
def complementInclusion (X : TopCat.{u}) :
    openComplement X ⟶ (Functor.const (Opens X)ᵒᵖ).obj X where
  app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  naturality _ _ _ := TopCat.ext fun _ => rfl

/-- Sheafify the presheaf of relative homology groups U ↦ H_d(X, X ∖ U; k). -/
def orientationSheaf (k : Type u) [Field k] (X : TopCat.{u}) (d : ℕ) :
    X.Sheaf (ModuleCat.{u} k) :=
  let chains := (singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)
  let relativeChains := cokernel (Functor.whiskerRight (complementInclusion X) chains)
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
    (relativeChains ⋙ HomologicalComplex.homologyFunctor _ _ d)

/-- Compute the derived pushforward on a degree-zero sheaf by an injective resolution,
then take the inverse image termwise and regard the complex in cohomological degrees ℤ. -/
def inverseImageDerivedDirectImage (k : Type u) [Field k] {U X B : TopCat.{u}}
    (i : U ⟶ X) (j : B ⟶ X) (F : U.Sheaf (ModuleCat.{u} k)) :
    CochainComplex (B.Sheaf (ModuleCat.{u} k)) ℤ := by
  let push := TopCat.Sheaf.pushforward (ModuleCat.{u} k) i
  let pull := TopCat.Sheaf.pullback (ModuleCat.{u} k) j
  letI : push.Additive := push.additive_of_preserves_binary_products
  letI : PreservesBinaryBiproducts pull :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts pull
  letI : pull.Additive := pull.additive_of_preservesBinaryBiproducts
  exact (((push ⋙ pull).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex).extend ComplexShape.embeddingUpNat

/-- Express the comparison in the full bounded derived category, including membership of
the complex on the left. The right-hand sheaf is placed in degree zero. -/
def isBoundedDerivedIsomorphic {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (K : CochainComplex C ℤ) (F : C) : Prop :=
  ∃ h : DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj K),
    Nonempty ((⟨DerivedCategory.Q.obj K, h⟩ : DerivedCategory.Bounded C) ≅
      ⟨(DerivedCategory.singleFunctor C 0).obj F, ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩)

/--
Rahmpilz, https://mathoverflow.net/questions/314704

The inverse image on the boundary of the derived direct image of the interior
orientation sheaf is isomorphic to the boundary orientation sheaf in the bounded
derived category of sheaves on the boundary.

The first sentence uses the Hausdorff, second-countable convention for a topological
manifold with boundary. In positive dimension the charts take values in the closed
Euclidean half-space and determine the intrinsic boundary. Dimension zero uses the
Euclidean point and has empty boundary. The sentence specifying the two inclusions
gives the subspace topologies on the boundary and its complement.

The sentence specifying orientation sheaves over a fixed field uses an arbitrary
field k throughout. For a d-manifold X, the orientation sheaf is the sheafification
of the presheaf of relative singular homology H_d(X, X ∖ V; k) on opens V of X.
The degrees are n for the interior and n - 1 for the boundary when n is positive.
At n = 0 the boundary is empty and the degree-zero construction there gives its
unique sheaf up to isomorphism. The field and the manifold live in a common
arbitrary universe.

The final sentence places the sheaves in degree zero. The left-hand complex is computed
by taking an injective resolution, applying the direct image and then the exact sheaf
inverse image. The comparison uses the full subcategory of cohomologically bounded
objects in the derived category of sheaves of k-vector spaces.

Numerical controls over F₂ and F₃ used simplicial boundary matrices for an interval
and a triangle with a marked interior vertex, and for their boundaries with a
marked boundary vertex. Relative to the subcomplex avoiding the marked vertex in
each case, the homology had rank one in degree n for the interior model and degree
n - 1 for the boundary model, with rank zero in other degrees. A simplex modeling
the contractible interior of a half-space neighborhood had constant-coefficient
cohomology of rank one in degree zero and rank zero in higher degrees, matching
the boundary stalk placed in degree zero.
-/
theorem main :
    ∀ (k : Type u) [Field k] (n : ℕ) (M : Type u) [TopologicalSpace M]
      [T2Space M] [SecondCountableTopology M] [ChartedSpace (HalfSpaceModel n) M],
    let B := manifoldBoundary M n
    let U := TopCat.of (Bᶜ : Set M)
    let D := TopCat.of B
    let X := TopCat.of M
    let i : U ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let j : D ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    letI := HasDerivedCategory.standard (D.Sheaf (ModuleCat.{u} k))
    isBoundedDerivedIsomorphic
      (inverseImageDerivedDirectImage k i j (orientationSheaf k U n))
      (orientationSheaf k D (n - 1)) := by
  sorry

end

end OMA.S_mo_314704
