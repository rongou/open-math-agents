import Mathlib

/-!
# Lefschetz Fixpoint theorem for non-orientable manifolds

https://mathoverflow.net/questions/119510
Asked by Raphael Reinauer.
Credit: @evnsnclr

This states the local assertion in the second paragraph of the question. The
intersection number of the diagonal and the graph at an isolated fixed point
is independent of the choice of orientation of its neighborhood.

The neighborhood in that paragraph is expressed in a smooth chart centered at
the fixed point. Its coordinate image is an open neighborhood of zero in real
`n`-space, and the coordinate representative of the map is smooth there, as in
the first paragraph. The representative can take arbitrary values outside
that open set. Isolation is the convention for assigning an individual
intersection number to a point. Degenerate isolated fixed points are included.

The local intersection number uses the degree of the displacement
`x ↦ x - f(x)`, with the sign convention of the Lefschetz equality in
the first paragraph. The degree is computed on integral relative singular
homology, using the pair consisting of the neighborhood and its punctured
neighborhood, and the corresponding pair for the coordinate space. The
orientation of the neighborhood induces the orientation of the coordinate
space at zero via the excision isomorphism induced by inclusion. Thus the two
homology generators represent the same choice of local orientation in the
second paragraph. The Euclidean index convention also appears as equation
(2.2) in Furi, Pera, and Spadini.
https://www.dma.unifi.it/~furi/lavori/pdf/FuPeSp-t1.pdf#page=9

The numerical checks compared both orientations for `f(x) = 2x` and
`f(x) = x - x³` at zero using the signed boundary values at `-1` and `1`.
The indices in the two examples were respectively `-1` and `1` for both
orientations. For `f(x,y) = (2x + y, 0)`, the displacement determinant was
`-1` in the standard basis and in its reflection in the first coordinate.

Not stated here: the global equality with the Lefschetz number asked in
the final paragraph. This file addresses the local orientation claim, which
does not require the global intersection theorem used in the disk-bundle
reduction.
-/

namespace OMA.S_mo_119510

open AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped ContDiff

noncomputable abbrev singularChains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

def punctureInclusion (X : Type) [TopologicalSpace X] (x : X) :
    TopCat.of {z : X // z ≠ x} ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The relative singular chains of the pair consisting of the space and its puncture. -/
noncomputable def localChains (X : Type) [TopologicalSpace X] (x : X) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cokernel (singularChains.map (punctureInclusion X x))

noncomputable def localHomology (n : ℕ) (X : Type) [TopologicalSpace X] (x : X) :
    ModuleCat.{0} ℤ :=
  (HomologicalComplex.homologyFunctor _ _ n).obj (localChains X x)

noncomputable def localHomologyMap (n : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : C(X, Y)) (hf : ∀ z, f z = y ↔ z = x) :
    localHomology n X x ⟶ localHomology n Y y := by
  let restricted : C({z : X // z ≠ x}, {w : Y // w ≠ y}) :=
    ⟨fun z => ⟨f z, fun h => z.property ((hf z).mp h)⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have square : punctureInclusion X x ≫ TopCat.ofHom f =
      TopCat.ofHom restricted ≫ punctureInclusion Y y := by
    apply TopCat.ext
    intro z
    rfl
  apply (HomologicalComplex.homologyFunctor _ _ n).map
  refine cokernel.map (singularChains.map (punctureInclusion X x))
    (singularChains.map (punctureInclusion Y y))
    (singularChains.map (TopCat.ofHom restricted)) (singularChains.map (TopCat.ofHom f)) ?_
  simpa only [Functor.map_comp] using congrArg (fun g => singularChains.map g) square

abbrev Coordinates (n : ℕ) := Fin n → ℝ

noncomputable def inclusionOnLocalHomology {n : ℕ} (U : TopologicalSpace.Opens (Coordinates n))
    (origin_mem : 0 ∈ U) : localHomology n U ⟨0, origin_mem⟩ ⟶
      localHomology n (Coordinates n) 0 :=
  localHomologyMap n ⟨Subtype.val, continuous_subtype_val⟩
    (by
      intro z
      change (z : Coordinates n) = 0 ↔ z = (⟨0, origin_mem⟩ : U)
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)

structure NeighborhoodOrientation {n : ℕ} (U : TopologicalSpace.Opens (Coordinates n))
    (origin_mem : 0 ∈ U) where
  neighborhood : (localHomology n U ⟨0, origin_mem⟩) ≃ₗ[ℤ] ℤ
  coordinates : (localHomology n (Coordinates n) 0) ≃ₗ[ℤ] ℤ
  compatible : ∀ c, coordinates ((inclusionOnLocalHomology U origin_mem).hom c) = neighborhood c

noncomputable def localIntersectionNumber {n : ℕ}
    {U : TopologicalSpace.Opens (Coordinates n)} {origin_mem : 0 ∈ U}
    {f : Coordinates n → Coordinates n} (smooth : ContDiffOn ℝ ∞ f U)
    (fixedPoints : ∀ z ∈ U, f z = z ↔ z = 0)
    (orientation : NeighborhoodOrientation U origin_mem) : ℤ := by
  let displacement : C(U, Coordinates n) :=
    ⟨fun z => (z : Coordinates n) - f z,
      continuous_subtype_val.sub smooth.continuousOn.domRestrict⟩
  have vanishesAtOrigin (z : U) : displacement z = 0 ↔ z = ⟨0, origin_mem⟩ := by
    change (z : Coordinates n) - f z = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro h
      exact Subtype.ext ((fixedPoints z z.property).mp h.symm)
    · intro h
      exact ((fixedPoints z z.property).mpr (congrArg Subtype.val h)).symm
  exact orientation.coordinates
    ((localHomologyMap n displacement vanishesAtOrigin).hom (orientation.neighborhood.symm 1))

theorem main :
    ∀ (n : ℕ) (U : TopologicalSpace.Opens (Coordinates n)) (origin_mem : 0 ∈ U)
      (f : Coordinates n → Coordinates n) (smooth : ContDiffOn ℝ ∞ f U)
      (fixedPoints : ∀ z ∈ U, f z = z ↔ z = 0)
      (first second : NeighborhoodOrientation U origin_mem),
      localIntersectionNumber smooth fixedPoints first =
        localIntersectionNumber smooth fixedPoints second := by
  sorry

end OMA.S_mo_119510
