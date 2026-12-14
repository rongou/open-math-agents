import Mathlib

namespace OMA.S_mo_279597

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

abbrev EtaleSheaves (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}

noncomputable abbrev etaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.Etale ⥤ X.Etale := by
  letI : MorphismProperty.HasPullbacksAlong @Etale f :=
    ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong @Etale f :=
    ⟨fun pb hf =>
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) pb hf⟩
  exact MorphismProperty.Over.pullback @Etale ⊤ f

noncomputable abbrev etaleDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y) :
    EtaleSheaves X ⥤ EtaleSheaves Y :=
  sheafToPresheaf _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (etaleBaseChange f).op ⋙
    presheafToSheaf _ _

noncomputable abbrev etaleInverseImage {X Y : Scheme.{u}} (f : X ⟶ Y) :
    EtaleSheaves Y ⥤ EtaleSheaves X :=
  sheafToPresheaf _ _ ⋙ (etaleBaseChange f).op.lan ⋙ presheafToSheaf _ _

instance etaleSheafInclusionAdditive (X : Scheme.{u}) :
    (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

instance etaleBaseChangeLanAdditive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.lan (H := AddCommGrpCat.{u + 1}) (etaleBaseChange f).op).Additive := by
  let L := Functor.lan (H := AddCommGrpCat.{u + 1}) (etaleBaseChange f).op
  let : L.IsLeftAdjoint :=
    (Functor.lanAdjunction (etaleBaseChange f).op AddCommGrpCat.{u + 1}).isLeftAdjoint
  exact rightExactFunctor_le_additiveFunctor _ _ L
    ((rightExactFunctor_iff L).mpr inferInstance)

noncomputable abbrev constantEtaleSheaf (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1}) :
    EtaleSheaves X :=
  (constantSheaf X.smallEtaleTopology _).obj A

/-- The restriction map on derived global sections, in degree i, for the
algebraic nearby cycle complex. An injective resolution on the generic fiber
represents the derived direct image. -/
noncomputable def nearbyCycleRestrictionBijective {X U Z : Scheme.{u}}
    (j : U ⟶ X) (s : Z ⟶ X) (i n : ℕ) : Prop :=
  let F := constantEtaleSheaf U (AddCommGrpCat.of (ULift.{u + 1} (ZMod n)))
  let integral := constantEtaleSheaf X (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  letI := HasDerivedCategory.standard (EtaleSheaves Z)
  ∃ I : InjectiveResolution F,
    let Q := HomotopyCategory.quotient (EtaleSheaves U) (ComplexShape.up ℤ)
    let C := ((etaleDirectImage j).mapHomotopyCategory (ComplexShape.up ℤ)).obj
      (Q.obj (I.cocomplex.extend ComplexShape.embeddingUpNat))
    let A := (HomotopyCategory.singleFunctor (EtaleSheaves X) 0).obj integral
    let B := (shiftFunctor _ (i : ℤ)).obj C
    let R := (etaleInverseImage s).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh
    Function.Bijective (fun g : A ⟶ B => R.map g)

/--
Etale cohomology of rigidification, asked by user42024.
https://mathoverflow.net/questions/279597

For every smooth scheme over the valuation ring of a discretely valued
extension of the p-adic field, does restriction to the rigid generic fiber of
its formal completion induce an isomorphism on etale cohomology with constant
cyclic torsion coefficients in every degree?

The opening sentence specifies the discretely valued nonarchimedean extension
of the p-adic field and the smooth scheme over its valuation ring. The
valuation ring consists of elements of norm at most one, and the isometric
embedding specifies the extension of the p-adic absolute value. The base
field is complete, as usual in the question's phrase `rigid-analytic spaces over K`.
The displayed comparison uses the generic fiber over K. The phrase torsion
coefficients means n is positive, and cohomological degrees are nonnegative.

For the generic and special fiber immersions j and s, respectively, the right
side is represented by hypercohomology of s inverse image of Rj pushforward.
This computes the cohomology of the rigid generic fiber by Huber comparison
with nearby cycles, including p-torsion. See Example 3.2 and Eq. (4.1) of
https://link.springer.com/article/10.1007/s00229-024-01564-0.
In the homotopy category the shifted pushforward of the injective resolution
computes the generic-fiber cohomology by adjunction. Applying inverse image
and passing to the derived category induces the specified restriction map.
The coefficient cohomology can be computed in abelian sheaves, as in
https://stacks.math.columbia.edu/tag/03FA. An injective resolution exists in
that category, and the map is independent of the choice.

As a check in degree zero at n = 2, a connected generic fiber and an empty
special fiber give groups of orders 2 and 1, respectively. For the affine-line
example with p = 2 from the comments, exhaustive enumeration of the 64
polynomials of degree at most five over the residue field verified that
h squared plus h never equals the coordinate.

Not stated here: the separate request to provide a counterexample, since the
statement is the universal comparison being asked about.
-/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    (e : ℚ_[p] →+* K) (he : Isometry e)
    (A : ValuationSubring K) [IsDiscreteValuationRing A]
    (hA : ∀ x : K, x ∈ A ↔ ‖x‖ ≤ 1)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)) [Smooth f]
    (i n : ℕ) (hn : 0 < n),
    nearbyCycleRestrictionBijective
      (pullback.fst f (Spec.map (CommRingCat.ofHom A.subtype)))
      (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))
      i n := by
  sorry

end OMA.S_mo_279597
