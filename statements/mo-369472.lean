import Mathlib

/-!
# Line bundle on product scheme

Source: https://mathoverflow.net/questions/369472
Asked by Parkey.

This is the first question, incorporating the edit that X is smooth. Let k be
a field, X a smooth complete variety over k, V an open subvariety, and Y any
k-scheme. If a line bundle on V ×ₖ Y extends to X ×ₖ Spec κ(y) after restriction
to V ×ₖ Spec κ(y) for each closed point y of Y, must it extend to X ×ₖ Y?

In the setup with a complete variety over k, variety means an integral separated
scheme of finite type over k, and complete means proper over k. Properness
already entails separatedness and finite type. An open subvariety is the
restriction of X to a nonempty open subset. In the first question, the products
are over k and the slice at a closed point y uses the canonical residue-field
scheme of y. A line bundle means a Zariski locally free sheaf of modules of
rank one. Extension identifies the pullback with the given bundle by an
isomorphism of modules.

Not stated here: The hypothesis involving maps of Picard functors and the
question in the comments about extending locally on Y are separate questions.

Jason Starr gives a counterexample using the normalization of a split nodal
curve. See https://mathoverflow.net/a/369539.

Numerical control. On the elliptic curve y² = x³ + x over 𝔽₅, enumerated all
four rational points and added each as a common offset to (0, 0) and (2, 0).
The two sums differed in every case, checking the common-translation step
of the counterexample in genus one.
-/

namespace OMA.S_mo_369472

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A sheaf of modules is a line bundle if locally it is the structure sheaf. -/
def IsLineBundle {S : Scheme.{u}} (M : S.Modules) : Prop :=
  ∀ s : S, ∃ U : S.Opens, s ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅
      (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))

/-- A line-bundle extension along a morphism, up to isomorphism on the source. -/
def ExtendsAlong {S T : Scheme.{u}} (i : S ⟶ T) (M : S.Modules) : Prop :=
  ∃ N : T.Modules, IsLineBundle N ∧
    Nonempty ((Scheme.Modules.pullback i).obj N ≅ M)

/-- The open inclusion after taking the product with Y over the base. -/
noncomputable def productInclusion {B X Y : Scheme.{u}}
    (x : X ⟶ B) (q : Y ⟶ B) (V : X.Opens) :
    pullback (V.ι ≫ x) q ⟶ pullback x q :=
  pullback.map (V.ι ≫ x) q x q V.ι (𝟙 Y) (𝟙 B) (by simp) (by simp)

/-- The induced map on fibers of two schemes over Y. -/
noncomputable def fiberMap {S T Y : Scheme.{u}} {f : S ⟶ Y} {g : T ⟶ Y}
    (i : S ⟶ T) (h : i ≫ g = f) (y : Y) : f.fiber y ⟶ g.fiber y :=
  pullback.map f (Y.fromSpecResidueField y) g (Y.fromSpecResidueField y)
    i (𝟙 _) (𝟙 Y) (by simpa using h.symm) (by simp)

theorem main :
    ∀ (k : Type u) [Field k] (X Y : Scheme.{u})
      (x : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
      [IsIntegral X] [IsProper x] [Smooth x] (V : X.Opens) [Nonempty V],
    let f : pullback (V.ι ≫ x) q ⟶ Y := pullback.snd _ _
    let g : pullback x q ⟶ Y := pullback.snd _ _
    let i := productInclusion x q V
    let h : i ≫ g = f := by simp [i, f, g, productInclusion, pullback.map, pullback.lift_snd]
    ∀ L : (pullback (V.ι ≫ x) q).Modules, IsLineBundle L →
      (∀ y : Y, IsClosed ({y} : Set Y) →
        ExtendsAlong (fiberMap i h y) ((Scheme.Modules.pullback (f.fiberι y)).obj L)) →
      ExtendsAlong i L := by
  sorry

end OMA.S_mo_369472
