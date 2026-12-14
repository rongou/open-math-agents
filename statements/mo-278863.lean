import Mathlib

/-!
# Picard group of non reduced scheme

Source: https://mathoverflow.net/questions/278863
Asker: user111251
Credit: @evnsnclr

For every nonreduced scheme, does restriction to its reduction induce an
isomorphism of Picard groups?

The opening sentence ranges over all nonreduced schemes. The next sentence
specifies the reduced scheme, defined here by the nilradical ideal sheaf.
The first Picard-group question is read as asking about the canonical
isomorphism, since the following paragraph names the map from Pic(X) to
Pic(X_red). Its action is pullback along the closed immersion of the reduction.
Picard classes are isomorphism classes of sheaves of modules locally
isomorphic to the structure sheaf in the Zariski topology. Pullback is a
group homomorphism for tensor product, so its being an isomorphism is
expressed by bijectivity on these classes.

Not stated here: the separate surjectivity question and the request for
a counterexample. The statement records the first Picard-group question.

Control: on the split square-zero thickening of the projective line over F₂
by 𝒪(-2), use local generators e₀ and e∞ with e∞ = t⁻² e₀ on the
overlap. In a finite check with chart polynomials of degree at most four,
all 1024 products of chart units had zero coefficient of e₀ t⁻¹.
The transition unit 1 + e₀ t⁻¹ has coefficient one and reduces to 1.
The exponent ranges on the two charts are respectively at least zero and
at most minus two, so the same coefficient is absent at every degree.
This is the square-zero noninjectivity mechanism in the comment
https://mathoverflow.net/questions/278863#comment687169_278863.
-/

namespace OMA.S_mo_278863

open AlgebraicGeometry CategoryTheory

universe u

/-- The reduction of a scheme. -/
noncomputable def reduction (X : Scheme.{u}) : Scheme.{u} :=
  X.nilradical.subscheme

/-- The canonical closed immersion of the reduction. -/
noncomputable def reductionInclusion (X : Scheme.{u}) : reduction X ⟶ X :=
  X.nilradical.subschemeι

/-- An invertible sheaf is a sheaf of modules locally free of rank one. -/
def IsLineBundle {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- Isomorphism of sheaves of modules. -/
def moduleIsoSetoid (X : Scheme.{u}) : Setoid X.Modules where
  r M N := Nonempty (M ≅ N)
  iseqv :=
    ⟨fun M => ⟨Iso.refl M⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The classes represented by line bundles. -/
def picardClasses (X : Scheme.{u}) : Set (Quotient (moduleIsoSetoid X)) :=
  {c | ∃ M : X.Modules, IsLineBundle M ∧ Quotient.mk (moduleIsoSetoid X) M = c}

/-- Pullback on isomorphism classes of sheaves of modules. -/
noncomputable def pullbackClass {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Quotient (moduleIsoSetoid Y) → Quotient (moduleIsoSetoid X) :=
  Quotient.map (Scheme.Modules.pullback f).obj
    (fun {_ _} h => Nonempty.map (Scheme.Modules.pullback f).mapIso h)

theorem main : ∀ X : Scheme.{u}, ¬ AlgebraicGeometry.IsReduced X →
    Set.BijOn (pullbackClass (reductionInclusion X))
      (picardClasses X) (picardClasses (reduction X)) := by
  sorry

end OMA.S_mo_278863
