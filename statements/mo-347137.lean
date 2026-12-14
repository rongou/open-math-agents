import Mathlib

/-!
# Pushforward of a maximal Cohen-Macaulay sheaf

Source: https://mathoverflow.net/questions/347137, asked by user45397.
Credit: @evnsnclr

If `X` is an affine Noetherian Cohen-Macaulay scheme of Krull dimension at least two
and `x` is a closed point, does the direct image along the inclusion of `X ∖ {x}` into `X`
send maximal Cohen-Macaulay sheaves to maximal Cohen-Macaulay sheaves?

The opening sentence supplies the affine setting and bounds the dimension of `X`.
The Cohen-Macaulay hypothesis on `X` is imposed on each local ring.
In the sentence introducing `F`, a maximal Cohen-Macaulay sheaf is understood
to be coherent, with every nonzero stalk of depth equal to the dimension of its
local ring. Zero stalks are allowed. On a locally Noetherian scheme coherence
is expressed by local finite presentation. On an affine open, the stalk of
such a sheaf at a prime is the localization of its module of sections at that
prime. For a nonzero finite module over a Noetherian local ring, the depth
condition is expressed by a regular sequence in the maximal ideal of length
equal to the Krull dimension of the local ring.

Not stated here: The optional nonsingularity hypothesis and the closing observation
about dimension two. The theorem states the main implication with the original
dimension bound.

Mohan's counterexample uses the first syzygy of the ideal of the removed
point. In the three-variable polynomial example the syzygy sheaf is locally
free of rank two off the origin. It is recovered by pushforward, since it is
the kernel of the coordinate row between free sheaves, and sections of those
free sheaves extend across the origin. At the origin its Koszul resolution has
projective dimension one, giving depth two in local dimension three.
https://mathoverflow.net/questions/347137#comment-869169

For a small computational check, row reduction over the field of two elements
gave syzygy dimensions 0, 1, 2 in coefficient degrees 0, 1, 2 for two variables,
and 0, 3, 8 for three variables. These match the homogeneous dimensions from
the Koszul presentations in the two cases.
-/

namespace OMA.S_mo_347137

open AlgebraicGeometry

universe u

def HasFullRegularSequence (R M : Type u) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ rs : List R, (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
    RingTheory.Sequence.IsRegular M rs ∧
    (rs.length : WithBot ℕ∞) = ringKrullDim R

def IsCohenMacaulayScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, HasFullRegularSequence (X.presheaf.stalk x) (X.presheaf.stalk x)

def IsMaximalCohenMacaulaySheaf {X : Scheme.{u}} (F : X.Modules) : Prop :=
  SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F ∧
    ∀ (V : X.Opens) (_ : IsAffineOpen V) (p : PrimeSpectrum Γ(X, V)),
      let M := LocalizedModule.AtPrime p.asIdeal Γ(F, V)
      Subsingleton M ∨ HasFullRegularSequence (Localization.AtPrime p.asIdeal) M

def puncturedOpen (X : Scheme.{u}) (x : X) (hx : IsClosed ({x} : Set X)) : X.Opens :=
  ⟨{x}ᶜ, hx.isOpen_compl⟩

theorem main :
    ∀ (X : Scheme.{u}) [IsAffine X] [IsNoetherian X],
      IsCohenMacaulayScheme X → 2 ≤ topologicalKrullDim X →
      ∀ (x : X) (hx : IsClosed ({x} : Set X))
        (F : (puncturedOpen X x hx).toScheme.Modules),
        IsMaximalCohenMacaulaySheaf F →
          IsMaximalCohenMacaulaySheaf
            ((Scheme.Modules.pushforward (puncturedOpen X x hx).ι).obj F) := by
  sorry

end OMA.S_mo_347137
