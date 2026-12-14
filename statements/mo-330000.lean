import Mathlib

namespace OMA.S_mo_330000

open AlgebraicGeometry CategoryTheory

/-- An algebraic line bundle is an O_X-module locally isomorphic to O_X. -/
abbrev LineBundle (X : Scheme) :=
  {L : X.Modules // ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)}

/-- Isomorphism of the underlying O_X-modules. -/
def lineBundleIso (X : Scheme) : Setoid (LineBundle X) where
  r L M := Nonempty (L.val ≅ M.val)
  iseqv :=
    ⟨fun L => ⟨Iso.refl L.val⟩,
      fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The underlying type of the Picard group, sufficient for cardinality conditions. -/
abbrev Picard (X : Scheme) := Quotient (lineBundleIso X)

/--
MathOverflow question by user139860.
https://mathoverflow.net/questions/330000

Is there a connected, smooth, proper scheme of positive dimension over the
complex numbers with finite Picard group? The existence question is the proposition
below. A scheme over the complex numbers is given by its structure morphism to
Spec ℂ. Connectedness refers to the underlying Zariski space, smoothness and
properness to the structure morphism, and positive dimension to the Krull
dimension of the underlying space being strictly greater than zero.

Finite Picard group refers to the finite set of isomorphism classes of
algebraic line bundles. The sentence that the Picard group has cardinality
greater than one is reflected by Nontrivial.

The projective case is background in the question. The quantifier ranges over
all schemes satisfying the stated conditions.

Controls checked the point Spec ℂ, which has Krull dimension zero and one
line bundle class. For the five twists of the projective line with exponents 0
through 4, all ten pairwise differences of transition exponents were nonzero.
Units on either standard affine chart change the exponent by zero.

An affine open in a positive-dimensional smooth proper connected complex scheme
has a codimension-one point. Its closure defines an effective Cartier divisor
by regularity and local factoriality. Its associated line bundle has
infinite order because a positive multiple has a nonzero canonical section
vanishing along the divisor, while every nonzero global section of a trivial
line bundle is a nonzero constant.
https://stacks.math.columbia.edu/tag/02SE
https://stacks.math.columbia.edu/tag/0C4S
https://stacks.math.columbia.edu/tag/04L0

SashaP gives a negative answer using intersection with a curve.
https://mathoverflow.net/questions/330000/finite-picard-group#comment822593_330000
-/
theorem main :
    ∃ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℂ)),
      ConnectedSpace X ∧ Smooth f ∧ IsProper f ∧ 0 < topologicalKrullDim X ∧
        Finite (Picard X) ∧ Nontrivial (Picard X) := by
  sorry

end OMA.S_mo_330000
