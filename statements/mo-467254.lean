import Mathlib

/-!
# About pushforward of a sheaf of divisor

Source: https://mathoverflow.net/questions/467254, asked by nariri.
Credit: @evnsnclr
-/

namespace OMA.S_mo_467254

open AlgebraicGeometry CategoryTheory IsLocalRing Order TopologicalSpace

universe u

/-- A prime divisor is represented by its codimension-one generic point. -/
abbrev PrimeDivisor (X : Scheme.{u}) := {p : X // coheight p = 1}

abbrev WeilDivisor (X : Scheme.{u}) (R : Type) [Zero R] := PrimeDivisor X →₀ R

/-- A prime divisor is exceptional when its image has codimension at least two. -/
def Exceptional {X Y : Scheme.{u}} (f : Y ⟶ X) (p : PrimeDivisor Y) : Prop :=
  1 < coheight (f p.1)

abbrev ExceptionalComponentsAt {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) :=
  {p : PrimeDivisor Y // Exceptional f p ∧ p.1 ⤳ y}

/-- The local equations of the exceptional components are part of a regular system
of parameters, as witnessed by independence of their classes in the cotangent space. -/
def ExceptionalComponentsCrossNormally {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∀ y : Y,
    ∃ t : ExceptionalComponentsAt f y → maximalIdeal (Y.presheaf.stalk y),
      (∀ p, Ideal.span ({(t p).val} : Set (Y.presheaf.stalk y)) =
        RingHom.ker (Y.presheaf.stalkSpecializes p.2.2 ≫ Y.residue p.1.1).hom) ∧
      LinearIndependent (ResidueField (Y.presheaf.stalk y))
        (fun p ↦ (maximalIdeal (Y.presheaf.stalk y)).toCotangent (t p))

/-- A proper birational morphism from a smooth variety whose reduced exceptional
locus is a simple normal crossings divisor. -/
structure IsLogResolution {S X Y : Scheme.{u}} (sX : X ⟶ S) (f : Y ⟶ X) : Prop where
  proper : IsProper f
  smooth : Smooth (f ≫ sX)
  birational : ∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (f ∣_ U)
  exceptionalLocus :
    ∀ y : Y, (¬ ∃ U : X.Opens, f y ∈ U ∧ IsIso (f ∣_ U)) ↔
      Nonempty (ExceptionalComponentsAt f y)
  crossings : ExceptionalComponentsCrossNormally f

abbrev IsLogResolution.genericPointEq {S X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {sX : X ⟶ S} {f : Y ⟶ X} (hf : IsLogResolution sX f) :
    f (genericPoint Y) = genericPoint X := by
  obtain ⟨U, hU, hIso⟩ := hf.birational
  let : IsIso (f ∣_ U) := hIso
  have hRange : (U : Set X) ⊆ Set.range f := by
    intro x hx
    obtain ⟨y, hy⟩ := (f ∣_ U).surjective ⟨x, hx⟩
    exact ⟨y.1, (morphismRestrict_base_coe f U y).symm.trans
      (congrArg Subtype.val hy)⟩
  have hDense : Dense (Set.range f) := hU.mono hRange
  have hImage := (genericPoint_spec Y).image f.continuous
  rw [Set.image_univ, hDense.closure_eq] at hImage
  exact hImage.eq (genericPoint_spec X)

section Divisors

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- The Weil divisor of a Cartier divisor has local principal equations. -/
def IsCartier (L : WeilDivisor Y ℤ) : Prop :=
  ∀ y : Y, ∃ (V : Y.Opens) (_ : y ∈ V) (a : Y.functionField), a ≠ 0 ∧
    ∀ p : PrimeDivisor Y, p.1 ∈ V → L p = Scheme.ord a p.1

/-- The pullback of rational functions along a morphism sending generic point to generic point. -/
noncomputable def pullRational (f : Y ⟶ X) (hη : f (genericPoint Y) = genericPoint X) :
    X.functionField →+* Y.functionField :=
  ((X.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom ≫
    f.stalkMap (genericPoint Y)).hom

/-- After clearing denominators, the difference is the pullback of a Cartier divisor
on the base, using its local equations on the base and their pullbacks on the source.
A principal divisor on the source can be absorbed into the base Cartier divisor
via the birational identification of rational functions. -/
def RelativelyQLinearlyEquivalent (f : Y ⟶ X)
    (hη : f (genericPoint Y) = genericPoint X)
    (L : WeilDivisor Y ℤ) (E : WeilDivisor Y ℚ) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (D : WeilDivisor X ℤ),
    ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (a : X.functionField), a ≠ 0 ∧
      (∀ q : PrimeDivisor X, q.1 ∈ U → D q = Scheme.ord a q.1) ∧
      (∀ p : PrimeDivisor Y, f p.1 ∈ U →
        (n : ℚ) * ((L p : ℚ) - E p) =
          (Scheme.ord (pullRational f hη a) p.1 : ℚ))

/-- The coefficient of the pushforward at a prime divisor of the target. -/
noncomputable def pushCoefficient (f : Y ⟶ X) (L : WeilDivisor Y ℤ)
    (q : PrimeDivisor X) : ℤ := by
  classical
  exact L.sum (fun p m ↦ if f p.1 = q.1 then (f.residueDegree p.1 : ℤ) * m else 0)

/-- Equality of the two subsheaves of rational functions, on every open set.
The conditions on orders test precisely the nonzero sections of the negative divisors. -/
def PushforwardMatches (f : Y ⟶ X) (hη : f (genericPoint Y) = genericPoint X)
    (L : WeilDivisor Y ℤ) : Prop :=
  ∀ (U : X.Opens) (a : X.functionField), a ≠ 0 →
    ((∀ p : PrimeDivisor Y, f p.1 ∈ U → L p ≤ Scheme.ord (pullRational f hη a) p.1) ↔
      (∀ q : PrimeDivisor X, q.1 ∈ U → pushCoefficient f L q ≤ Scheme.ord a q.1))

end Divisors

/--
Does reflexivity of the pushforward of the negative of the Cartier divisor L
force all coefficients of the relatively rationally linearly equivalent effective
exceptional divisor E to have floor zero?

The opening sentence specifies a normal variety over an algebraically closed field
of arbitrary characteristic and a log resolution. Varieties are integral, separated
and of finite type. A log resolution of the variety has smooth source and reduced
exceptional locus a simple normal crossings divisor, as in Kollár 2013, Definition 1.12.
The displayed pushforward and the preceding relative equivalence place L on the
source X′. The parenthetical
reflexivity formulation places the right-hand sheaf on X. The equivalence
L ∼_{ℚ,f} E uses rational coefficients on E and clears denominators before
pulling back a Cartier divisor on X. The sheaf equality is tested on sections
using the orders of nonzero rational functions. Zero is a section on both sides.

Not stated here: The cited converse and the integral equivalence case are background
to the question. The reference to the unpublished manuscript is bibliographic.

Controls for the statement. For the identity resolution there are no exceptional
coefficients. For the quadric cone uv = w², let D be the prime divisor with ideal
(u,w), so 2D is the divisor of u. Its ideal becomes invertible on the resolution
with charts u = a, w = at, v = at² and v = b, w = bs, u = bs². Blow up the point
a = t = 0 and then the crossing of the two exceptional curves. Take L to be the
divisor of the pulled-back ideal. Its negative sheaf pushes forward to the ideal
of D because sections in the ideal pull back to sections and the strict transform
of D imposes the original codimension-one condition.

An exact arithmetic check compared the order of (u,w), given by the minimum of
the orders of its generators, with half the order of u. In order on the strict
transform of D and the three exceptional curves, the ideal orders are (1,1,1,2)
and the orders of u are (2,1,1,2). The resulting coefficients of E are
(0,1/2,1/2,1), with floors (0,0,0,1).
-/
theorem main :
    ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsLogResolution sX f),
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsProper f := hf.proper
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
    ∀ (L : WeilDivisor Y ℤ) (E : WeilDivisor Y ℚ),
      IsCartier L →
      (∀ p, 0 ≤ E p) →
      (∀ p, E p ≠ 0 → Exceptional f p) →
      RelativelyQLinearlyEquivalent f hf.genericPointEq L E →
      PushforwardMatches f hf.genericPointEq L →
      ∀ p : PrimeDivisor Y, ⌊E p⌋ = (0 : ℤ) := by
  sorry

end OMA.S_mo_467254
