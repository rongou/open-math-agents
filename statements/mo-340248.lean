import Mathlib

/-!
# Integrality of divisors in the canonical bundle formula

Li Yutong, https://mathoverflow.net/questions/340248

For a fibration of normal projective varieties with connected fibers and log
canonical pair (X, Δ), suppose the I-fold adjoint divisor is linearly trivial
over the base. Can the moduli part in the canonical bundle formula be chosen so
that every coefficient of I(K_Z + B + M) is integral?

The question's relative linear equivalence uses the Cartier pullback convention
from the asker's follow-up citing Kollár–Mori. The same follow-up chooses the
moduli representative; the conclusion therefore quantifies existentially over
M with the discriminant B fixed. The positive index I is the integer in the
question's hypothesis. The varieties are over an algebraically closed field of
characteristic zero and ℕ indexes the positive multiples here, as in the
preliminaries of Birkar's paper cited in the question. The discriminant from
the first paragraph uses one minus the log canonical threshold over the generic
point of each prime divisor of the base, as in Section 3.4 of that paper.
https://arxiv.org/abs/1603.05765

Weil divisors have finite support on codimension-one points. Orders use
uniformizers of their discrete valuation rings. Canonical divisors use nonzero
rational top differential forms and the lattice of regular top forms at each
such point. Log canonicity uses crepant pullbacks to proper normal birational
models. The discriminant uses the same models and the pullback of a base
uniformizer at each prime divisor.

Exact rational arithmetic checks compared the coefficients 1 and 1/2 for
the pullback and base in the question's multiplicity-two example. For the
smooth product of an elliptic curve with the projective line, with Δ = 0
and I = 3, the coefficient of I K_Z at infinity was -6, matching the scaled
base adjoint coefficient with B = M = 0.
-/

namespace OMA.S_mo_340248

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

structure NormalScheme (k : Type u) [Field k] where
  scheme : Scheme.{u}
  [integral : IsIntegral scheme]
  toBase : scheme ⟶ Spec (CommRingCat.of k)
  normal : ∀ x : scheme, IsIntegrallyClosed (scheme.presheaf.stalk x)

instance {k : Type u} [Field k] (X : NormalScheme k) : IsIntegral X.scheme :=
  X.integral

variable {k : Type u} [Field k]

noncomputable instance (n : ℕ) :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceToBase (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    ((MvPolynomial.C : k →+* MvPolynomial (Fin (n + 1)) k).codRestrict
      (SetLike.GradeZero.subsemiring (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      (fun a => MvPolynomial.isHomogeneous_C _ a)))

def IsProjective (X : NormalScheme k) : Prop :=
  ∃ (n : ℕ) (i : X.scheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase n = X.toBase

abbrev Prime (X : Scheme.{u}) [IsIntegral X] :=
  {x : X // IsDiscreteValuationRing (X.presheaf.stalk x)}

abbrev Divisor (X : Scheme.{u}) [IsIntegral X] := Prime X →₀ ℚ

def IntegralDivisor {X : Scheme.{u}} [IsIntegral X] (D : Divisor X) : Prop :=
  ∀ x, ∃ m : ℤ, D x = (m : ℚ)

def Uniformizer {X : Scheme.{u}} [IsIntegral X] (x : Prime X)
    (t : X.presheaf.stalk x.val) : Prop :=
  Ideal.span {t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x.val)

def HasOrder {X : Scheme.{u}} [IsIntegral X] (x : Prime X)
    (r : X.functionField) (q : ℚ) : Prop :=
  ∃ (m : ℤ) (t : X.presheaf.stalk x.val) (v : (X.presheaf.stalk x.val)ˣ),
    q = (m : ℚ) ∧ Uniformizer x t ∧
      r = (algebraMap (X.presheaf.stalk x.val) X.functionField t) ^ m *
        algebraMap (X.presheaf.stalk x.val) X.functionField v.val

def LocalEquation {X : Scheme.{u}} [IsIntegral X] (D : Divisor X)
    (x : X) (r : X.functionField) : Prop :=
  r ≠ 0 ∧ ∀ e : Prime X, e.val ⤳ x → HasOrder e r (D e)

def IsCartier {X : Scheme.{u}} [IsIntegral X] (D : Divisor X) : Prop :=
  ∀ x, ∃ r, LocalEquation D x r

noncomputable def pullFunction {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (f : X ⟶ Z) (hf : f (genericPoint X) = genericPoint Z) :
    Z.functionField →+* X.functionField :=
  ((Z.presheaf.stalkCongr (Inseparable.of_eq hf.symm)).hom ≫ f.stalkMap (genericPoint X)).hom

def CartierPullback {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (f : X ⟶ Z) (hf : f (genericPoint X) = genericPoint Z)
    (D : Divisor Z) (D' : Divisor X) : Prop :=
  IsCartier D ∧ ∀ e : Prime X, ∃ r, LocalEquation D (f e.val) r ∧
    HasOrder e (pullFunction f hf r) (D' e)

def QCartierPullback {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (f : X ⟶ Z) (hf : f (genericPoint X) = genericPoint Z)
    (D : Divisor Z) (D' : Divisor X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ CartierPullback f hf (n • D) (n • D')

def IsPrincipal {X : Scheme.{u}} [IsIntegral X] (D : Divisor X) : Prop :=
  ∃ r : X.functionField, r ≠ 0 ∧ ∀ e : Prime X, HasOrder e r (D e)

def RelativelyTrivial {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (f : X ⟶ Z) (hf : f (genericPoint X) = genericPoint Z) (D : Divisor X) : Prop :=
  ∃ (G : Divisor Z) (P : Divisor X), CartierPullback f hf G P ∧ IsPrincipal (D - P)

def QLinearlyEquivalentToPullback {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (f : X ⟶ Z) (hf : f (genericPoint X) = genericPoint Z)
    (D : Divisor X) (L : Divisor Z) : Prop :=
  ∃ (n : ℕ) (P : Divisor X), 0 < n ∧ CartierPullback f hf (n • L) P ∧
    IsPrincipal (n • D - P)

noncomputable abbrev fieldAlgebra (X : NormalScheme k) : Algebra k X.scheme.functionField := by
  letI : Nonempty (⊤ : X.scheme.Opens) := ⟨⟨genericPoint X.scheme, trivial⟩⟩
  exact ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toBase.appTop ≫
    X.scheme.germToFunctionField ⊤).hom.toAlgebra

structure RationalForm (X : NormalScheme k) where
  degree : ℕ
  coefficient : X.scheme.functionField
  arguments : Fin degree → X.scheme.functionField

noncomputable def formDegree (X : NormalScheme k) : ℕ :=
  letI := fieldAlgebra X
  Module.finrank X.scheme.functionField (KaehlerDifferential k X.scheme.functionField)

def HasCanonicalOrder (X : NormalScheme k) (ω : RationalForm X)
    (e : Prime X.scheme) (q : ℚ) : Prop :=
  let F := X.scheme.functionField
  let R := X.scheme.presheaf.stalk e.val
  letI := fieldAlgebra X
  let E : Type u := ↥(ExteriorAlgebra.exteriorPower F ω.degree (KaehlerDifferential k F))
  letI : Module R E := Module.compHom E (algebraMap R F)
  let wedge := fun b : Fin ω.degree → F =>
    exteriorPower.ιMulti F ω.degree (fun i => KaehlerDifferential.D k F (b i))
  let value := ω.coefficient • wedge ω.arguments
  let regular := Submodule.span R (Set.range (fun b : Fin ω.degree → R =>
    wedge (fun i => algebraMap R F (b i))))
  ∃ (basis : E) (a : F), basis ≠ 0 ∧ regular = Submodule.span R {basis} ∧
    HasOrder e a q ∧ value = a • basis

def IsCanonicalFrom (X : NormalScheme k) (ω : RationalForm X)
    (K : Divisor X.scheme) : Prop :=
  ω.degree = formDegree X ∧ ω.coefficient ≠ 0 ∧
    (letI := fieldAlgebra X
     exteriorPower.ιMulti X.scheme.functionField ω.degree
       (fun i => KaehlerDifferential.D k X.scheme.functionField (ω.arguments i)) ≠ 0) ∧
    ∀ e, HasCanonicalOrder X ω e (K e)

structure BirationalModel (X : NormalScheme k) where
  Y : NormalScheme k
  map : Y.scheme ⟶ X.scheme
  overBase : map ≫ X.toBase = Y.toBase
  proper : IsProper map
  generic : map (genericPoint Y.scheme) = genericPoint X.scheme
  birational : Function.Bijective (pullFunction map generic)

noncomputable def pullForm {X : NormalScheme k} (Y : BirationalModel X)
    (ω : RationalForm X) : RationalForm Y.Y :=
  ⟨ω.degree, pullFunction Y.map Y.generic ω.coefficient,
    fun i => pullFunction Y.map Y.generic (ω.arguments i)⟩

def CrepantBoundary {X : NormalScheme k} (Y : BirationalModel X) (ω : RationalForm X)
    (D : Divisor X.scheme) (ΔY : Divisor Y.Y.scheme) : Prop :=
  ∃ KY, IsCanonicalFrom Y.Y (pullForm Y ω) KY ∧
    QCartierPullback Y.map Y.generic D (KY + ΔY)

def LogCanonical (X : NormalScheme k) (ω : RationalForm X)
    (K Δ : Divisor X.scheme) : Prop :=
  IsCanonicalFrom X ω K ∧ (∀ e, 0 ≤ Δ e) ∧
    (∃ n : ℕ, 0 < n ∧ IsCartier (n • (K + Δ))) ∧
    ∀ (Y : BirationalModel X) (ΔY : Divisor Y.Y.scheme),
      CrepantBoundary Y ω (K + Δ) ΔY → ∀ e, ΔY e ≤ 1

def IsDiscriminant {X Z : NormalScheme k} (f : X.scheme ⟶ Z.scheme)
    (hf : f (genericPoint X.scheme) = genericPoint Z.scheme) (ω : RationalForm X)
    (D : Divisor X.scheme) (B : Divisor Z.scheme) : Prop :=
  ∀ z : Prime Z.scheme, IsLUB {s : ℚ |
    ∀ (Y : BirationalModel X) (ΔY : Divisor Y.Y.scheme),
      CrepantBoundary Y ω D ΔY →
      ∀ (e : Prime Y.Y.scheme), f (Y.map e.val) = z.val →
        ∀ (t : Z.scheme.presheaf.stalk z.val) (m : ℚ), Uniformizer z t →
          HasOrder e (pullFunction (Y.map ≫ f)
            (show (Y.map ≫ f) (genericPoint Y.Y.scheme) = genericPoint Z.scheme by
              rw [Scheme.Hom.comp_apply, Y.generic, hf])
            (algebraMap (Z.scheme.presheaf.stalk z.val) Z.scheme.functionField t)) m →
          ΔY e + s * m ≤ 1} (1 - B z)

theorem main : ∀ [IsAlgClosed k] [CharZero k] (X Z : NormalScheme k)
    (f : X.scheme ⟶ Z.scheme) (hf : f (genericPoint X.scheme) = genericPoint Z.scheme)
    (hX : IsProjective X) (hZ : IsProjective Z) (hBase : f ≫ Z.toBase = X.toBase)
    (hFibers : ∀ z : Z.scheme, ConnectedSpace (f.fiber z))
    (ωX : RationalForm X) (ωZ : RationalForm Z) (KX Δ : Divisor X.scheme)
    (KZ B : Divisor Z.scheme) (hLC : LogCanonical X ωX KX Δ)
    (hKZ : IsCanonicalFrom Z ωZ KZ)
    (hQ : ∃ n : ℕ, 0 < n ∧ RelativelyTrivial f hf (n • (KX + Δ)))
    (hB : IsDiscriminant f hf ωX (KX + Δ) B)
    (I : ℕ) (hI : 0 < I) (hTrivial : RelativelyTrivial f hf (I • (KX + Δ))),
    ∃ M : Divisor Z.scheme,
      QLinearlyEquivalentToPullback f hf (KX + Δ) (KZ + B + M) ∧
        IntegralDivisor (I • (KZ + B + M)) := by
  sorry

end OMA.S_mo_340248
