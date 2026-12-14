import Mathlib

/-!
# Lyndon-Hochschild-Serre spectral sequence for chain complexes of projective G-modules

Source: https://mathoverflow.net/questions/499865
Asker: Patricio
Credit: @evnsnclr
-/

namespace OMA.S_mo_499865

open CategoryTheory CategoryTheory.Limits

universe u

/-- The integers lifted to the universe of the group and the modules. -/
def Integers : Type u := ULift.{u} ℤ

instance : CommRing Integers.{u} := inferInstanceAs (CommRing (ULift.{u} ℤ))

instance {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    (Rep.quotientToCoinvariantsFunctor.{u} Integers.{u} N).PreservesZeroMorphisms where
  map_zero X Y := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    let F := Rep.resFunctor (k := Integers.{u}) N.subtype ⋙
      Rep.coinvariantsFunctor Integers.{u} N
    exact congrArg ModuleCat.Hom.hom (F.map_zero X Y)

variable {G : Type u} [Group G]

/-- The complex of diagonal tensors with the coefficient module. -/
noncomputable abbrev diagonalTensor (P : ChainComplex (Rep Integers.{u} G) ℤ)
    (M : Rep Integers.{u} G) : ChainComplex (Rep Integers.{u} G) ℤ :=
  ((MonoidalCategory.tensorLeft M).mapHomologicalComplex (ComplexShape.down ℤ)).obj P

/-- The coefficient complex over the quotient, obtained by taking N-coinvariants. -/
noncomputable abbrev quotientComplex {Q : Type u} [Group Q]
    (π : G →* Q) (surj : Function.Surjective π)
    (P : ChainComplex (Rep Integers.{u} G) ℤ) (M : Rep Integers.{u} G) :
    ChainComplex (Rep Integers.{u} Q) ℤ :=
  let quotientEquiv := QuotientGroup.quotientKerEquivOfSurjective π surj
  let F := Rep.quotientToCoinvariantsFunctor Integers.{u} π.ker ⋙
    Rep.resFunctor (k := Integers.{u}) quotientEquiv.symm.toMonoidHom
  (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (diagonalTensor P M)

/-- The complex computing the homology of P with coefficients in M. -/
noncomputable abbrev coefficientComplex (P : ChainComplex (Rep Integers.{u} G) ℤ)
    (M : Rep Integers.{u} G) : ChainComplex (ModuleCat.{u} Integers.{u}) ℤ :=
  ((Rep.coinvariantsFunctor Integers.{u} G).mapHomologicalComplex
    (ComplexShape.down ℤ)).obj (diagonalTensor P M)

/-- A homological differential has bidegree (-r, r-1). -/
def pageShape (r : ℤ) : ComplexShape (ℕ × ℤ) where
  Rel a b := (a.1 : ℤ) - r = b.1 ∧ a.2 + r - 1 = b.2
  next_eq _ _ := by ext <;> omega
  prev_eq _ _ := by ext <;> omega

abbrev HomologicalSpectralSequence :=
  SpectralSequence (ModuleCat.{u} Integers.{u}) pageShape 2

/-- At this page the outgoing differential leaves the nonnegative columns, and the incoming
differential comes from a row below the lower bound. -/
def stablePage (b : ℤ) (p : ℕ) (q : ℤ) : ℤ :=
  max 2 (max ((p : ℤ) + 1) (q - b + 2))

/-- Each abutment group has a finite increasing filtration. The submodule indexed by p+1
represents the usual F_p, so the quotient at p=0 starts from the zero submodule. -/
def ConvergesTo (E : HomologicalSpectralSequence.{u}) (b : ℤ)
    (H : ℤ → ModuleCat.{u} Integers.{u}) : Prop :=
  (∀ (r : ℤ) (hr : 2 ≤ r) (p : ℕ) (q : ℤ), q < b → IsZero ((E.page r hr).X (p, q))) ∧
  ∃ F : ∀ n, ℕ → Submodule Integers.{u} (H n),
    (∀ n, Monotone (F n)) ∧
    (∀ n, F n 0 = ⊥) ∧
    (∀ (n : ℤ) (p : ℕ), n - b < (p : ℤ) → F n p = ⊤) ∧
    ∀ (p : ℕ) (q : ℤ), let n := (p : ℤ) + q
      Nonempty
        ((E.page (stablePage b p q) (le_max_left _ _)).X (p, q) ≅
          ModuleCat.of Integers.{u} ((F n (p + 1)) ⧸ (F n p).comap (F n (p + 1)).subtype))

/-- For a group extension, a bounded-below complex P of projective ℤG-modules and any
coefficient module M, there is a convergent homological spectral sequence with second page
given by the quotient group homology of the restricted coefficient homology of P, abutting
to the coefficient homology of P over G.

The opening sentence describes a group extension. We use an injective i, a surjective π and
the equality i.range = π.ker. The restriction denoted i^! in the formula uses the induced
identification of N with π.ker. The next sentence asks for arbitrary bounded-below
complexes. We use integer chain degrees with terms zero below an integer b, and natural
group-homology degrees p. Mathlib's equivalence with group-ring modules identifies
projectivity in Rep with projectivity over the group ring. We lift the integers to the
universe of the groups and modules for compatibility with Mathlib's group homology.

In the displayed formula, the coefficient convention for left modules is the usual diagonal
tensor over the integers followed by coinvariants. Equivalently one tensors over the group
ring using inversion on the left factor to make it a right module. Taking N-coinvariants
leaves an action of G ⧸ π.ker on the chain complex. We transport this action to Q via π,
so the homology is taken in Q-representations. The displayed arrow uses homological
differentials of bidegree (-r, r-1) and stabilization to the associated graded of a finite
filtration in each total degree.

Not stated here: the reference request, the proposed Grothendieck construction and its
questions about projectives and derived functors. The theorem states the existence claim
in the displayed formula.

Controls: For G cyclic of order four, N of order two and M the trivial module ℤ/2,
we used two free rank-one terms in degrees -2 and -1 with differential g - 1 for a
generator g of G. We computed the two nonzero coefficient-homology rows, each of
dimension one with trivial quotient action. In total degrees -3 through 4, the filtered
total complex for the periodic quotient resolution gave associated graded pieces of
dimension one at (0, -2) and (1, -2) only. Its homology dimensions agreed with direct
G-coinvariants, which give one copy of ℤ/2 in each of degrees -2 and -1. For the
same P with M = ℤ/3 and g acting by -1, the periodic quotient resolution gives a
zero second page and the differential on direct G-coinvariants is invertible.
-/
theorem main :
    ∀ (N G Q : Type u) [Group N] [Group G] [Group Q]
      (i : N →* G) (π : G →* Q) (_ : Function.Injective i)
      (surj : Function.Surjective π) (_ : i.range = π.ker)
      (P : ChainComplex (Rep Integers.{u} G) ℤ) (M : Rep Integers.{u} G)
      (b : ℤ) (_ : ∀ n < b, IsZero (P.X n)) (_ : ∀ n, Projective (P.X n)),
    ∃ E : HomologicalSpectralSequence.{u},
      (∀ (p : ℕ) (q : ℤ),
        Nonempty ((E.page 2 (le_refl 2)).X (p, q) ≅
          groupHomology ((quotientComplex π surj P M).homology q) p)) ∧
      ConvergesTo E b (fun n => (coefficientComplex P M).homology n) := by
  sorry

end OMA.S_mo_499865
