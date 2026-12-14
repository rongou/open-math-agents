import Mathlib

namespace OMA.S_mo_228315

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable def projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveSpaceToBase (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    MvPolynomial.gradedAlgebra
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).comp
        MvPolynomial.C))

def ProjectiveOverField {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase k n = π

abbrev ProjectiveOverField.separated {k : Type u} [Field k] {X : Scheme.{u}}
    {π : X ⟶ Spec (CommRingCat.of k)} (hπ : ProjectiveOverField π) :
    X.IsSeparated := by
  obtain ⟨n, i, hi, _⟩ := hπ
  have : IsClosedImmersion i := hi
  have : (projectiveSpace k n).IsSeparated := by
    let grading : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
      MvPolynomial.gradedAlgebra
    unfold projectiveSpace
    infer_instance
  constructor
  rw [← terminal.comp_from i]
  infer_instance

noncomputable def genericPointOnDomain {X Y : Scheme.{u}} [IsIntegral X]
    (f : X.PartialMap Y) : f.domain.toScheme :=
  ⟨genericPoint X, (genericPoint_spec X).mem_open_set_iff f.domain.isOpen |>.mpr
    (by simpa using f.dense_domain.nonempty)⟩

def GenericallyFiniteSeparable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X.PartialMap Y) : Prop :=
  let η := genericPointOnDomain f
  letI := (f.hom.residueFieldMap η).hom.toAlgebra
  f.hom η = genericPoint Y ∧
    Module.Finite (Y.residueField (f.hom η)) (f.domain.toScheme.residueField η) ∧
    Algebra.IsSeparable (Y.residueField (f.hom η)) (f.domain.toScheme.residueField η)

abbrev ClosedPoint (X : Scheme.{u}) :=
  { p : X // IsClosed ({p} : Set X) }

abbrev ZeroCycle (X : Scheme.{u}) :=
  ClosedPoint X →₀ ℤ

noncomputable def localLength (F : Scheme.{u}) (p : F) : ℕ :=
  (Module.length (F.presheaf.stalk p) (F.presheaf.stalk p)).toNat

def RepresentsFiberCycle {F Y : Scheme.{u}} (i : F ⟶ Y) (z : ZeroCycle Y) : Prop :=
  (∀ p : F, ∃ q : ClosedPoint Y, q.val = i p ∧ z q = (localLength F p : ℤ)) ∧
    (∀ q : ClosedPoint Y, q.val ∉ Set.range i → z q = 0)

/--
https://mathoverflow.net/questions/228315, asked by user3001.

Part 1 asks whether the zero-cycle associated to the fiber of the finite
restriction over a rational point x can be regarded as a zero-cycle on Y.
The coefficients on Y are the local lengths of the scheme-theoretic fiber
at the corresponding points, with coefficient zero away from its image.

The phrase smooth projective k-varieties uses the convention of integral
schemes smooth over Spec k with a closed embedding into projective space
over k. The phrase generically finite (and separable) rational map uses
the finite separable extension of the two generic residue fields, so the
generic point of the domain maps to the generic point of X. The notation
f⁻¹(U) means the preimage of U inside the maximal domain of the rational
map. The condition x ∈ U(k) means that x is a section over Spec k.
The phrase zero-cycle associated to the fiber uses the scheme-theoretic
fiber and its local lengths. See https://stacks.math.columbia.edu/tag/02QS.

Not stated here: Part 2 asks about the degree of a difference in CH₀(Y),
a separate assertion about two fibers.

Controls checked over the field with three elements for the map t ↦ t²
on the projective line in the affine chart. At x = 0, 1, and 2 the fiber
coefficients are respectively 2 at a rational point, 1 at each of two
rational points, and 1 at a closed point of degree 2. Each comparison
uses the exponents of the irreducible factors of t² − x in the fiber
algebra and the same closed points in the affine chart of Y.
-/
theorem main : ∀ (k : Type u) [Field k] (X Y : Scheme.{u}) [IsIntegral X] [IsIntegral Y]
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k))
    [Smooth πX] [Smooth πY] (hX : ProjectiveOverField πX) (hY : ProjectiveOverField πY)
    (f : Y ⤏ X) (U : X.Opens),
    letI : X.IsSeparated := hX.separated
    let g := f.toPartialMap
    g.hom ≫ πX = g.domain.ι ≫ πY →
    GenericallyFiniteSeparable g →
    IsFinite (g.hom ∣_ U) →
    ∀ (x : Spec (CommRingCat.of k) ⟶ U.toScheme),
      x ≫ U.ι ≫ πX = 𝟙 _ →
      ∃ z : ZeroCycle Y, RepresentsFiberCycle
        (pullback.fst (g.hom ∣_ U) x ≫ (g.hom ⁻¹ᵁ U).ι ≫ g.domain.ι) z := by
  sorry

end OMA.S_mo_228315
