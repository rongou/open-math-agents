import Mathlib

/-!
# Cartier operator and trace

Source https://mathoverflow.net/questions/315571, asked by user39380.

On a smooth projective variety of dimension d over a field of characteristic p,
the duality trace for relative Frobenius descends to top de Rham cohomology,
where it and the inverse Cartier map are mutually inverse.

The opening sentence supplies the field and positive prime characteristic.
The smooth projective variety in the next sentence means an integral scheme
smooth of relative dimension d and admitting a closed immersion over k into
projective space. The Frobenius in that paragraph is relative. On a nonempty
affine chart with ring A we use the tensor product B = k ⊗[k,Frob] A, with the
target copy of k on the left. Under this order of the factors, the a ⊗ 1 in
the displayed formula of the question is written 1 ⊗ a. The B-module action
on forms over A is restriction of scalars along relative Frobenius.

For the target of the inverse Cartier map, we use Piotr Achinger's correction
in https://mathoverflow.net/questions/315571#comment787396_315571 and the
comparison on p. 255 of https://publications.ias.edu/sites/default/files/Number57.pdf.
In top degree that cohomology is the quotient of all top forms by exact forms.
The mutually inverse maps in the last sentence are the induced trace on this
quotient and the inverse Cartier map. The unquotiented trace kills exact
forms, including dt on the affine coordinate chart of the projective line.

We compare the maps on every nonempty affine open with étale coordinates.
Such opens cover any smooth d-dimensional variety. The trace specified in the
question is evaluation at 1 under finite duality. In these coordinates its
normalization is specified by the top monomial coefficient relative to the
relations tᵢ^p = tᵢ′. The trace values on the monomial basis are the local
formula of https://stacks.math.columbia.edu/tag/0FW2, obtained independently
of the inverse Cartier formula. The latter is prescribed on wedges of the
generating differentials by the displayed rule of the question.

Not stated here: the other degrees and the trace for general coefficients.
The final question compares the maps only in degree d for the canonical sheaf.

Controls: on polynomial charts over the prime fields for p = 2, 3, 5 and
d = 0, 1, 2, 3, checked the complementary monomials give a dual basis for
the trace pairing and that partial derivatives span the other monomials.
Checked trace after inverse Cartier on wedges of differentials of sample
polynomials and inverse Cartier after trace modulo exact forms on monomials
with exponents below 2p.
-/

namespace OMA.S_mo_315571

open AlgebraicGeometry CategoryTheory
open scoped BigOperators TensorProduct

universe u v

noncomputable instance projectiveSpaceGrading (k : Type u) [Field k] (n : ℕ) :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

/-- The structural morphism of projective n-space over k. -/
noncomputable def projectiveSpaceToSpec (k : Type u) [Field k] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ⟶ Spec (.of k) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let constants : k →+* grading 0 :=
    (GradedRing.projZeroRingHom' grading).comp MvPolynomial.C
  Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants)

/-- A projective k-scheme admits a closed immersion over k into projective space. -/
def IsProjective {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
    IsClosedImmersion j ∧ j ≫ projectiveSpaceToSpec k n = s

/-- The k-algebra structure on the ring of sections of an open subscheme of X. -/
noncomputable abbrev sectionAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    s.appLE ⊤ U (by simp)).hom).toAlgebra

section Affine

variable (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]

/-- The coordinate ring of the Frobenius twist. The left tensor factor is the
target copy of k, with structural map from the source copy given by Frobenius. -/
abbrev FrobeniusTwist := AdjoinPthRoots k ⊗[k] A

/-- The ring map of relative Frobenius sends b ⊗ a to b times a^p. -/
noncomputable def relativeFrobenius (p : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial A] :
    FrobeniusTwist k A →+* A := by
  letI : ExpChar A p :=
    expChar_of_injective_algebraMap (algebraMap k A).injective p
  let f : AdjoinPthRoots k →+* A :=
    (algebraMap k A).comp (AdjoinPthRoots.root k).symm.toRingHom
  let toTensor : FrobeniusTwist k A →+* A ⊗[k] A :=
    Algebra.TensorProduct.mapRingHom (frobenius k p) f (frobenius A p)
      (by
        ext r
        change algebraMap k A
            ((AdjoinPthRoots.root k).symm (algebraMap k (AdjoinPthRoots k) r)) =
          algebraMap k A (r ^ p)
        rw [← AdjoinPthRoots.root_pow (k := k) p r, map_pow,
          RingEquiv.symm_apply_apply])
      ((algebraMap k A).frobenius_comm p).symm
  exact (Algebra.TensorProduct.lift (AlgHom.id k A) (AlgHom.id k A)
    (fun _ _ => .all _ _)).toRingHom.comp toTensor

/-- Top Kähler forms, written as the exterior power of Kähler differentials. -/
noncomputable abbrev Forms (R : Type*) (S : Type*) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ) :=
  ⋀[S]^d Ω[S⁄R]

/-- The wedge of the differentials of the given functions, in their index order. -/
noncomputable def wedgeD (R : Type*) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (a : Fin d → S) : Forms R S d :=
  exteriorPower.ιMulti S d (fun i => KaehlerDifferential.D R S (a i))

/-- The image of the preceding de Rham differential in top degree. The generators
are the derivatives of the forms a₀ da₁ ∧ ⋯ ∧ da₍d−1₎. -/
noncomputable def exactTopForms (p d : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial A] :
    letI := Module.compHom (Forms k A d) (relativeFrobenius k A p)
    Submodule (FrobeniusTwist k A) (Forms k A d) := by
  letI := Module.compHom (Forms k A d) (relativeFrobenius k A p)
  exact if d = 0 then ⊥ else Submodule.span _ (Set.range (wedgeD k A (d := d)))

/-- The comparison on an affine open with étale coordinates t. -/
noncomputable def CartierTraceOnChart (p d : ℕ) [Fact p.Prime] [CharP k p] [Nontrivial A]
    (t : Fin d → A) : Prop :=
  let B := FrobeniusTwist k A
  let M := Forms k A d
  let N := Forms (AdjoinPthRoots k) B d
  letI : Module B M := Module.compHom M (relativeFrobenius k A p)
  let E : Submodule B M := exactTopForms k A p d
  let q : M →ₗ[B] M ⧸ E := E.mkQ
  let twist : A → B := fun a => (1 : AdjoinPthRoots k) ⊗ₜ[k] a
  ∃ (tr : M →ₗ[B] N) (trOnCohomology : (M ⧸ E) →ₗ[B] N)
    (inverseCartier : N →ₗ[B] (M ⧸ E)),
    (∀ e : Fin d → Fin p,
      tr ((∏ i, t i ^ (e i : ℕ)) • wedgeD k A t) =
        if ∀ i, (e i : ℕ) = p - 1 then wedgeD (AdjoinPthRoots k) B (twist ∘ t) else 0) ∧
    tr = trOnCohomology.comp q ∧
    (∀ a : Fin d → A,
      inverseCartier (wedgeD (AdjoinPthRoots k) B (twist ∘ a)) =
        q (exteriorPower.ιMulti A d
          (fun i => (a i ^ (p - 1)) • KaehlerDifferential.D k A (a i)))) ∧
    trOnCohomology.comp inverseCartier = LinearMap.id ∧
    inverseCartier.comp trOnCohomology = LinearMap.id

end Affine

theorem main :
    ∀ (k : Type u) [Field k] (p d : ℕ) [Fact p.Prime] [CharP k p]
      (X : Scheme.{u}) (s : X ⟶ Spec (.of k)) [IsIntegral X]
      [SmoothOfRelativeDimension d s], IsProjective s →
    ∀ (U : X.Opens) (_ : IsAffineOpen U) [Nonempty U],
      letI : Algebra k Γ(X, U) := sectionAlgebra s U
      ∀ t : Fin d → Γ(X, U), (MvPolynomial.aeval (R := k) t).toRingHom.Etale →
        CartierTraceOnChart k Γ(X, U) p d t := by
  sorry

end OMA.S_mo_315571
