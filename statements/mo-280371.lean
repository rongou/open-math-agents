import Mathlib

namespace OMA.S_mo_280371

open Filter Topology

universe u

/-- The ring of holomorphic function germs at the origin of complex n-space. -/
def holomorphicGerms (n : ℕ) : Subring (Germ (𝓝 (0 : Fin n → ℂ)) ℂ) where
  carrier := {g | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ Germ.ofFun f = g}
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

noncomputable instance (n : ℕ) : Algebra ℂ (holomorphicGerms n) := by
  let constants :=
    (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp (Pi.constRingHom (Fin n → ℂ) ℂ)
  refine (constants.codRestrict (holomorphicGerms n) ?_).toAlgebra
  intro c
  change ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ Germ.ofFun f = constants c
  exact ⟨fun _ => c, analyticAt_const, rfl⟩

/-- A local complex analytic algebra is a nonzero quotient of a holomorphic germ ring.
Noetherianity is an intrinsic property of these quotients. -/
def IsAnalyticLocalAlgebra (A : Type*) [CommRing A] [Algebra ℂ A] : Prop :=
  IsNoetherianRing A ∧
    ∃ (n : ℕ) (q : holomorphicGerms n →ₐ[ℂ] A), Function.Surjective q

/-- Flatness and nonsingularity of the analytic fiber at the marked point. -/
def SmoothAtGerm {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsLocalRing A] (f : A →ₐ[ℂ] B) : Prop :=
  letI : Algebra A B := f.toRingHom.toAlgebra
  Module.Flat A B ∧ IsRegularLocalRing (B ⧸ (IsLocalRing.maximalIdeal A).map f.toRingHom)

/-- The fiber-product map for every square-zero extension of infinitesimal analytic points. -/
def HasArtinLifts {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) : Prop :=
  ∀ (D : Type u) [CommRing D] [Algebra ℂ D] [IsLocalRing D] [FiniteDimensional ℂ D],
    ∀ (I : Ideal D), I ^ 2 = ⊥ →
      ∀ (x : B →ₐ[ℂ] D ⧸ I) (y : A →ₐ[ℂ] D),
        x.comp f = (Ideal.Quotient.mkₐ ℂ I).comp y →
        ∃ lift : B →ₐ[ℂ] D, (Ideal.Quotient.mkₐ ℂ I).comp lift = x ∧ lift.comp f = y

/--
MathOverflow 280371, asked by euklid345.
https://mathoverflow.net/questions/280371

A holomorphic morphism is smooth exactly when every compatible pair of maps
from a square-zero extension of local Artin analytic points admits a lift.

The question asks for an analogue in the category of complex analytic spaces.
We use analytic germs at arbitrary points, as in the comment by nfdc23.
https://mathoverflow.net/posts/comments/691174
The stalk description of germs and their morphisms is Grothendieck, Séminaire
Henri Cartan 13, exposé 13, §1. A germ is represented by its nonzero local
complex algebra and a morphism by the induced local algebra homomorphism
in the opposite direction. The quotient presentation permits nilpotents.
Its intrinsic Noetherianity is included in the description of the algebra.
https://www.numdam.org/item/SHC_1960-1961__13_1_A9_0/

The question specifies flatness with non-singular fibres. At a marked point
this is module flatness and regularity of the local analytic fiber ring.
The question explicitly allows tests by Artin local rings. These are the
finite-dimensional local complex algebras of the one-point analytic spaces
in Grothendieck, exposé 13, Theorem 3.1 (iv bis). The extension is the quotient
map on stalks with square-zero kernel, and the two equations on a lift assert
that it restricts to the source-point map and lies over the base map. Every
test is supported at one point, so quantification over germs gives the
criterion at every point of an arbitrary morphism.

Controls used the extension from ℂ[t]/(t³) to ℂ[t]/(t²) on stalks.
For the smooth line, t-coordinate a t modulo t² lifts to a t + b t²
for arbitrary b. For the dual-number point over ℂ, the map sending the
square-zero generator to t modulo t² has no lift, since (t + b t²)²
is t² modulo t³. Exact coefficient arithmetic checked the first identity
for the 49 integer pairs a, b from -3 to 3 and the obstruction for the
seven corresponding choices of b.
-/
theorem main :
    ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
      [IsLocalRing A] [IsLocalRing B],
      IsAnalyticLocalAlgebra A → IsAnalyticLocalAlgebra B →
      ∀ (f : A →ₐ[ℂ] B) [IsLocalHom f.toRingHom], SmoothAtGerm f ↔ HasArtinLifts f := by
  sorry

end OMA.S_mo_280371
