import Mathlib

namespace OMA.S_mo_63299

open scoped Manifold ContDiff unitInterval
open Set Filter

noncomputable abbrev ComplexModel := modelWithCornersSelf ℂ ℂ

section RiemannSurface

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]

abbrev CovectorField (C : Type*) [TopologicalSpace C] [ChartedSpace ℂ C] :=
  (x : C) → TangentSpace ComplexModel x →L[ℂ] TangentSpace ComplexModel (0 : ℂ)

/-- The function is a primitive of the covector field on the given set. -/
def IsPrimitive (s : Set C) (f : C → ℂ) (form : CovectorField C) : Prop :=
  ∀ x ∈ s, HasMFDerivAt ComplexModel ComplexModel f x (form x)

/-- On a Riemann surface a holomorphic one-form is locally the differential of a
holomorphic function. -/
def HolomorphicOneForms (C : Type*) [TopologicalSpace C] [ChartedSpace ℂ C] :
    Submodule ℂ (CovectorField C) where
  carrier := {form | ∀ x, ∃ s : Set C, IsOpen s ∧ x ∈ s ∧ ∃ f, IsPrimitive s f form}
  zero_mem' := by
    intro x
    refine ⟨univ, isOpen_univ, mem_univ x, (fun _ ↦ 0), ?_⟩
    intro y _
    exact hasMFDerivAt_const (0 : ℂ) y
  add_mem' := by
    intro form η hform hη x
    obtain ⟨s, hs, hxs, f, hf⟩ := hform x
    obtain ⟨t, ht, hxt, k, hk⟩ := hη x
    exact ⟨s ∩ t, hs.inter ht, ⟨hxs, hxt⟩, f + k,
      fun y hy ↦ (hf y hy.1).add (hk y hy.2)⟩
  smul_mem' := by
    intro a form hform x
    obtain ⟨s, hs, hxs, f, hf⟩ := hform x
    exact ⟨s, hs, hxs, a • f, fun y hy ↦ (hf y hy).const_smul a⟩

/-- Integrate along a continuous path by taking the endpoint difference of a
continuous function that locally agrees with a primitive along the path. -/
def HasPathIntegral {x y : C} (γ : Path x y) (form : CovectorField C) (z : ℂ) : Prop :=
  ∃ F : I → ℂ, Continuous F ∧ F 1 - F 0 = z ∧
    ∀ t : I, ∃ (s : Set C) (f : C → ℂ), IsOpen s ∧ γ t ∈ s ∧
      IsPrimitive s f form ∧ ∀ᶠ u in nhds t, F u = f (γ u)

variable {g : ℕ}

/-- In dual coordinates, the period vector of a loop records its integrals
against the elements of the chosen basis. -/
def periodLattice (basis : Module.Basis (Fin g) ℂ (HolomorphicOneForms C)) :
    AddSubgroup (Fin g → ℂ) :=
  AddSubgroup.closure {v | ∃ (x : C) (γ : Path x x),
    ∀ i, HasPathIntegral γ (basis i).val (v i)}

abbrev Jacobian (basis : Module.Basis (Fin g) ℂ (HolomorphicOneForms C)) :=
  (Fin g → ℂ) ⧸ periodLattice basis

end RiemannSurface

def permutationSetoid (C : Type*) (n : ℕ) : Setoid (Fin n → C) where
  r x y := ∃ perm : Equiv.Perm (Fin n), y = x ∘ perm
  iseqv := by
    refine ⟨fun x ↦ ⟨Equiv.refl _, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨perm, rfl⟩
      exact ⟨perm.symm, by funext i; simp [Function.comp_def]⟩
    · rintro x y z ⟨perm, rfl⟩ ⟨other, rfl⟩
      exact ⟨other.trans perm, rfl⟩

abbrev SymmetricPower (C : Type*) (n : ℕ) := Quotient (permutationSetoid C n)

abbrev ProjectiveCoordinates (d : ℕ) := Fin (d + 1) → ℂ

def nonzeroCoordinates (d : ℕ) : TopologicalSpace.Opens (ProjectiveCoordinates d) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

noncomputable def productProjection {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
    {g : ℕ} (basis : Module.Basis (Fin g) ℂ (HolomorphicOneForms C)) (d : ℕ)
    (x : (Fin g → ℂ) × nonzeroCoordinates d) :
    Jacobian basis × Projectivization ℂ (ProjectiveCoordinates d) :=
  (QuotientAddGroup.mk x.1, Projectivization.mk ℂ (↑x.2) x.2.property)

section Quotients

variable {E F H K M N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
variable [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N]

/-- Equip each quotient with the quotient topology and the holomorphic functions
whose pullbacks to the representative space are holomorphic. -/
def BiholomorphicQuotients (IM : ModelWithCorners ℂ E H) (IN : ModelWithCorners ℂ F K)
    {A B : Type*} (q : M → A) (r : N → B) : Prop :=
  letI : TopologicalSpace A := TopologicalSpace.coinduced q inferInstance
  letI : TopologicalSpace B := TopologicalSpace.coinduced r inferInstance
  ∃ e : A ≃ₜ B, ∀ (U : Set B), IsOpen U → ∀ f : B → ℂ,
    MDifferentiableOn IN ComplexModel (f ∘ r) (r ⁻¹' U) ↔
      MDifferentiableOn IM ComplexModel (fun x ↦ f (e (q x))) (q ⁻¹' (e ⁻¹' U))

end Quotients

/--
MathOverflow 63299, asked by YOURS.
https://mathoverflow.net/questions/63299

For every Riemann surface C of genus g and every n at least 2g, is its nth
symmetric power isomorphic to the product of its Jacobian and complex
projective space of dimension n minus g?

The phrase Riemann surface of genus g uses the compact connected convention
implicit in the Jacobian in the opening sentence. A basis of holomorphic
one-forms indexed by Fin g expresses the genus and supplies coordinates on
the dual space. The Jacobian is this dual space modulo the period lattice.
The nth symmetric power is the quotient of ordered n-tuples by permutations.
The displayed product in the question and Arapura’s comment specify the
ordinary global product with projective space, with isomorphism interpreted
biholomorphically. The complex structures on both sides are expressed by
pulling back local holomorphic functions along their quotient projections.

At g = n = 0, both quotient constructions yield a singleton. At g = 1 and
n = 2, the proposed fiber is the projective line. As a numerical check, I
compared the integral self-intersection forms for the symmetric square of
an elliptic curve and its proposed product, on coefficients from -2 to 2
in a section and fiber basis. The forms a² + 2ab and 2ab gave parities
{0, 1} and {0}, respectively. The section of square 1 is described in
https://doi.org/10.1002/mana.202100587.

Not stated here: the Poincaré polynomial and reference questions appear only
in the asker’s follow-up comment.
-/
theorem main : ∀ (C : Type*) [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [ChartedSpace ℂ C] [IsManifold ComplexModel ω C]
    (g n : ℕ) (basis : Module.Basis (Fin g) ℂ (HolomorphicOneForms C)),
    2 * g ≤ n →
    BiholomorphicQuotients (ModelWithCorners.pi (fun _ : Fin n ↦ ComplexModel))
      ((modelWithCornersSelf ℂ (Fin g → ℂ)).prod
        (modelWithCornersSelf ℂ (ProjectiveCoordinates (n - g))))
      (Quotient.mk (permutationSetoid C n) : (Fin n → C) → SymmetricPower C n)
      (productProjection basis (n - g)) := by
  sorry

end OMA.S_mo_63299
