import Mathlib

namespace OMA.S_mo_263225

open scoped TensorProduct
open MulOpposite

universe u

/-- A graded left module with an internal direct sum decomposition. -/
structure GradedLeftModule {R : Type u} [Ring R] (grading : ℤ → AddSubgroup R) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  piece : ℤ → AddSubgroup carrier
  isInternal : DirectSum.IsInternal piece
  smul_mem : ∀ {i j : ℤ} {r : R} {m : carrier},
    r ∈ grading i → m ∈ piece j → r • m ∈ piece (i + j)

section Resolutions

variable {R : Type u} [Ring R] {grading : ℤ → AddSubgroup R}

instance (M : GradedLeftModule grading) : AddCommGroup M.carrier := M.addCommGroup

instance (M : GradedLeftModule grading) : Module R M.carrier := M.module

def PreservesDegree {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (source : ℤ → AddSubgroup M) (target : ℤ → AddSubgroup N)
    (f : M →ₗ[R] N) : Prop :=
  ∀ (i : ℤ) ⦃x : M⦄, x ∈ source i → f x ∈ target i

/-- A degree-zero linear map between graded modules. -/
structure GradedHom (M N : GradedLeftModule grading) where
  linear : M.carrier →ₗ[R] N.carrier
  preservesDegree : PreservesDegree M.piece N.piece linear

def IsGradedInjective (I : GradedLeftModule grading) : Prop :=
  ∀ (M N : GradedLeftModule grading) (f : GradedHom M N) (g : GradedHom M I),
    Function.Injective f.linear →
    ∃ h : GradedHom N I, h.linear.comp f.linear = g.linear

def IsGradedProjective (P : GradedLeftModule grading) : Prop :=
  ∀ (M N : GradedLeftModule grading) (f : GradedHom M N) (g : GradedHom P N),
    Function.Surjective f.linear →
    ∃ h : GradedHom P M, f.linear.comp h.linear = g.linear

/-- The injective resolution is exact and padded by zero modules after a finite index. -/
def HasFiniteGradedInjectiveDimension (grading : ℤ → AddSubgroup R)
    {M : Type u} [AddCommGroup M] [Module R M] (piece : ℤ → AddSubgroup M) : Prop :=
  ∃ (n : ℕ) (I : ℕ → GradedLeftModule grading)
    (d : ∀ j : ℕ, GradedHom (I j) (I (j + 1))) (ι : M →ₗ[R] (I 0).carrier),
    PreservesDegree piece (I 0).piece ι ∧ Function.Injective ι ∧
    Function.Exact ι (d 0).linear ∧
    (∀ j : ℕ, Function.Exact (d j).linear (d (j + 1)).linear) ∧
    (∀ j : ℕ, IsGradedInjective (I j)) ∧
    (∀ j : ℕ, n < j → Subsingleton (I j).carrier)

/-- Every term of the graded projective resolution is finitely generated. -/
def HasFinitelyGeneratedGradedProjectiveResolution (grading : ℤ → AddSubgroup R)
    {M : Type u} [AddCommGroup M] [Module R M] (piece : ℤ → AddSubgroup M) : Prop :=
  ∃ (P : ℕ → GradedLeftModule grading)
    (d : ∀ j : ℕ, GradedHom (P (j + 1)) (P j)) (ε : (P 0).carrier →ₗ[R] M),
    PreservesDegree (P 0).piece piece ε ∧ Function.Surjective ε ∧
    Function.Exact (d 0).linear ε ∧
    (∀ j : ℕ, Function.Exact (d (j + 1)).linear (d j).linear) ∧
    (∀ j : ℕ, IsGradedProjective (P j) ∧ Module.Finite R (P j).carrier)

end Resolutions

section EnvelopingAlgebra

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- The connectedness condition on a nonnegatively graded algebra over a field. -/
def IsConnected (𝒜 : ℤ → Submodule k A) : Prop :=
  (∀ i : ℤ, i < 0 → 𝒜 i = ⊥) ∧
    𝒜 0 = LinearMap.range (Algebra.linearMap k A) ∧
    Function.Injective (algebraMap k A)

def oppositeGrading (𝒜 : ℤ → Submodule k A) (n : ℤ) : Submodule k Aᵐᵒᵖ :=
  (𝒜 n).map (opLinearEquiv k).toLinearMap

/-- The total grading on the enveloping algebra. -/
def envelopingGrading (𝒜 : ℤ → Submodule k A) (n : ℤ) :
    Submodule k (A ⊗[k] Aᵐᵒᵖ) :=
  Submodule.span k {z | ∃ (i j : ℤ) (a b : A),
    i + j = n ∧ a ∈ 𝒜 i ∧ b ∈ 𝒜 j ∧ z = a ⊗ₜ[k] op b}

def HasBimoduleResolution (𝒜 : ℤ → Submodule k A) : Prop :=
  letI : Module (A ⊗[k] Aᵐᵒᵖ) A := instModuleTensorProductMop k A
  HasFinitelyGeneratedGradedProjectiveResolution
    (fun i => (envelopingGrading 𝒜 i).toAddSubgroup) (fun i => (𝒜 i).toAddSubgroup)

/--
G.-S. Zhou, https://mathoverflow.net/questions/263225

If a connected graded algebra has a degreewise finitely generated graded projective
resolution over its enveloping algebra, does finite graded injective dimension of both
regular modules imply finite graded injective dimension of the left regular module over
the enveloping algebra?

The opening sentence's connected graded algebra is a unital associative algebra over
an arbitrary field k, graded in nonnegative degrees with degree zero equal to k.
Its opening tensor product is over k, with the ordinary opposite multiplication and
total grading. The action on the algebra in the next sentence is (a ⊗ op b) • x = a * x * b.
Zhou confirms finite generation of the projective terms in his reply
https://mathoverflow.net/questions/263225#comment721883_263225
The resolution may extend through all homological degrees. For the first question,
graded modules have integer degrees and morphisms preserve degree. The right regular
module is represented as the left regular module over the opposite algebra.

Controls over F₂ used the polynomial algebra and dual numbers. In total degrees 0
through 8, the ranks of the incoming maps matched the nullities of the outgoing maps
in the polynomial bimodule resolution and through homological degree 6 of the periodic
dual numbers resolution. Augmentation ranks matched the dimensions of the algebra
pieces. Multiplication followed by extraction of the top-degree coefficient gave
full-rank pairings of complementary pieces for the dual numbers and their enveloping
algebra. For the free algebra on two letters modulo words of length three, 16,807
basis cases checked associativity of the enveloping action and the degrees of its
nonzero outputs.

Not stated here: The second question asks about the cohomological dimension of the torsion
functor. The title identifies the first question as the central claim.
-/
theorem main :
    ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A]
      (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜],
      IsConnected 𝒜 →
      HasBimoduleResolution 𝒜 →
      HasFiniteGradedInjectiveDimension (fun i => (𝒜 i).toAddSubgroup)
        (fun i => (𝒜 i).toAddSubgroup) →
      HasFiniteGradedInjectiveDimension (fun i => (oppositeGrading 𝒜 i).toAddSubgroup)
        (fun i => (oppositeGrading 𝒜 i).toAddSubgroup) →
      HasFiniteGradedInjectiveDimension (fun i => (envelopingGrading 𝒜 i).toAddSubgroup)
        (fun i => (envelopingGrading 𝒜 i).toAddSubgroup) := by
  sorry

end EnvelopingAlgebra

end OMA.S_mo_263225
