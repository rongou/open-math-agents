import Mathlib

/-!
# Isomorphisms between extension group and 𝔲-cohomology

Source: https://mathoverflow.net/questions/238636
Asker: Steven
Credit: @evnsnclr

The degree-zero comparison asks whether maps from the generalized Verma module of highest weight
μ to N are isomorphic, as complex vector spaces, to Levi-module maps from L(𝔩, μ) to the
vectors of N fixed by the nilradical.

The opening sentence fixes a finite-dimensional complex semisimple Lie algebra with a Cartan
inside a Borel and uses Humphreys Chapter 9. Accordingly the parabolic contains that Borel,
𝔩 is its Levi containing the Cartan, and 𝔲 is its largest nilpotent ideal.
In Humphreys Section 9.3, membership in parabolic category 𝒪 means finite generation over
U(𝔤), a direct sum of finite-dimensional simple Levi modules, and local finiteness for 𝔲.
The direct sum condition is expressed by the simple Levi submodules spanning N.
As in the answer at https://mathoverflow.net/a/240087,
L(𝔩, μ) is the finite-dimensional irreducible Levi module of highest weight μ, extended by zero
on 𝔲 and induced to 𝔤. A highest-weight vector has Cartan weight μ and is killed by the
derived algebra of the Levi Borel 𝔟 ∩ 𝔩. The presentation of the induced module uses the relations
x ⊗ v = 1 ⊗ (x · v) for x in 𝔩 and y ⊗ v = 0 for y in 𝔲, in U(𝔤) ⊗ℂ L(𝔩, μ).
The question ranges over all n in ℕ. In degree zero, Ext is Hom in the full subcategory,
and H⁰ is the space of vectors annihilated by 𝔲. The comparison is Frobenius reciprocity
for parabolic induction, with maps from the inducing module landing in those invariants.

Numerical controls used the (2,1) standard parabolic in sl₃ and the defining module N = ℂ³.
The dimensions computed from the Verma generator relations and from the Levi Hom into
ker(E₁₃) ∩ ker(E₂₃) both gave 1 for the upper-left defining Levi module and 0 for the
bottom-right character, respectively.

Not stated here: the positive-degree comparisons, which require computing higher Ext in
parabolic category 𝒪 and comparing it to higher Lie algebra cohomology.
-/

namespace OMA.S_mo_238636

open scoped TensorProduct

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G]

/-- Data for a standard parabolic and its Levi decomposition. -/
structure ParabolicData (G : Type*) [LieRing G] [LieAlgebra ℂ G] where
  h : LieSubalgebra ℂ G
  b : LieSubalgebra ℂ G
  p : LieSubalgebra ℂ G
  cartan : h.IsCartanSubalgebra
  cartan_le_borel : h ≤ b
  borel_solvable : LieAlgebra.IsSolvable b
  borel_maximal : ∀ q : LieSubalgebra ℂ G, b ≤ q → LieAlgebra.IsSolvable q → q ≤ b
  borel_le_parabolic : b ≤ p
  levi : LieSubalgebra ℂ p
  nilradical : LieIdeal ℂ p
  nilpotent : LieRing.IsNilpotent nilradical
  largest_nilpotent : ∀ I : LieIdeal ℂ p, LieRing.IsNilpotent I → I ≤ nilradical
  levi_complement : IsCompl levi.toSubmodule nilradical.toSubmodule
  cartan_le_levi : h ≤ levi.map p.incl

def InParabolicO (d : ParabolicData G) (N : Type*) [AddCommGroup N] [Module ℂ N]
    [LieRingModule G N] [LieModule ℂ G N] : Prop :=
  (∃ s : Finset N, LieSubmodule.lieSpan ℂ G (s : Set N) = ⊤) ∧
  sSup {S : LieSubmodule ℂ d.levi N |
    FiniteDimensional ℂ S ∧ LieModule.IsIrreducible ℂ d.levi S} = ⊤ ∧
  ∀ v : N, Module.Finite ℂ (LieSubmodule.lieSpan ℂ d.nilradical {v})

def HasHighestWeight (d : ParabolicData G) (μ : d.h →ₗ[ℂ] ℂ) (F : Type*)
    [AddCommGroup F] [Module ℂ F] [LieRingModule d.levi F] : Prop :=
  ∃ v : F, v ≠ 0 ∧
    (∀ x : d.levi, ∀ hx : ((x : d.p) : G) ∈ d.h, ⁅x, v⁆ = μ ⟨_, hx⟩ • v) ∧
    ∀ x y : d.levi, ((x : d.p) : G) ∈ d.b → ((y : d.p) : G) ∈ d.b → ⁅⁅x, y⁆, v⁆ = 0

local instance (A : Type*) [Ring A] : LieRing A := LieRing.ofAssociativeRing

/-- The action by left multiplication on the enveloping algebra factor. -/
def vermaTensorAction (G F : Type*) [LieRing G] [LieAlgebra ℂ G]
    [AddCommGroup F] [Module ℂ F] :
    G →ₗ⁅ℂ⁆ Module.End ℂ (UniversalEnvelopingAlgebra ℂ G ⊗[ℂ] F) :=
  (Algebra.lsmul ℂ ℂ (UniversalEnvelopingAlgebra ℂ G ⊗[ℂ] F)).toLieHom.comp
    (UniversalEnvelopingAlgebra.ι ℂ)

instance (F : Type*) [AddCommGroup F] [Module ℂ F] :
    LieRingModule G (UniversalEnvelopingAlgebra ℂ G ⊗[ℂ] F) :=
  LieRingModule.compLieHom _ (vermaTensorAction G F)

instance (F : Type*) [AddCommGroup F] [Module ℂ F] :
    LieModule ℂ G (UniversalEnvelopingAlgebra ℂ G ⊗[ℂ] F) :=
  LieModule.compLieHom _ (vermaTensorAction G F)

def vermaRelations (d : ParabolicData G) (F : Type*) [AddCommGroup F] [Module ℂ F]
    [LieRingModule d.levi F] : LieSubmodule ℂ G (UniversalEnvelopingAlgebra ℂ G ⊗[ℂ] F) :=
  LieSubmodule.lieSpan ℂ G
    (Set.range (fun xv : d.levi × F =>
      UniversalEnvelopingAlgebra.ι ℂ ((xv.1 : d.p) : G) ⊗ₜ[ℂ] xv.2 -
        1 ⊗ₜ[ℂ] ⁅xv.1, xv.2⁆) ∪
     Set.range (fun yv : d.nilradical × F =>
      UniversalEnvelopingAlgebra.ι ℂ ((yv.1 : d.p) : G) ⊗ₜ[ℂ] yv.2))

abbrev GeneralizedVerma (d : ParabolicData G) (F : Type*) [AddCommGroup F] [Module ℂ F]
    [LieRingModule d.levi F] :=
  (UniversalEnvelopingAlgebra ℂ G ⊗[ℂ] F) ⧸ vermaRelations d F

def zeroCohomology (d : ParabolicData G) (N : Type*) [AddCommGroup N] [Module ℂ N]
    [LieRingModule G N] [LieModule ℂ G N] : LieSubmodule ℂ d.levi N where
  carrier := {v | ∀ y : d.nilradical, ⁅(y : d.p), v⁆ = 0}
  zero_mem' y := lie_zero (y : d.p)
  add_mem' hv hw y := by rw [lie_add, hv y, hw y, add_zero]
  smul_mem' c v hv y := by rw [lie_smul, hv y, smul_zero]
  lie_mem {x v} hv y := by
    change ⁅(y : d.p), ⁅(x : d.p), v⁆⁆ = 0
    rw [leibniz_lie, hv y, lie_zero, add_zero]
    exact hv ⟨_, lie_mem_left ℂ d.p d.nilradical (y : d.p) (x : d.p) y.property⟩

theorem main :
    ∀ {G : Type*} [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
      [LieAlgebra.IsSemisimple ℂ G] (d : ParabolicData G) (μ : d.h →ₗ[ℂ] ℂ)
      (F : Type*) [AddCommGroup F] [Module ℂ F] [LieRingModule d.levi F] [LieModule ℂ d.levi F]
      [FiniteDimensional ℂ F] [LieModule.IsIrreducible ℂ d.levi F] (_ : HasHighestWeight d μ F)
      (N : Type*) [AddCommGroup N] [Module ℂ N] [LieRingModule G N] [LieModule ℂ G N]
      (_ : InParabolicO d N),
      Nonempty ((GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) ≃ₗ[ℂ]
        (F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N)) := by
  sorry

end OMA.S_mo_238636
