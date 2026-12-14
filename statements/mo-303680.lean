import Mathlib

/-!
# Stable torsion free sheaf on smooth projective surface

Source https://mathoverflow.net/questions/303680, asked by user20107.

The surface equivalence in part 1 asks whether a torsion-free coherent sheaf
on a smooth projective complex surface is slope stable with respect to an
ample line bundle if and only if the strict slope inequality holds for
every vector bundle subsheaf of positive smaller rank.

The opening sentence supplies the complex base field, the projective
variety (taken integral) and the torsion-free sheaf. The next sentence
supplies the ample line bundle. Coherence is implicit in the use of rank
and first Chern class in the stability definition. The test uses the usual
convention that a test subsheaf has rank strictly between zero and the rank
of the ambient sheaf. The answer's assertion that the criterion holds for
locally free E uses this convention. A point ideal times a line bundle
would otherwise have the same slope as the line bundle. The sheaf itself
has positive rank so its stated slope is defined. The surface paragraph
supplies dimension two and uses vector bundle to mean a finite locally
free sheaf.

The polarized surface is represented by Proj of a positively graded
finite-type complex domain with degree-zero part ℂ. Its ample line bundle
is the twist O(1). The condition on consecutive degrees gives a homogeneous
unit of degree one locally on the cone away from the irrelevant ideal,
making that open a multiplicative-group torsor over Proj. Smoothness is
tested there, and dimension three of the graded ring gives dimension two
of Proj. The section ring of any ample line bundle on any surface in the
question gives such a presentation. Finite graded torsion-free modules
represent the corresponding coherent sheaves. Sheaf inclusions can be
represented by graded injections using sufficiently high degree pieces,
which represent the same sheaves. Local freeness is tested on the
punctured cone using the torsor. See
https://stacks.math.columbia.edu/tag/01W7,
https://stacks.math.columbia.edu/tag/01QG and
https://stacks.math.columbia.edu/tag/01YR, with the last applied to a
standard Veronese in the nonstandard grading case.

The first paragraph gives slope as c₁(F) · H divided by rank. For large
n the degree-n component has dimension χ(F ⊗ Hⁿ). Subtracting the
rank-normalized Hilbert functions in the order E minus F cancels their
quadratic terms on a surface. Riemann–Roch identifies the linear
coefficient with the slope of E minus the slope of F. The linear lower
bound expresses strict positivity of that coefficient. See Greb, Ross
and Toma, Remark 1.4, https://arxiv.org/abs/1501.04440.

Exact arithmetic checks used the homogeneous monomial counts on P² with
H = O(1) at degrees 3 through 12. For E = I_p ⊕ O(-1), the difference of
the rank-normalized counts was −n/2 for F = I_p and n/2 for F = O(-1),
matching the slope differences −1/2 − 0 and −1/2 − (−1), respectively.
The counts for O(-2) and O(-3) gave at least the margin for O(-1).
For F = O or I_p inside O ⊕ O, the slopes agree and the differences were
the constants zero and one, respectively. Lean also checked that the
standard grading of ℂ[x,y,z] satisfies the polarized surface definition.

Not stated here: part 2 asks about higher dimensions, while the title names
the surface case.
The target in part 1 is the equivalence that the bidual argument is
offered to establish.
-/

namespace OMA.S_mo_303680

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]

def IsPolarizedSurface (grading : ℕ → Submodule ℂ A) [GradedAlgebra grading] : Prop :=
  Algebra.FiniteType ℂ A ∧
    grading 0 = Submodule.span ℂ {1} ∧
    ringKrullDim A = 3 ∧
    ∀ p : PrimeSpectrum A, ¬ (HomogeneousIdeal.irrelevant grading).toIdeal ≤ p.asIdeal →
      Algebra.IsSmoothAt ℂ p.asIdeal ∧
        ∃ (n : ℕ) (f g : A), f ∈ grading n ∧ g ∈ grading (n + 1) ∧
          f ∉ p.asIdeal ∧ g ∉ p.asIdeal

structure GradedTorsionFreeModule (grading : ℕ → Submodule ℂ A) where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module A carrier]
  [complexModule : Module ℂ carrier]
  scalarTower : IsScalarTower ℂ A carrier
  finite : Module.Finite A carrier
  torsionFree : Module.IsTorsionFree A carrier
  piece : ℕ → Submodule ℂ carrier
  isInternal : DirectSum.IsInternal piece
  smul_mem : ∀ {i j : ℕ} {a : A} {m : carrier},
    a ∈ grading i → m ∈ piece j → a • m ∈ piece (i + j)

variable {grading : ℕ → Submodule ℂ A}

instance (M : GradedTorsionFreeModule grading) : AddCommGroup M.carrier := M.addCommGroup

instance (M : GradedTorsionFreeModule grading) : Module A M.carrier := M.module

instance (M : GradedTorsionFreeModule grading) : Module ℂ M.carrier := M.complexModule

noncomputable def genericRank (M : GradedTorsionFreeModule grading) : ℕ :=
  Module.finrank A M.carrier

noncomputable def normalizedHilbertFunction
    (M : GradedTorsionFreeModule grading) (n : ℕ) : ℚ :=
  (Module.finrank ℂ (M.piece n) : ℚ) / (genericRank M : ℚ)

def slopeLess (F E : GradedTorsionFreeModule grading) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ε * (n : ℚ) ≤ normalizedHilbertFunction E n - normalizedHilbertFunction F n

def IsLowerRankSubsheaf (F E : GradedTorsionFreeModule grading) : Prop :=
  0 < genericRank F ∧ genericRank F < genericRank E ∧
    ∃ i : F.carrier →ₗ[A] E.carrier, Function.Injective i ∧
      ∀ (n : ℕ) (m : F.carrier), m ∈ F.piece n → i m ∈ E.piece n

def IsVectorBundle [GradedAlgebra grading] (F : GradedTorsionFreeModule grading) : Prop :=
  ∀ p : PrimeSpectrum A, ¬ (HomogeneousIdeal.irrelevant grading).toIdeal ≤ p.asIdeal →
    Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl F.carrier)

def IsSlopeStable (E : GradedTorsionFreeModule grading) : Prop :=
  ∀ F : GradedTorsionFreeModule grading, IsLowerRankSubsheaf F E → slopeLess F E

theorem main :
    ∀ (grading : ℕ → Submodule ℂ A) [GradedAlgebra grading],
      IsPolarizedSurface grading →
      ∀ E : GradedTorsionFreeModule grading, 0 < genericRank E →
        (IsSlopeStable E ↔
          ∀ F : GradedTorsionFreeModule grading,
            IsLowerRankSubsheaf F E → IsVectorBundle F → slopeLess F E) := by
  sorry

end OMA.S_mo_303680
