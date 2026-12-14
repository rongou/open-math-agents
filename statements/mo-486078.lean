import Mathlib.Topology.Instances.AddCircle.Real

namespace OMA.S_mo_486078

/-!
MO 486078: Openness of quasi-projectivity.

Question: Let C be a nonsingular curve and Z -> C a flat morphism of Noetherian
schemes over C, and let T = { c ∈ C : Z_c is quasi-projective }. Is T open, or
closed?

The answer is No (neither open nor closed in general): as shown in the top
comment (Piotr Achinger / Jason Starr), there is a flat proper family Z -> C
over a complex elliptic curve C(ℂ) ≅ (ℝ/ℤ) × (ℝ/ℤ) for which the quasi-projective
locus T is the torsion subgroup
  T = { p ∈ (ℝ/ℤ) × (ℝ/ℤ) | ∃ n : ℕ, 0 < n ∧ n • p = 0 }.
In both the analytic topology on (ℝ/ℤ) × (ℝ/ℤ) and the cofinite (Zariski)
topology on a curve, T is neither open nor closed (T and Tᶜ are both dense and
both infinite).

We state the positive claim as `main` so its negation is proved as `OMA.disproof`.

Credit: @yhay81
-/

/-- The torsion locus of the complex elliptic curve `(ℝ/ℤ) × (ℝ/ℤ)` modeled as
`AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
def torsionLocus : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  { p | ∃ n : ℕ, 0 < n ∧ n • p = 0 }

/-- Positive claim of MO 486078 (to be disproved): the torsion locus `T` on the
complex elliptic curve `(ℝ/ℤ) × (ℝ/ℤ)` is either open or closed in the analytic
topology, or finite or cofinite (i.e. Zariski closed or open). -/
theorem main :
    IsOpen torsionLocus ∨
    IsClosed torsionLocus ∨
    torsionLocus.Finite ∨
    torsionLocusᶜ.Finite := by
  sorry

end OMA.S_mo_486078
