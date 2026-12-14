import Mathlib

/-!
# Finite-index overgroups of hyperbolic triangle groups in SL(n, ℝ)

Source: https://mathoverflow.net/questions/104661
Credit: @xstreck1

The orientation-preserving triangle group has three generators with product one.
Consequently its third generator is determined by the first two.
-/

namespace OMA.S_mo_104661

/-- The orders of the three rotations of a hyperbolic triangle. The final
inequality is the result of clearing denominators in 1/p + 1/q + 1/r < 1. -/
structure HyperbolicTriple where
  p : ℕ
  q : ℕ
  r : ℕ
  orders : 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r
  hyperbolic : p*q + q*r + r*p < p*q*r

def relators (t : HyperbolicTriple) : Set (FreeGroup (Fin 3)) :=
  let a := FreeGroup.of (0 : Fin 3)
  let b := FreeGroup.of (1 : Fin 3)
  let c := FreeGroup.of (2 : Fin 3)
  {a ^ t.p, b ^ t.q, c ^ t.r, a*b*c}

abbrev TriangleGroup (t : HyperbolicTriple) := PresentedGroup (relators t)

/-- Any realization of the smaller group in SL(n, ℝ) is contained, with
finite index, in a subgroup isomorphic to the larger triangle group. -/
def OvergroupExists (n : ℕ) : Prop :=
  ∀ s t : HyperbolicTriple, ∀ H : Subgroup (TriangleGroup t),
    H.FiniteIndex → Nonempty (TriangleGroup s ≃* H) →
    ∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ),
      Nonempty (TriangleGroup s ≃* Γ) →
      ∃ Γ₁ : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℝ),
        Γ ≤ Γ₁ ∧ Γ.IsFiniteRelIndex Γ₁ ∧ Nonempty (TriangleGroup t ≃* Γ₁)

/-- The question in dimension three and its dimension-two variant. -/
theorem main : OvergroupExists 3 ∧ OvergroupExists 2 := by
  sorry

end OMA.S_mo_104661
