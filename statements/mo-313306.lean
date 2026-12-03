import Mathlib

/-!
# Neither dimension comparison holds for a subcomplex

King Khan, MathOverflow 313306, https://mathoverflow.net/questions/313306.
Take two consecutive degrees, both rational planes. In degree zero put the whole
plane in the third summand. In degree one put the two coordinate lines in the
first and second summands respectively, and put zero in the third. Thus both
lower summands are preserved, the final third summand vanishes, and the only
basis-image hypotheses are that each column of `d` has both entries nonzero.
In terminal degree the outgoing differential is zero. For Question 1 the two
spaces compared are `range d ⊓ axis` and zero. For Question 2 the two homology
spaces are the cokernel of `d` and the first coordinate line (no boundaries in
the first summand). The same example gives strict failure of both comparisons.
-/
namespace OMA.S_mo_313306

abbrev Plane := ℚ × ℚ

/-- The first summand in terminal degree. -/
def axis : Submodule ℚ Plane := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)

theorem main : ∃ d : Plane →ₗ[ℚ] Plane,
    (d (1,0)).1 ≠ 0 ∧ (d (1,0)).2 ≠ 0 ∧
    (d (0,1)).1 ≠ 0 ∧ (d (0,1)).2 ≠ 0 ∧
    0 < Module.finrank ℚ (LinearMap.range d ⊓ axis : Submodule ℚ Plane) ∧
    Module.finrank ℚ (Plane ⧸ LinearMap.range d) < Module.finrank ℚ axis := by
  sorry

end OMA.S_mo_313306
