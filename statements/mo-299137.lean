import Mathlib

/-! # Does this variant of singular chains have a name?
https://mathoverflow.net/questions/299137

The historical naming question is not a proposition about the objects. We test the
asserted agreement with singular homology for nice spaces, with the topology on
coefficients permitted by the question. In degree zero the point already gives a
counterexample for the usual topological ring ℝ. The interval is the standard
1-simplex; its boundary is value at 1 minus value at 0. In degree zero normalization
does not change the boundary image.
-/

namespace OMA.S_mo_299137

abbrev I := Set.Icc (0 : ℝ) 1

def v₀ : I := ⟨0, by norm_num⟩
def v₁ : I := ⟨1, by norm_num⟩

/-- Degree-zero boundaries in the singular module of the free topological
ℝ-module on a point, namely ℝ itself. -/
def boundaries : Submodule ℝ ℝ :=
  Submodule.span ℝ (Set.range fun s : C(I, ℝ) => s v₁ - s v₀)

/-- In degree zero the comparison sends the generator of the usual homology
of a point to the class of the free generator in the new theory. -/
theorem main : ¬ Function.Injective (boundaries.mkQ : ℝ →ₗ[ℝ] ℝ ⧸ boundaries) := by sorry

end OMA.S_mo_299137
