import Mathlib

/-!
# A smooth position-dependent rotation can destroy Schwartz decay

Source: https://mathoverflow.net/questions/462528

The proposed action permits every smooth map from three-space to the
rotation group. It can take a Schwartz vector field outside the Schwartz
space, so this prescription does not define the proposed group action.

Use a positive Gaussian envelope a and start with the vector (a,0,0).
At x rotate about the third axis through angle x₀ x₁ / a(x). The second
component is a(x) sin(x₀ x₁/a(x)). Its derivative in the second coordinate
at (t,0,0) is exactly t. Every first directional derivative of a Schwartz
function is bounded. All entries of the matrix field are smooth and its
values lie in SO(3).
-/

noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff SchwartzMap Matrix
namespace OMA.S_mo_462528

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem main : ∃ (A : Space → Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → SchwartzMap Space ℝ),
    (∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) ∧
    ¬ ∃ h : Fin 3 → SchwartzMap Space ℝ, ∀ j x, h j x = ∑ i, A x j i * f i x := by
  sorry

end OMA.S_mo_462528
