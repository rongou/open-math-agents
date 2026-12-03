import Mathlib
/-!
# A spherical model for four equidistant points
For the question about four-point metrics, consider the special case in
which all six distances are 1. The four normalized tetrahedral vertices
lie on the unit sphere with mutual inner product −1/3. Scaling spherical
arc distance by R=1/arccos(−1/3) realizes every distance as 1; the sphere
has curvature arccos(−1/3)². The arc-distance formula used is the usual
R·arccos of the inner product of the corresponding unit vectors.
Source: https://mathoverflow.net/questions/450236
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_450236

noncomputable def vertices : Fin 4 → Fin 3 → ℝ :=
  ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]
noncomputable def unitVertex (i : Fin 4) (j : Fin 3) : ℝ := vertices i j / Real.sqrt 3
noncomputable def radius : ℝ := 1 / Real.arccos (-1/3)
noncomputable def dot (i j : Fin 4) : ℝ := ∑ k, unitVertex i k * unitVertex j k

theorem main : (∀ i : Fin 4, dot i i = 1) ∧ radius > 0 ∧
  (∀ i j : Fin 4, i ≠ j → dot i j = -1/3 ∧ radius * Real.arccos (dot i j) = 1) := by sorry
end OMA.S_mo_450236