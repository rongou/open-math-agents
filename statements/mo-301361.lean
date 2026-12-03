import Mathlib

/-!
# Boundary Gram determinant for a filled triangle
MathOverflow question 301361 asks why a boundary Gram determinant equals
the square of a homological torsion order times the spanning-tree count.
For the filled triangle, the oriented boundary column is (1,-1,1); we
compute its Gram determinant as 3 and count the three two-edge subsets of
the triangle, which are its spanning trees. Homology and the general
identity are not formalized.

Source: https://mathoverflow.net/questions/301361
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_301361

def boundary : Matrix (Fin 3) (Fin 1) ℤ := fun i _ => if i = 1 then -1 else 1

theorem main : Matrix.det (boundary.transpose * boundary) = 3 ∧
    ((Finset.univ : Finset (Fin 3)).powerset.filter (fun s => s.card = 2)).card = 3 := by sorry

end OMA.S_mo_301361