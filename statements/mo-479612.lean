import Mathlib
/-! # On the restriction of even/odd-parity representations of O(3)
https://mathoverflow.net/questions/479612 -/
namespace OMA.S_mo_479612
open Matrix
abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ
/- Standard block embedding fixing the third axis. -/
def liftM (A : Plane) : Matrix (Fin 3) (Fin 3) ℝ := !![A 0 0,A 0 1,0; A 1 0,A 1 1,0; 0,0,1]
/- Characters of the vector and traceless symmetric square representations of O(3). The symmetric-square trace is ((tr g)^2+tr(g^2))/2; the trace line is trivial. Twisting by det interchanges the two inversion parities. -/
noncomputable def char1 (A : Plane) (twist : Bool) := (if twist then A.det else 1) * (liftM A).trace
noncomputable def char2 (A : Plane) (twist : Bool) := (if twist then A.det else 1) * (((liftM A).trace^2 + (liftM A * liftM A).trace)/2 - 1)
/- O(2) spin-k character: on rotations it is 2 cos(k theta), the Newton recurrence in tr A = 2 cos theta; on mirrors it vanishes. -/
noncomputable def freq (x : ℝ) : ℕ → ℝ
| 0 => 2
| 1 => x
| k+2 => x * freq x (k+1) - freq x k
noncomputable def spin (A : Plane) (k : ℕ) := if A.det = 1 then freq A.trace k else 0
/- Character expansions, hence decompositions by character uniqueness. a,b count trivial and determinant lines; coefficients start at frequency one. An overall determinant twist swaps a,b and preserves positive spins. -/
noncomputable def expansion (A : Plane) (a b : ℕ) (cs : List ℕ) := (a : ℝ) + b*A.det + (cs.zipIdx.map fun (c,i) => (c : ℝ)*spin A (i+1)).sum
theorem main : ∀ (A : Plane), Aᵀ * A = 1 → ∀ t : Bool,
    char1 A t ^ 3 = (if t then A.det else 1) * expansion A 4 3 [6,3,1] ∧
    char1 A t ^ 4 = expansion A 10 9 [16,10,4,1] ∧
    char2 A t ^ 3 = (if t then A.det else 1) * expansion A 10 9 [18,15,10,6,3,1] ∧
    char2 A t ^ 4 = expansion A 43 42 [80,68,52,35,20,10,4,1] := by sorry
end OMA.S_mo_479612
