import Mathlib

/-!
# Relationship between crystal root operators and usual e_i, f_i?
https://mathoverflow.net/questions/372983

Test the proposed vanishing implication in the adjoint highest weight module
of type A₂. Realize it inside End(ℚ³) with the commutator action; its highest
weight vector is the matrix unit E₁₃. Its crystal is the component of
1 ⊗ 3* in the vector crystal tensored with its dual. Computing words from
these highest weight elements in the ambient tensor products does not require
a membership test for the component.
-/
namespace OMA.S_mo_372983

abbrev Ix := Fin 3
abbrev Color := Fin 2
abbrev Letter := Color × Bool -- true: raising, false: lowering
abbrev CVertex := Ix × Ix -- a ⊗ b*
abbrev Mat := Matrix Ix Ix ℚ

def unitMat (a b : Ix) : Mat := fun x y => if x = a ∧ y = b then 1 else 0

def lieStep (s : Letter) (v : Mat) : Mat :=
  let i := s.1.castSucc
  let j := s.1.succ
  let g := if s.2 then unitMat i j else unitMat j i
  g * v - v * g

/-- Kashiwara tensor product rule. φ on the vector factor is [a=i];
ε on the dual factor is [b=i]. Ties go to the left for e, right for f. -/
def crystalStep (s : Letter) (v : CVertex) : Option CVertex :=
  let i := s.1.castSucc
  let j := s.1.succ
  let phi : Nat := if v.1 = i then 1 else 0
  let eps : Nat := if v.2 = i then 1 else 0
  if s.2 then
    if phi ≥ eps then (if v.1 = j then some (i, v.2) else none)
    else (if v.2 = i then some (v.1, j) else none)
  else
    if phi > eps then (if v.1 = i then some (j, v.2) else none)
    else (if v.2 = j then some (v.1, i) else none)

def crystalWord (w : List Letter) : Option CVertex :=
  w.foldl (fun b s => b.bind (crystalStep s)) (some (0,2))

def lieWord (w : List Letter) : Mat :=
  w.foldl (fun v s => lieStep s v) (unitMat 0 2)

/-- Does zero in the crystal imply zero in the module, even just in A₂? -/
theorem main : ∀ w : List Letter, crystalWord w = none → lieWord w = 0 := by
  sorry

end OMA.S_mo_372983
