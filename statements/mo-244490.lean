import Mathlib

/-!
# How many different solutions does this cube puzzle have?

Source: https://mathoverflow.net/questions/244490
Credit: @Eloitor

The photo https://i.sstatic.net/Q9U2F.jpg shows the thirteen pieces.
We follow John K's answer https://mathoverflow.net/a/492774 and its comments
for the piece names and the convention of identifying the 24 rotations of
the completed cube. Mirror images count separately, as also explained at
https://puzzling.stackexchange.com/a/58409.
-/

namespace OMA.S_mo_244490

abbrev Cell := Fin 3 → ℤ

/-- The twelve pentacubes and the corner tetracube, in the order given in
the answer's comments. Names follow the catalogue in
https://github.com/mlepage/polycube-solver/blob/master/polycube-solver.lua.
The J and L pieces form two mirror pairs. -/
def pieces : Fin 13 → Finset Cell :=
  ![ {![1,0,0], ![1,1,0], ![1,2,0], ![0,1,0], ![2,2,0]},  -- F_
     {![0,2,0], ![1,2,0], ![2,2,0], ![1,1,0], ![1,0,0]},  -- T_
     {![0,0,0], ![0,1,0], ![0,2,0], ![1,0,0], ![2,0,0]},  -- V_
     {![0,2,0], ![0,1,0], ![1,1,0], ![1,0,0], ![2,0,0]},  -- W_
     {![1,1,0], ![0,1,0], ![2,1,0], ![1,0,0], ![1,2,0]},  -- X_
     {![0,2,0], ![1,2,0], ![1,1,0], ![1,0,0], ![2,0,0]},  -- Z_
     {![1,0,0], ![1,1,0], ![1,2,0], ![0,0,0], ![1,2,1]},  -- J1
     {![1,0,0], ![1,1,0], ![1,2,0], ![0,0,0], ![0,0,1]},  -- J4
     {![0,0,0], ![0,1,0], ![0,2,0], ![1,0,0], ![0,2,1]},  -- L1
     {![0,0,0], ![0,1,0], ![0,2,0], ![1,0,0], ![1,0,1]},  -- L4
     {![0,1,0], ![1,1,0], ![2,1,0], ![1,0,0], ![1,1,1]},  -- T1
     {![0,0,0], ![0,1,0], ![1,0,0], ![0,1,1], ![1,0,1]},  -- A_
     {![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1]} ]           -- 4^

def box : Finset Cell :=
  Finset.univ.image (fun x : Fin 3 → Fin 4 => fun i => (x i : ℤ))

/-- Integral orthogonal matrices of determinant one are precisely the
orientation-preserving signed permutation matrices. -/
abbrev Rotation := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℤ)

def move (R : Rotation) (t : Cell) (s : Finset Cell) : Finset Cell :=
  s.image (fun p => R.val.mulVec p + t)

/-- Record only the occupied cells of each piece. Each piece moves rigidly
and the resulting sets partition the box. -/
def IsAssembly (a : Fin 13 → Finset Cell) : Prop :=
  (∀ i, ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
  (∀ i j, i ≠ j → Disjoint (a i) (a j)) ∧
  Finset.univ.biUnion a = box

abbrev Assembly := {a : Fin 13 → Finset Cell // IsAssembly a}

/-- A single rigid motion preserving the box must carry all pieces at once. -/
def SameUpToRotation (a b : Assembly) : Prop :=
  ∃ (R : Rotation) (t : Cell), move R t box = box ∧
    ∀ i, move R t (a.val i) = b.val i

theorem main : Nat.card (Quot SameUpToRotation) = 15580 := by
  sorry

end OMA.S_mo_244490
