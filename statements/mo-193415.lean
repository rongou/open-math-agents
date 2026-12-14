import Mathlib

/-!
# Young symmetrizers on a self-conjugate shape

Source: https://mathoverflow.net/questions/193415
Credit: @romius

Label each box by its position, which identifies the symmetric group with
permutations of the entries in the row-reading tableau. A tabloid records the
row containing each label. The complex Specht module is the span of the
translates of the signed column polytabloid in the tabloid permutation module.

The question asks when the two unsigned sums have nonzero product on that
module. We state a finite signed-count criterion on the shape. Give every box
an entry so that the entries in each row permute its column indices and those
in each column permute its row indices. Weight the filling by the sign of the
induced column permutation of all boxes. On a square these are precisely Latin
squares, weighted by the product of their column signs.
-/

namespace OMA.S_mo_193415

abbrev Box (D : YoungDiagram) := ↥D.cells
abbrev BoxPerm (D : YoungDiagram) := Equiv.Perm (Box D)
abbrev TabloidLabel (D : YoungDiagram) := Box D → ℕ
abbrev Vectors (D : YoungDiagram) := TabloidLabel D → ℂ

def row {D : YoungDiagram} (p : Box D) : ℕ := p.val.1
def col {D : YoungDiagram} (p : Box D) : ℕ := p.val.2

def stabilizer {D : YoungDiagram} (label : TabloidLabel D) : Subgroup (BoxPerm D) where
  carrier := {g | ∀ p, label (g p) = label p}
  one_mem' := fun _ => rfl
  mul_mem' {g h} hg hh p := (hg (h p)).trans (hh p)
  inv_mem' {g} hg p := by simpa using (hg (g⁻¹ p)).symm

abbrev rowGroup (D : YoungDiagram) := stabilizer (@row D)
abbrev colGroup (D : YoungDiagram) := stabilizer (@col D)

noncomputable def shift {D : YoungDiagram} (g : BoxPerm D) :
    Vectors D →ₗ[ℂ] Vectors D where
  toFun v t := v (t ∘ g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def average {D : YoungDiagram} (H : Subgroup (BoxPerm D)) :
    Vectors D →ₗ[ℂ] Vectors D := by
  classical
  exact ∑ h : H, shift h.val

noncomputable def polytabloid (D : YoungDiagram) : Vectors D := by
  classical
  exact fun t => ∑ c : colGroup D, if t = row ∘ c.val then
    (((Equiv.Perm.sign c.val : ℤˣ) : ℤ) : ℂ) else 0

/-- All vectors here have support on the orbit of the row-reading tabloid. -/
noncomputable def specht (D : YoungDiagram) : Submodule ℂ (Vectors D) :=
  Submodule.span ℂ (Set.range fun g : BoxPerm D => shift g (polytabloid D))

def NonzeroOnSpecht (D : YoungDiagram) : Prop :=
  ∃ v ∈ specht D, average (rowGroup D) (average (colGroup D) v) ≠ 0

/-- A row permutation and a column permutation determine the same filling when
the new column index of the first equals the new row index of the second. -/
noncomputable def signedFillings (D : YoungDiagram) : ℤ := by
  classical
  exact ∑ r : rowGroup D, ∑ c : colGroup D, if col ∘ r.val = row ∘ c.val then
    ((Equiv.Perm.sign c.val : ℤˣ) : ℤ) else 0

theorem main : ∀ D : YoungDiagram, D.transpose = D →
    (NonzeroOnSpecht D ↔ signedFillings D ≠ 0) := by
  sorry

end OMA.S_mo_193415

