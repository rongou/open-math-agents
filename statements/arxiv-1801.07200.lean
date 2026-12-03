import Mathlib

/-!
# Tableau residues and affine walls

Nicolás Libedinsky and David Plaza, *Blob algebra approach to modular
representation theory*, Lemma 4.2.
https://arxiv.org/abs/1801.07200

A one-column standard multitableau is encoded by the component of each
entry. A prefix gives the column heights of the corresponding path vertex.
That vertex lies on a wall of type i,j exactly when the two addable boxes
have equal residue. The coordinate difference is independent of the
representative modulo the diagonal in the affine space.
-/

namespace OMA.S_arxiv_1801_07200

/-- Each occurrence of a component adds one box below the preceding ones. -/
def height {n l : ℕ} (tableau : Fin n → Fin l) (k : ℕ) (i : Fin l) : ℤ :=
  ((List.ofFn tableau).take k).count i

/-- The addable box is in row one more than the current height. -/
def addableResidue {l : ℕ} (e : ℕ) (charge : Fin l → ℤ)
    (columnHeight : Fin l → ℤ) (i : Fin l) : ZMod e :=
  Int.cast (charge i - columnHeight i)

/-- Equation (4.1), evaluated on the integral representative of a vertex. -/
def onWall {l : ℕ} (e : ℕ) (charge columnHeight : Fin l → ℤ)
    (i j : Fin l) (m : ℤ) : Prop :=
  columnHeight i - columnHeight j = charge i - charge j + m * e

/-- Increasing integer representatives of an adjacency-free multicharge. -/
def ValidCharge {l : ℕ} (e : ℕ) (charge : Fin l → ℤ) : Prop :=
  StrictMono charge ∧ (∀ i, 0 ≤ charge i ∧ charge i < e) ∧
    ∀ i j, i ≠ j →
      let difference : ZMod e := Int.cast (charge i - charge j)
      difference ≠ 0 ∧ difference ≠ 1 ∧ difference ≠ -1

theorem main :
    ∀ {n l e : ℕ} (_ : 0 < n) (_ : 0 < l) (_ : 0 < e)
      (charge : Fin l → ℤ) (_ : ValidCharge e charge) (tableau : Fin n → Fin l)
      (k : ℕ) (_ : k ≤ n) (i j : Fin l) (_ : i < j),
      (∃ m : ℤ, onWall e charge (height tableau k) i j m) ↔
        addableResidue e charge (height tableau k) i =
          addableResidue e charge (height tableau k) j := by
  sorry

end OMA.S_arxiv_1801_07200
