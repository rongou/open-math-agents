import OMAReductions.R_oeis_a345257_R1
import Mathlib

/-! Selecting the first mixed block is measurable on the set where one exists. -/

open OMA.S_oeis_a345257 MeasureTheory Set

theorem OMA.solution : OMA.R_oeis_a345257_R1.H1 := by
  classical
  have digit (i w : ℕ) : Measurable (fun h : Hats => if h i then w else 0) :=
    (measurable_of_countable (fun b : Bool => if b then w else 0)).comp
      (measurable_pi_apply i)
  have code (j : ℕ) : Measurable (fun h : Hats => blockCode h j) :=
    ((digit (3 * j) 1).add (digit (3 * j + 1) 2)).add (digit (3 * j + 2) 4)
  have hmixed (j : ℕ) : MeasurableSet {h : Hats | mixedBlock h j} :=
    ((measurableSet_singleton 0).preimage (code j)).compl.inter
      ((measurableSet_singleton 7).preimage (code j)).compl
  let E : Set Hats := {h | ∃ j, mixedBlock h j}
  have hE : MeasurableSet E := by
    have heq : E = ⋃ j, {h : Hats | mixedBlock h j} := by ext h; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion hmixed
  have hval (j : ℕ) :
      Measurable (fun h : E => 3 * j + positionInBlock (blockCode h.val j)) :=
    (measurable_of_countable (fun q : ℕ => 3 * j + positionInBlock q)).comp
      ((code j).comp measurable_subtype_coe)
  have htest (j : ℕ) : MeasurableSet {h : E | mixedBlock h.val j} :=
    (hmixed j).preimage measurable_subtype_coe
  have hfirst :
      Measurable (fun h : E =>
        3 * Nat.find h.property + positionInBlock (blockCode h.val (Nat.find h.property))) :=
    Measurable.find hval htest Subtype.property
  exact hfirst.dite measurable_const hE
