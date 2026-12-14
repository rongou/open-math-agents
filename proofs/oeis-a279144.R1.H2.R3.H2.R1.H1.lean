import OMAReductions.R_oeis_a279144_R1_H2_R3_H2_R1
import Mathlib

-- Step oeis-a279144.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a279144.R1.H2.R3.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a279144


namespace OMA.AuxStep
open OMA.S_oeis_a279144

def cert_rule137 (c e w n s : Bool) : Bool :=
  if c then decide ((e.toNat + w.toNat + n.toNat + s.toNat) % 2 = 1)
  else !(e || w || n || s)

lemma cert_rule137_eq (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      cert_rule137 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cert_cell_succ (t : ℕ) (i j : ℤ) :
    cell 137 (t + 1) i j =
      cert_rule137 (cell 137 t i j) (cell 137 t (i + 1) j) (cell 137 t (i - 1) j)
        (cell 137 t i (j + 1)) (cell 137 t i (j - 1)) := by
  exact cert_rule137_eq _ _ _ _ _

lemma cert_negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma cert_negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cert_cell_neg_i (t : ℕ) (i j : ℤ) : cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [cert_negLeft i, cert_negRight i, ih i j, ih (i - 1) j, ih (i + 1) j,
        ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cert_cell_neg_j (t : ℕ) (i j : ℤ) : cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [cert_negLeft j, cert_negRight j, ih i j, ih (i + 1) j, ih (i - 1) j,
        ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cert_cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 137 t i j = cell 137 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cert_cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cert_cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cert_cell_neg_i, cert_cell_neg_j]

lemma cert_cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 137 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cert_cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hmod with hm | hm
    · have hm1 : (t + 1) % 2 = 1 := by omega
      simp [hm, hm1, cert_rule137]
    · have hm1 : (t + 1) % 2 ≠ 1 := by omega
      simp [hm, hm1, cert_rule137]

def rows : ℕ → List ℕ
  | 0 => [1]
  | 1 => [0, 0]
  | 2 => [5, 0, 1]
  | 3 => [0, 2, 0, 0]
  | 4 => [21, 0, 1, 0, 1]
  | 5 => [0, 10, 12, 6, 0, 0]
  | 6 => [85, 8, 17, 2, 5, 0, 1]
  | 7 => [0, 34, 4, 8, 0, 2, 0, 0]
  | 8 => [349, 8, 17, 3, 5, 0, 1, 0, 1]
  | 9 => [20, 170, 197, 106, 49, 26, 12, 6, 0, 0]
  | 10 => [1345, 128, 272, 0, 4, 0, 1, 2, 5, 0, 1]
  | 11 => [28, 558, 71, 235, 241, 122, 60, 24, 0, 2, 0, 0]
  | 12 => [5589, 128, 337, 0, 261, 0, 5, 3, 21, 0, 1, 0, 1]
  | 13 => [320, 2730, 3076, 1706, 112, 250, 241, 106, 1, 10, 12, 6, 0, 0]
  | 14 => [21525, 2048, 4433, 544, 1285, 8, 260, 0, 84, 8, 17, 2, 5, 0, 1]
  | 15 => [448, 8874, 1028, 2186, 80, 738, 113, 171, 1, 34, 4, 8, 0, 2, 0, 0]
  | 16 => [89429, 2176, 4433, 544, 1349, 136, 277, 34, 85, 8, 17, 3, 5, 0, 1, 0, 1]
  | 17 => [5120, 43562, 50180, 26762, 12304, 6690, 3136, 1672, 768, 418, 197, 106, 49, 26, 12, 6, 0, 0]

  | _ => []

def cert_gridVal (t i j : ℕ) : Bool :=
  if t < i + j then decide (t % 2 = 1) else ((rows t)[j]!).testBit i

def cert_stepGridVal (t i j : ℕ) : Bool :=
  cert_rule137
    (cert_gridVal t i j)
    (cert_gridVal t (i + 1) j)
    (cert_gridVal t (if i = 0 then 1 else i - 1) j)
    (cert_gridVal t i (j + 1))
    (cert_gridVal t i (if j = 0 then 1 else j - 1))


def valid (t : ℕ) : Prop :=
  ∀ i j : Fin 18, i.val + j.val ≤ t + 1 →
    cert_stepGridVal t i.val j.val = cert_gridVal (t+1) i.val j.val

lemma check0 : valid 0 := by unfold valid; decide
lemma check1 : valid 1 := by unfold valid; decide
lemma check2 : valid 2 := by unfold valid; decide
lemma check3 : valid 3 := by unfold valid; decide
lemma check4 : valid 4 := by unfold valid; decide
lemma check5 : valid 5 := by unfold valid; decide
lemma check6 : valid 6 := by unfold valid; decide
lemma check7 : valid 7 := by unfold valid; decide
lemma check8 : valid 8 := by unfold valid; decide
lemma check9 : valid 9 := by unfold valid; decide
lemma check10 : valid 10 := by unfold valid; decide
lemma check11 : valid 11 := by unfold valid; decide
lemma check12 : valid 12 := by unfold valid; decide
lemma check13 : valid 13 := by unfold valid; decide
lemma check14 : valid 14 := by unfold valid; decide
lemma check15 : valid 15 := by unfold valid; decide
lemma check16 : valid 16 := by unfold valid; decide

lemma allValid (t : ℕ) (ht : t < 17) : valid t := by
  interval_cases t
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
lemma cert_natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cert_cell_eq_gridVal (t : ℕ) (ht : t ≤ 17) (i j : ℤ) :
    cell 137 t i j = cert_gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cert_cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cert_cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [cert_gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cert_cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cert_cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [cert_gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      rw [cert_cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hx1 : ((x : ℤ) + 1).natAbs = x + 1 := by omega
      have hy1 : ((y : ℤ) + 1).natAbs = y + 1 := by omega
      simp only [Int.natAbs_natCast, hx1, hy1, cert_natAbs_sub_one]
      exact allValid t ht ⟨x, by omega⟩ ⟨y, by omega⟩ hle

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R3_H2_R1.H1 := by
  intro t lo hi hp
  rw [OMA.AuxStep.cert_cell_eq_gridVal t hi]
  rcases show t = 14 ∨ t = 17 by omega with rfl | rfl <;> decide
