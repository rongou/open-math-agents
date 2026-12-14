import OMAReductions.R_oeis_a284027_R1

-- Credit: @thehalvo

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R1

namespace Rule782Core

private def q0 (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private theorem q1 (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = q0 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

private theorem q2 (c e w n s : Bool) :
    q0 (q0 c e w n s) e w n s = q0 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

private theorem q3 (c : Bool) : q0 c false false false false = c := by
  cases c <;> rfl

private theorem q4 (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [q1, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), q3]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [q1 (t + 1), he, hw, hn, hs, q1 t i j, q2]

private theorem q5 (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [q1]
    change q0 (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
q5 and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def q6 (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def q7 (t : ℕ) : Bool := decide (t % 2 = 1)

private def q8 (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, q0 p.c11 p.c21 p.c10 p.c21 p.c10,
     q0 p.c20 false p.c10 p.c21 p.c21, p.c21,
     q0 p.c22 p.c32 p.c21 p.c32 p.c21,
     q0 p.c31 c41 p.c21 p.c32 false, p.c32,
     q0 p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨q0 p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     q0 p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     q0 p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

private theorem q9 (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    q6 (t + 1) =
      q8 (q7 t) (q6 t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [q6, q8, q7, h, decide_true, if_true]
    rw [q4 t 1 0 (by omega), q1 t 1 1, q1 t 2 0, q4 t 2 1 (by omega),
      q1 t 2 2, q1 t 3 1, q4 t 3 2 (by omega), q1 t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [q6, q8, q7, h, decide_false, Bool.false_eq_true, if_false]
    rw [q1 t 1 0, q4 t 1 1 (by omega), q4 t 2 0 (by omega), q1 t 2 1,
      q4 t 2 2 (by omega), q4 t 3 1 (by omega), q1 t 3 2, q4 t 3 3 (by omega)]
    norm_num only at *
    simp only [q5, h1m]

private def q10 (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The q12
checks every exterior input and every transition, including the return from
odd to even time. -/
private def q11 (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (q10 p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem q12 :
    ∀ odd a b c d e f g h : Bool, q11 odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, q11 (!odd) (q8 odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

private theorem q13 (odd : Bool) (p : Patch) (hp : q11 odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, q11 (!odd) (q8 odd p x y z) = true := by
  cases p
  exact q12 _ _ _ _ _ _ _ _ _ hp

private def q14 (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

private theorem q15 (t : ℕ) (ht : 22 ≤ t) (hm : q14 t) (h2 : cell 782 t 2 0 = false) :
    q14 (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

private theorem q16 : q11 (q7 22) (q6 22) = true := by
  unfold q6
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

private theorem q17 (t : ℕ) (ht : 22 ≤ t) :
    q11 (q7 t) (q6 t) = true ∧ q14 t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨q16, mid_base⟩
  | succ t ht ih =>
    have hc := q13 (q7 t) (q6 t) ih.1
    have flip : q7 (t + 1) = !(q7 t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [q7, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [q7, h, hn]
    refine ⟨?_, q15 t ht ih.2 hc.1⟩
    rw [flip, q9 t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

theorem OMA.solution : OMA.R_oeis_a284027_R1.H1 := by
  intro t ht
  exact ⟨Rule782Core.q5 t,
    (Rule782Core.q13 _ _ (Rule782Core.q17 t ht).1).1⟩

