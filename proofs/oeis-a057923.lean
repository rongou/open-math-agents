import OMAStatements.S_oeis_a057923

open OMA.S_oeis_a057923

lemma a (x y : ℕ) :
    y + Nat.ldiff x y = y ||| x ∧ Nat.ldiff x y ≤ x ∧
      y ||| Nat.ldiff x y = y ||| x := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp [Nat.ldiff]
  | bit a x j =>
    cases y using Nat.bitCasesOn with
    | bit b y =>
      obtain ⟨k, l, m⟩ := j y
      simp only [Nat.ldiff_bit, Nat.lor_bit]
      cases a <;> cases b <;> simp [Nat.bit] <;> omega

lemma b (y t : ℕ) : y ||| pick y t = y + pick y t := by
  obtain ⟨c, d, e⟩ := a (pick y t) y
  have f := Nat.find_spec (candidate y t)
  have g := Nat.find_min' (candidate y t) (e.symm ▸ f)
  unfold pick at *
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a057923.main := by
  intro n
  have h : (pair n).1 ||| (pair n).2 = (pair n).1 + (pair n).2 := by
    cases n with
    | zero => decide
    | succ n => exact b _ _
  have i := b (pair n).2 ((pair n).1 ||| (pair n).2)
  have f := Nat.find_spec (candidate (pair n).2 ((pair n).1 ||| (pair n).2))
  change (pair n).1 < pick (pair n).2 ((pair n).1 ||| (pair n).2)
  unfold pick at *
  omega

