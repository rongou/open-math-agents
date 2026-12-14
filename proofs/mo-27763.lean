import OMAStatements.S_mo_27763

open OMA.S_mo_27763

namespace OMA.P_mo_27763

theorem dispatch_eq (k : ℕ) : ∀ b : Bool, dispatch k b =
    (k / 2 + (if b then 0 else k % 2), k / 2 + (if b then k % 2 else 0),
      if k % 2 = 0 then b else !b) := by
  induction k with
  | zero => intro b; cases b <;> rfl
  | succ k ih =>
    intro b
    simp only [dispatch, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have e1 : (k + 1) / 2 = k / 2 := by omega
      have e2 : (k + 1) % 2 = 1 := by omega
      cases b <;> simp only [h, e1, e2] <;> simp
    · have e1 : (k + 1) / 2 = k / 2 + 1 := by omega
      have e2 : (k + 1) % 2 = 0 := by omega
      cases b <;> simp only [h, e1, e2] <;> simp

end OMA.P_mo_27763

theorem OMA.solution : type_of% @OMA.S_mo_27763.main := by
  intro fresh coin c d t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [routed, split, ih]
    generalize split fresh coin c d t = x
    rcases x with ⟨p, q⟩
    simp only [OMA.P_mo_27763.dispatch_eq]
