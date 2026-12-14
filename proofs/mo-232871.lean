import OMAStatements.S_mo_232871
import Mathlib

/-!
The shear is (p.1+p.1-p.2, p.1) by definition, so additivity and the diagonal
property follow by `abel`. For the two forbidden shapes, evaluate at (0,0) to
get f 0 = 0, then at (u,0) to derive u+u = 0, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  have hs : ∀ p : G × G, OMA.S_mo_232871.shear G p = (p.1+p.1-p.2, p.1) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;> simp only [hs, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    abel
  · intro x
    rw [hs, add_sub_cancel_right]
  all_goals
    intro f h
    have h0 := congrFun h (0, 0)
    have h1 := congrFun h (u, 0)
    simp only [hs, add_zero, sub_zero, Prod.mk.injEq] at h0 h1
    apply hu
  · rw [h1.2, ← h0.1, add_zero]
  · rw [h1.1, ← h0.1]
