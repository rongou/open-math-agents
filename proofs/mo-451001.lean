import OMAStatements.S_mo_451001

/-! Add a dummy coordinate none and take the hyperplane X none = 0. The homeomorphism uses
Option.rec so that simp can unfold it, and one simp call compares the two solution conditions. -/

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_451001.main := fun n F => by
  refine ⟨(·.elim 0 (rename some ∘ F)), X none,
    { toFun x := ⟨(·.rec 0 x), eval_X _⟩
      invFun y := y.1 ∘ some
      left_inv _ := rfl
      right_inv y := by ext (_|_) <;> simp [← y.2]
      continuous_toFun := by exact (continuous_pi <| Option.rec continuous_const continuous_apply).subtype_mk _
      continuous_invFun := continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val },
    X_ne_zero _, fun J γ => ⟨?_, by rw [Homeomorph.image_closure, Set.image_image]⟩⟩
  simp [OMA.S_mo_451001.solves, Option.forall, eval_rename, hasDerivWithinAt_const]
  rfl
