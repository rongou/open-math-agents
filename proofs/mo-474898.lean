import OMAStatements.S_mo_474898
import Mathlib

namespace OMA.W205

open OMA.S_mo_474898

universe v

theorem L0 {M : Type v} (A : PRAModel M) (a : M) :
    a = A.zero ∨ a = A.succ (A.pred a) := by
  have h := A.induction_qf
    (Formula.disj (Formula.equal (Term.var none) Term.zero)
      (Formula.equal (Term.var none) (Term.succ (Term.pred (Term.var none))))) ?_ ?_ a
  · simpa [Formula.holds, Term.eval] using h
  · simp [Formula.holds, Term.eval]
  · intro b _
    simp [Formula.holds, Term.eval, A.pred_succ]

theorem L1 {M : Type v} (A : PRAModel M) (y w : M) :
    A.add (A.succ y) w = A.succ (A.add y w) := by
  have h := A.induction_qf
    (Formula.equal (Term.add (Term.succ (Term.var (some y))) (Term.var none))
      (Term.succ (Term.add (Term.var (some y)) (Term.var none)))) ?_ ?_ w
  · simpa [Formula.holds, Term.eval] using h
  · simp [Formula.holds, Term.eval, A.add_zero]
  · intro b hb
    simp only [Formula.holds, Term.eval, Option.getD_some, Option.getD_none] at hb ⊢
    rw [A.add_succ, A.add_succ, hb]

theorem L2 {M : Type v} (A : PRAModel M) (w : M) : A.add A.zero w = w := by
  have h := A.induction_qf
    (Formula.equal (Term.add Term.zero (Term.var none)) (Term.var none)) ?_ ?_ w
  · simpa [Formula.holds, Term.eval] using h
  · simp [Formula.holds, Term.eval, A.add_zero]
  · intro b hb
    simp only [Formula.holds, Term.eval, Option.getD_some, Option.getD_none] at hb ⊢
    rw [A.add_succ, hb]

theorem LR {M : Type v} (A : PRAModel M) (a y : M) :
    A.sub a y = A.zero ∨ a = A.add y (A.sub a y) := by
  have h := A.induction_qf
    (Formula.disj (Formula.equal (Term.sub (Term.var (some a)) (Term.var none)) Term.zero)
      (Formula.equal (Term.var (some a))
        (Term.add (Term.var none) (Term.sub (Term.var (some a)) (Term.var none))))) ?_ ?_ y
  · simpa [Formula.holds, Term.eval] using h
  · simp only [Formula.holds, Term.eval, Option.getD_some, Option.getD_none]
    rw [A.sub_zero, L2]
    exact Or.inr rfl
  · intro b hb
    simp only [Formula.holds, Term.eval, Option.getD_some, Option.getD_none] at hb ⊢
    rw [A.sub_succ]
    rcases hb with hb | hb
    · left; rw [hb, A.pred_zero]
    · rcases L0 A (A.sub a b) with hs | hs
      · left; rw [hs, A.pred_zero]
      · right
        rw [L1, ← A.add_succ, ← hs]
        exact hb

theorem P2 {M : Type v} (A : PRAModel M) (x y : M)
    (h : A.sub (A.succ x) y = A.succ A.zero) : x = y := by
  rcases LR A (A.succ x) y with h1 | h1
  · rw [h] at h1; exact absurd h1 (A.succ_ne_zero _)
  · rw [h, A.add_succ, A.add_zero] at h1
    exact A.succ_inj h1

theorem sign_eq_zero {M : Type v} (A : PRAModel M) (c : M) (h : A.sign c = A.zero) :
    c = A.zero := by
  rcases L0 A c with hc | hc
  · exact hc
  · rw [hc, A.sign_succ] at h; exact absurd h (A.succ_ne_zero _)

end OMA.W205

open OMA.S_mo_474898 in
theorem OMA.solution : type_of% @OMA.S_mo_474898.main := by
  intro M A
  refine ⟨?_, fun x y h => OMA.W205.P2 A x y h, ?_⟩
  · intro x y h
    unfold PRAModel.lessTerm at h ⊢
    have h1 := OMA.W205.sign_eq_zero A _ h
    rw [A.sub_succ] at h1
    rcases OMA.W205.L0 A (A.sub (A.succ x) y) with hs | hs
    · left; rw [hs, A.sign_zero]
    · right
      rw [h1] at hs
      exact OMA.W205.P2 A x y hs
  · intro a h
    rcases OMA.W205.L0 A a with ha | ha
    · rw [ha, A.pred_zero] at h
      exact absurd h.symm (A.succ_ne_zero _)
    · rw [ha, h]
