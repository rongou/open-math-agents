-- Upstream: statements/mo-331332.lean (declaration OMA.S_mo_331332.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_331332
import Mathlib

open OMA.S_mo_331332

theorem OMA.solution : type_of% @OMA.S_mo_331332.main := by
  intro R _ p hp hcomm
  have he : (1 - p) * (1 - p) = 1 - p := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hp]; abel
  have hec : ∀ r : R, (1 - p) * r = r * (1 - p) := fun r => by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hcomm r]
  refine ⟨he, hec, ?_⟩
  letI : Ring (Corner R (1 - p)) := cornerRing (1 - p) he hec
  have hq : ∀ a : R, (1 - p) * (p * a) = 0 := fun a => by
    rw [← mul_assoc]
    simp only [sub_mul, one_mul, hp, sub_self, zero_mul]
  have hw : ∀ a b : R, (∃ r : R, a - b = p * r) → (1 - p) * a = (1 - p) * b := by
    rintro a b ⟨r, hr⟩
    have : a = b + p * r := by rw [← hr]; abel
    rw [this, mul_add, hq, add_zero]
  refine ⟨{ toFun := Quotient.lift (s := (idealCon p hcomm).toSetoid)
              (fun x => (⟨(1 - p) * x, by rw [← mul_assoc, he]⟩ : Corner R (1 - p)))
              (fun a b h => Subtype.ext (hw a b h))
            invFun := fun y => ((y.1 : R) : (idealCon p hcomm).Quotient)
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            map_add' := ?_ }⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      refine Quotient.sound ?_
      exact ⟨-a, by
        show (1 - p) * a - a = p * -a
        rw [sub_mul, one_mul, mul_neg]; abel⟩
  · intro y
    exact Subtype.ext y.2
  · intro x y
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      refine Subtype.ext ?_
      show (1 - p) * (a * b) = ((1 - p) * a) * ((1 - p) * b)
      rw [mul_assoc, ← mul_assoc a, ← hec a, ← mul_assoc, ← mul_assoc, ← mul_assoc (1 - p) (1 - p) a, he]
  · intro x y
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      exact Subtype.ext (mul_add _ _ _)
