import OMAStatements.S_mo_426245
import Mathlib

open OMA.S_mo_426245 in
set_option maxHeartbeats 4000000 in
theorem OMA.c1_426245 : ∀ x y z : A, o x y z = o x z y := by decide +kernel

open OMA.S_mo_426245 in
set_option maxHeartbeats 4000000 in
theorem OMA.c2_426245 : ∀ x y z : A, o x y z = o y z x := by decide +kernel

open OMA.S_mo_426245 in
set_option maxHeartbeats 4000000 in
theorem OMA.c3_426245 : ∀ x y z : A, o (o x y z) y z = x := by decide +kernel

open OMA.S_mo_426245 in
set_option maxHeartbeats 40000000 in
theorem OMA.c4_426245 : ∀ x y z w : A, o (o x y z) (o x y w) y = o (o x y z) (o x z w) z := by
  decide +kernel

open OMA.S_mo_426245 in
set_option maxHeartbeats 4000000 in
theorem OMA.c5_426245 :
    (let d' := o a b d
     let e' := o a b e
     let c' := o e e' c
     let c'' := o d d' c'
     let h := o a c c''
     Distinct3 a b d ∧ Distinct3 a b e ∧ Distinct3 e e' c ∧ Distinct3 d d' c' ∧
       Distinct3 a c c'' ∧ Distinct3 a b h ∧ o a b h ≠ a) := by
  simp only [Distinct3]
  and_intros
  all_goals decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_426245.main :=
  ⟨OMA.c1_426245, OMA.c2_426245, OMA.c3_426245, OMA.c4_426245, OMA.c5_426245⟩
