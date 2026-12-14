import OMAStatements.S_mo_470825
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_470825.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨fun x g hg => ?_, fun H => ?_⟩
  · rw [ZMod.pow_card] at hg
    rw [hg, one_mul]
  · set f : (ZMod p)[X] := X ^ p - 1 with hf
    have hroot : (AdjoinRoot.root f) ^ p = 1 := by
      have h0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
      rw [hf, map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero] at h0
      exact h0
    have := H (AdjoinRoot.root f) hroot
    rw [map_one, mul_one, ← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk f),
      AdjoinRoot.mk_eq_mk] at this
    have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := X_sub_C_ne_zero 1
    have hdeg := natDegree_le_of_dvd this hne
    have h1 : f.natDegree = p := by
      rw [hf, ← C_1, natDegree_X_pow_sub_C]
    have h2 : (X - 1 : (ZMod p)[X]).natDegree = 1 := by
      rw [← C_1, natDegree_X_sub_C]
    rw [h1, h2] at hdeg
    have := hp.two_le
    omega
