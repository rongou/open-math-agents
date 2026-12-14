import OMAStatements.S_mo_487112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487112.main := by
  intro p hp hgt h
  apply Nat.sInf_le
  refine ⟨by omega, h.trans ?_⟩
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := ho
  rw [show 2 * ((p - 1) / 2) = p - 1 by omega]
  haveI : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  exact (ZMod.wilsons_lemma p).symm
