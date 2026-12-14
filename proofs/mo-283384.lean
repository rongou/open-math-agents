import OMAStatements.S_mo_283384
import Mathlib

open OMA.S_mo_283384

private abbrev C := ZMod 2
private abbrev D := ZMod 4

private def incl : C →+ D where
  toFun x := (2 * x.val : ℕ)
  map_zero' := by decide
  map_add' := by decide

private def proj : D →+ C where
  toFun x := (x.val : C)
  map_zero' := by decide
  map_add' := by decide

private theorem cyclicExt : Extension C D C := by
  refine ⟨incl, proj, ?_, ?_, ?_⟩ <;> decide

private theorem prodExt : Extension C (C × C) C := by
  refine ⟨AddMonoidHom.inl C C, AddMonoidHom.snd C C, ?_, ?_, ?_⟩ <;> decide

private instance hFin (G : Type) [AddGroup G] [Fintype G] [DecidableEq G] :
    Fintype (H1Trivial G C) := by unfold H1Trivial; infer_instance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283384.main) := by
  intro h
  obtain ⟨e⟩ := h C C D (C × C) cyclicExt prodExt C
  have h₁ : Fintype.card (H1Trivial D C) = 2 := by decide
  have h₂ : Fintype.card (H1Trivial (C × C) C) = 4 := by decide
  have := Fintype.card_congr e
  omega