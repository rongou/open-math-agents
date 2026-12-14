-- Adapted from lefttosolve2/open-math-agents#60020 (Apache-2.0); modified.
import OMAStatements.S_oeis_a046057

open OMA.S_oeis_a046057

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046057.main) := by
  intro h
  obtain ⟨m, _, hm⟩ := h 2 (by decide)
  have singleton : Subsingleton (Quot (IsoRel m)) := by
    constructor
    intro x y
    induction x using Quot.inductionOn with
    | _ G =>
      induction y using Quot.inductionOn with
      | _ H => exact Quot.sound ⟨MulEquiv.refl (Fin m)⟩
  have bound : gnu m ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr singleton
  omega
