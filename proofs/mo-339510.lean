import OMAStatements.S_mo_339510
import Mathlib.Dynamics.Ergodic.Function

theorem OMA.solution : type_of% @OMA.S_mo_339510.main := by
  intro X _ μ φ f hE hf hinv
  have hf1 : f ∘ φ 1 = f := funext fun x => hinv 1 x
  obtain ⟨c, hc⟩ := hE.toPreErgodic.ae_eq_const_of_ae_eq_comp hf hf1
  exact ⟨c, hc⟩
