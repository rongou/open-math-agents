import OMAStatements.S_mo_383375
import Mathlib.Analysis.Analytic.Constructions

open OMA.S_mo_383375

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383375.main) := by
  intro hliouville
  let f : ℝ → ℝ := fun x => (1 + x ^ 2)⁻¹
  have han : AnalyticOnNhd ℝ f Set.univ := by
    have hden : AnalyticOnNhd ℝ (fun x : ℝ => 1 + x ^ 2) Set.univ :=
      analyticOnNhd_const.add (analyticOnNhd_id.pow 2)
    exact hden.inv fun x _ => by positivity
  have hbdd : ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M := by
    refine ⟨1, fun x => ?_⟩
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hge : 1 ≤ 1 + x ^ 2 := by nlinarith
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_le_one_of_one_le₀ hge
  obtain ⟨c, hc⟩ := hliouville f han hbdd
  have h0 : f 0 = c := hc 0
  have h1 : f 1 = c := hc 1
  have hneq : f 0 ≠ f 1 := by
    dsimp only [f]
    norm_num
  exact hneq (h0.trans h1.symm)
