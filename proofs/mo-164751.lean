import OMAStatements.S_mo_164751
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  refine ⟨Measure.fst_compProd ν κ, ?_⟩
  have key := condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ) (Prod.fst : Y × X → Y)
    (Y := (Prod.snd : Y × X → X)) measurable_snd.aemeasurable κ
  have hid : μ.map (fun x : Y × X => (Prod.fst x, Prod.snd x)) = μ := Measure.map_id
  rw [hid] at key
  constructor
  · intro h
    have hfst : μ.fst = ν := by rw [← h]; exact Measure.fst_compProd ν κ
    refine ⟨hfst, ?_⟩
    have h2 : μ.map Prod.fst = ν := hfst
    rw [h2] at key
    exact key.mpr h.symm
  · rintro ⟨hfst, hc⟩
    have h2 : μ.map Prod.fst = ν := hfst
    rw [h2] at key
    exact (key.mp hc).symm
