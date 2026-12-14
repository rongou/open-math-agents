import OMAStatements.S_mo_224759
import Mathlib
open MeasureTheory OMA.S_mo_224759

theorem OMA.solution : type_of% @OMA.S_mo_224759.main := by
  intro d s _ hs c hc P _ hI j
  dsimp only
  have hm : Measurable (block (d := d) s c) := by
    unfold block
    fun_prop
  have h1 : c * (∫ τ, τ j ∂Measure.map (block s c) P) = ((s : ℝ)^d)⁻¹ * ∑ u, ∫ σ, σ (site s j u) ∂P := by
    rw [integral_map (μ := P) hm.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
    unfold block
    rw [integral_const_mul, integral_finsetSum _ (fun u _ => hI (site s j u))]
    field_simp
  refine ⟨h1, ?_⟩
  intro hP x
  have he (y : Site d) : (∫ σ, σ y ∂P) = ∫ σ, σ x ∂P := by
    let t := y - x
    have ht : Measurable (fun (σ : Spins d) (z : Site d) => σ (z + t)) := measurable_pi_lambda _ fun z => measurable_pi_apply _
    have hh := integral_map (μ := P) ht.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
    rw [hP t] at hh
    simpa [t] using hh.symm
  rw [h1]
  simp_rw [he]
  simp [Fintype.card_fun, nsmul_eq_mul, ne_of_gt hs]
