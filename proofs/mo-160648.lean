import OMAStatements.S_mo_160648

open OMA.S_mo_160648
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_160648.main := by
  intro Ω m μ α p X W hX hC hW mX mW mY hY hBer
  let C : Ω → ℝ := fun ω => normalCDF (α * X ω)
  let B : Bool → ℝ := fun b => if b then 1 else 0
  let Y : Ω → ℝ := fun ω => X ω - C ω + B (W ω)
  change Measurable Y at mY
  change Measure.map Y μ = Measure.map X μ at hY
  change Integrable C μ at hC
  change Integrable (fun ω => B (W ω)) μ at hW
  change (∫ ω, C ω ∂μ) = (p : ℝ)
  have hstat : (∫ ω, Y ω ∂μ) = ∫ ω, X ω ∂μ := by
    calc
      (∫ ω, Y ω ∂μ) = ∫ y : ℝ, y ∂Measure.map Y μ :=
        (integral_map mY.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, y ∂Measure.map X μ := by rw [hY]
      _ = ∫ ω, X ω ∂μ :=
        integral_map mX.aemeasurable measurable_id.aestronglyMeasurable
  have mB : Measurable B := measurable_of_countable B
  have hmean : (∫ ω, B (W ω) ∂μ) = (p : ℝ) := by
    calc
      (∫ ω, B (W ω) ∂μ) = ∫ b, B b ∂Measure.map W μ :=
        (integral_map mW.aemeasurable mB.aestronglyMeasurable).symm
      _ = ∫ b, B b ∂bernoulliMeasure true false p := by rw [hBer]
      _ = (p : ℝ) := by simp [integral_bernoulliMeasure, B]
  change (∫ ω, X ω - C ω + B (W ω) ∂μ) = _ at hstat
  have hXC : Integrable (fun ω => X ω - C ω) μ := hX.sub hC
  rw [integral_add hXC hW, integral_sub hX hC, hmean] at hstat
  linarith
