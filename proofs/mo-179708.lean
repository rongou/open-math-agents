import OMAStatements.S_mo_179708

open scoped NNReal ENNReal in
open OMA.S_mo_179708 MeasureTheory ProbabilityTheory in
lemma oma_unfold_stock_eq {Ω : Type*} (s : ℝ) (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    OMA.S_mo_179708.stock s Z t ω = (s * Real.exp (Z t ω - (t : ℝ) / 2)) :=
  rfl

section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open OMA.S_mo_179708
lemma shifted_cutoff {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (s θ k β α : ℝ) (hs : 0 < s) (hθ : 0 < θ) (hk : 0 < k) (hb : α < β) (T : ℝ≥0) (hT : 0 < T) : ∃ c : ℝ, {ω | Z T ω < c} ⊆ {ω | shifted s θ k β α Z T ω < 0} := by
  let A := (β - α) / θ * (T : ℝ)
  let B := k / θ * s
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨Real.log (A/B) + (T:ℝ)/2, ?_⟩
  intro ω hω
  change Z T ω < _ at hω
  have hh : Real.exp (Z T ω - (T:ℝ)/2) < A/B := (Real.exp_lt_exp.mpr (by linarith : Z T ω - (T:ℝ)/2 < Real.log (A/B))).trans_eq (Real.exp_log (div_pos hA hB))
  have hh' := (lt_div_iff₀ hB).mp hh
  change k / θ * (s * _) - A < 0
  dsimp [B] at hh'
  linarith only [show k / θ * (s * Real.exp (Z T ω - (T:ℝ)/2)) < A by linarith only [hh']]
end

section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open OMA.S_mo_179708
lemma shifted_neg_measure_zero_of_ae_stock {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (s θ θhat β α a : ℝ) (Z W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ha : 0 < a)
    (hEq : shifted s θ θhat β α Z T =ᵐ[Q] stock a W T) :
    Q {ω | shifted s θ θhat β α Z T ω < 0} = 0 := by
  have hae : ∀ᵐ ω ∂Q, ¬ (shifted s θ θhat β α Z T ω < 0) := by
    filter_upwards [hEq] with ω hω
    intro hneg
    have hpos : 0 < stock a W T ω := by
      rw [oma_unfold_stock_eq]
      positivity
    linarith
  have hz := (MeasureTheory.ae_iff.mp hae)
  simpa only [not_not] using hz
end

open MeasureTheory ProbabilityTheory

theorem core_bridge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : NNReal → Ω → ℝ) (hZ : IsBrownianReal Z P) (T : NNReal) (hT : 0 < T) (c : ℝ) : 0 < P {ω | Z T ω < c} := by
  rw [(hZ.toIsPreBrownianReal.hasLaw_eval T).measure_eq (p := fun x => x < c) measurableSet_Iio]
  rw [gaussianReal_of_var_ne_zero 0 hT.ne']
  have hac : (volume : Measure ℝ) ≪ volume.withDensity (gaussianPDF 0 T) := withDensity_absolutelyContinuous' (by fun_prop) (Filter.Eventually.of_forall fun x => (gaussianPDF_pos 0 hT.ne' x).ne')
  apply pos_iff_ne_zero.mpr
  intro h
  have hz := hac h
  have hv : (volume : Measure ℝ) {x | x < c} ≠ 0 := by
    rw [show {x : ℝ | x < c} = Set.Iio c by rfl, Real.volume_Iio]
    exact ENNReal.top_ne_zero
  exact hv hz

open MeasureTheory ProbabilityTheory OMA.S_mo_179708

theorem OMA.solution : type_of% @OMA.S_mo_179708.main := by
  intro Ω _ P Q _ _ Z hZ s θ k β α hs hθ hk _ hb T hT _ hac _
  obtain ⟨c, hc⟩ := shifted_cutoff Z s θ k β α hs hθ hk hb T hT
  have hp := lt_of_lt_of_le (core_bridge P Z hZ T hT c) (measure_mono hc)
  have hq : 0 < Q {ω | shifted s θ k β α Z T ω < 0} := pos_iff_ne_zero.mpr (fun h => hp.ne' (hac h))
  refine ⟨hq, ?_⟩
  rintro ⟨a, W, ha, _, he⟩
  exact hq.ne' (shifted_neg_measure_zero_of_ae_stock Q s θ k β α a Z W T ha (he T le_rfl))
