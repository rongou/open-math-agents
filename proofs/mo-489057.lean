import OMAStatements.S_mo_489057

open OMA.S_mo_489057 MeasureTheory
open scoped Pointwise ENNReal

namespace OMA

lemma mo489057_norm (x : Ambient 1) : l1Norm x = ‖x‖ := by
  rw [l1Norm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

lemma mo489057_mean : sphereMean 1 = 1 := by
  let μ := (volume : Measure (Ambient 1)).toSphere
  change (∫ x : Metric.sphere (0 : Ambient 1) 1, l1Norm x.1 ∂((μ Set.univ)⁻¹ • μ)) = 1
  have hf : (fun x : Metric.sphere (0 : Ambient 1) 1 => l1Norm x.1) = fun _ => 1 := by
    funext x
    rw [mo489057_norm]
    exact mem_sphere_zero_iff_norm.mp x.property
  have h0 : μ Set.univ ≠ 0 := by
    intro h
    exact (Measure.toSphere_ne_zero (volume : Measure (Ambient 1))) (Measure.measure_univ_eq_zero.mp h)
  have ht : μ Set.univ ≠ ⊤ := (measure_lt_top μ _).ne
  rw [hf, integral_const, Measure.real, Measure.smul_apply, smul_eq_mul]
  change ((μ Set.univ)⁻¹ * μ Set.univ).toReal * 1 = 1
  rw [ENNReal.inv_mul_cancel h0 ht, ENNReal.toReal_one, mul_one]

lemma mo489057_approx (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (E : Submodule ℝ (Ambient 1)) :
    approximatelyEuclidean ε E := by
  have hb : l1Ball 1 = Metric.closedBall (0 : Ambient 1) 1 := by
    ext x
    simp [l1Ball, mo489057_norm, Metric.mem_closedBall, dist_zero_right]
  unfold approximatelyEuclidean
  dsimp only
  rw [mo489057_mean, one_smul, hb]
  constructor
  · rintro _ ⟨x, ⟨hx, hE⟩, rfl⟩
    refine ⟨?_, E.smul_mem _ hE⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hε')]
    nlinarith [norm_nonneg x, mul_nonneg hε.le (norm_nonneg x)]
  · rintro x ⟨hx, hE⟩
    have ha : 0 < 1 + ε := by linarith
    refine ⟨(1 + ε)⁻¹ • x, ⟨?_, E.smul_mem _ hE⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]
      exact (div_le_iff₀ ha).mpr (by linarith)
    · change (1 + ε) • ((1 + ε)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

lemma mo489057_entry (U : Orthogonal 1) :
    (U : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (U : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).mp U.property
  have he := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
  simpa [Matrix.mul_apply, Fin.sum_univ_one] using he

lemma mo489057_finite : Finite (Orthogonal 1) := by
  classical
  let a (U : Orthogonal 1) : ℝ := (U : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  have ha (U : Orthogonal 1) : a U = 1 ∨ a U = -1 := by
    have h := mo489057_entry U
    change a U * a U = 1 at h
    have he : (a U - 1) * (a U + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h | h
    · left; linarith
    · right; linarith
  let f (U : Orthogonal 1) : Bool := if a U = 1 then true else false
  apply Finite.of_injective f
  intro U V huv
  have hs : a U = a V := by
    rcases ha U with hU | hU <;> rcases ha V with hV | hV
    all_goals first | solve | rw [hU, hV] | norm_num [f, hU, hV] at huv
  apply Subtype.ext
  ext i j
  rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
  exact hs

lemma mo489057_half (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) : hasHalfProbability 1 1 ε := by
  unfold hasHalfProbability
  letI : MeasurableSpace (Orthogonal 1) := borel (Orthogonal 1)
  letI : BorelSpace (Orthogonal 1) := ⟨rfl⟩
  letI : Finite (Orthogonal 1) := mo489057_finite
  letI : CompactSpace (Orthogonal 1) := inferInstance
  letI : DiscreteTopology (Orthogonal 1) := inferInstance
  letI : IsTopologicalGroup (Orthogonal 1) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let μ := Measure.haarMeasure (G := Orthogonal 1) ⊤
  have hμ : μ Set.univ = 1 := Measure.haarMeasure_self
  refine ⟨μ, inferInstance, ⟨hμ⟩, ?_⟩
  have hs : {U : Orthogonal 1 | approximatelyEuclidean ε (columnSpan 1 U)} = Set.univ := by
    exact Set.eq_univ_of_forall fun U => mo489057_approx ε hε hε' (columnSpan 1 U)
  rw [hs, hμ]
  norm_num

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489057.main) := by
  rintro ⟨C, hC, h⟩
  let ε : ℝ := 1 / (C + 1)
  have hp : 0 < C + 1 := by linarith
  have hε : 0 < ε := div_pos zero_lt_one hp
  have hε' : ε < 1 := (div_lt_one hp).mpr (by linarith)
  have ht : C * ε < 1 := by
    dsimp [ε]
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one hp).mpr (by linarith)
  have hh := h 1 (by norm_num) ε hε hε' 1 le_rfl le_rfl (OMA.mo489057_half ε hε hε')
  norm_num at hh
  nlinarith [mul_lt_mul_of_pos_right ht hε]
