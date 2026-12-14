import OMAStatements.S_mo_434969
open MeasureTheory ProbabilityTheory Set ENNReal
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_434969.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ _ _ hμ hν c ψ φ hc hc0 hψ hψtop hφtop S hK hmass hrel
  classical
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨K,hK,rfl⟩ := hK
  let S := ⋃ n, K n
  have a : MeasurableSet S := MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have b : ∀ᵐ z ∂π, z ∈ S := by
    rw [ae_iff]; change π Sᶜ = 0; rw [measure_compl a (by finiteness), measure_univ, hmass]; simp
  let ρ := π.map Prod.swap
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have d : ρ.fst = ν := by
    change (π.map Prod.swap).map Prod.fst = ν
    rw [Measure.map_map measurable_fst measurable_swap]; exact hν
  let κ := ρ.condKernel
  have e : ∀ᵐ z ∂ρ, z.swap ∈ S := by
    apply (ae_map_iff measurable_swap.aemeasurable (a.preimage measurable_swap)).2
    simpa using b
  have f : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, (x,y) ∈ S := by
    rw [← d]; apply Measure.ae_ae_of_ae_compProd (p := fun z => z.swap ∈ S); rw [ρ.disintegrate κ]; exact e
  let g := fun (x : X) (y : Y) => ENNReal.ofReal (Real.exp (c (x,y) + (ψ x).toReal))
  have h : Measurable (Function.uncurry g) := by fun_prop
  let m := fun y => ∫⁻ x, g x y ∂κ y
  have i : Measurable m := h.lintegral_kernel_prod_left
  refine ⟨fun y => (Real.log (m y).toReal : ℝ), ?_, ?_⟩
  · exact (Real.measurable_log.comp i.ennreal_toReal).coe_real_ereal
  · filter_upwards [f] with y hy
    have j : m y = ENNReal.ofReal (Real.exp (φ y).toReal) := by
      change (∫⁻ x, g x y ∂κ y) = _
      calc
        _ = ∫⁻ _x : X, ENNReal.ofReal (Real.exp (φ y).toReal) ∂κ y := by
          apply lintegral_congr_ae
          filter_upwards [hy] with x hx
          have he := (hrel (x,y) hx).2.2
          change ENNReal.ofReal (Real.exp (c (x,y) + (ψ x).toReal)) = _
          rw [← he]; simp
        _ = _ := by simp
    obtain ⟨x,hx⟩ := hy.exists
    simp only [j, toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    exact EReal.coe_toReal (hφtop y) (hrel (x,y) hx).2.1

