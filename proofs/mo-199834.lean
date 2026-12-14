import OMAStatements.S_mo_199834

open OMA.S_mo_199834
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_199834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  · intro r p hp
    change 0 < (p.1 + (r : ℂ)).im
    simpa using (show 0 < p.1.im from hp)
  · intro p
    simp [T]
  · intro r s p
    refine Prod.ext ?_ ?_ <;> simp [T, add_assoc, add_comm r s]
  · intro r p
    exact (hasFDerivAt_id (𝕜 := ℂ) p).add_const ((r : ℂ), 0)
  · intro v
    simp [omega, mul_comm]
  · exact fun v hv => Prod.ext (by simpa [omega] using hv (0, 1)) (by simpa [omega] using hv (1, 0))
  · intro v
    simp [omega]
  · refine ⟨(Complex.I, 0), rfl, fun u hu => by simp [omega, hu], fun ⟨r, hr⟩ => ?_⟩
    simpa using congrArg (fun v : V => v.1.im) hr
  · rintro ⟨A, hd, hreal⟩
    let p : U := ⟨(Complex.I, 0), by simp [U]⟩
    let f : ℂ → ℂ := fun t => (A t p).val.1
    let g : ℂ → ℂ := fun t => Complex.I + t
    have hcast : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto_nhdsWithin
          (t := {0}ᶜ) (by intro r hr; simpa using hr)
    have heq : f = g :=
      AnalyticOnNhd.eq_of_frequently_eq (fun z _ => (hd p).analyticAt z)
        (fun z _ => (differentiable_id.const_add _).analyticAt z) (hcast.frequently (Frequently.of_forall fun r => congrArg Prod.fst (hreal r p)))
    have hpos : 0 < (f (-Complex.I)).im := (A (-Complex.I) p).property
    simp [heq, g] at hpos
