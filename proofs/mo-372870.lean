import OMAStatements.S_mo_372870

open OMA.S_mo_372870

namespace OMA.P_mo_372870

open Filter Topology

theorem chart_zero {k : ℕ} (u : ℂ → Fin k → ℝ) (p : OpenPartialHomeomorph ℂ ℂ)
    (hpre : IsPreconnected p.source)
    (hharm : ∀ i, ∀ z ∈ p.source, InnerProductSpace.HarmonicAt (fun w => GraphMap p u w i) z)
    (y : ℂ) (hy : y ∈ p.target) (hu : u =ᶠ[𝓝 y] 0) :
    ∀ z ∈ p.target, u z = 0 := by
  intro z hz
  funext j
  have hg : AnalyticOnNhd ℝ (fun w => u (p w) j) p.source := by
    intro w hw
    have h := HarmonicAt.analyticAt (hharm (Fin.natAdd 2 j) w hw)
    have e : (fun w => GraphMap p u w (Fin.natAdd 2 j)) = (fun w => u (p w) j) := by
      funext w
      simp
    rw [e] at h
    exact h
  have hev : (fun w => u (p w) j) =ᶠ[𝓝 (p.symm y)] 0 := by
    have ht : Tendsto p (𝓝 (p.symm y)) (𝓝 y) := by
      have := (p.continuousAt (p.map_target hy)).tendsto
      rwa [p.right_inv hy] at this
    filter_upwards [ht.eventually hu] with w hw
    simp [hw]
  have := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre (p.map_target hy) hev
    (p.map_target hz)
  simpa [p.right_inv hz] using this

end OMA.P_mo_372870

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_372870.main := by
  intro k Ω U u hΩ hconn _ hmin hU hUne hUΩ hUz
  let S : Set ℂ := {x | u =ᶠ[𝓝 x] 0}
  let B : Set ℂ := {x | x ∈ Ω ∧ ¬ u =ᶠ[𝓝 x] 0}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hB : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨p, hxp, hpΩ, hpre, _, hharm⟩ := hmin x hx.1
    apply Filter.mem_of_superset (p.open_target.mem_nhds hxp)
    intro z hz
    refine ⟨hpΩ hz, fun hzu => hx.2 ?_⟩
    have h0 := OMA.P_mo_372870.chart_zero u p hpre hharm z hz hzu
    filter_upwards [p.open_target.mem_nhds hxp] with w hw
    exact h0 w hw
  have hdisj : Disjoint S B := by
    rw [Set.disjoint_left]
    intro x hxS hxB
    exact hxB.2 hxS
  have hcover : Ω ⊆ S ∪ B := by
    intro x hx
    by_cases h : u =ᶠ[𝓝 x] 0
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨x0, hx0⟩ := hUne
  have hne : (Ω ∩ S).Nonempty := by
    refine ⟨x0, hUΩ hx0, ?_⟩
    filter_upwards [hU.mem_nhds hx0] with w hw
    exact hUz hw
  have hsub := hconn.isPreconnected.subset_left_of_subset_union hS hB hdisj hcover hne
  intro x hx
  exact (hsub hx).self_of_nhds
