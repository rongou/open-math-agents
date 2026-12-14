import OMAStatements.S_mo_58227

/- Crux: For every Ω : Set Space, T : ℝ, and f : SpaceTime → Space, if
ContDiff ℝ ⊤ f and tsupport f ⊆ cylinder Ω T, then f = 0.
The pinned differentiability index is the analytic index. The support condition
makes f vanish near the point with zero spatial coordinate and time -1. -/

open OMA.S_mo_58227 MeasureTheory Set Filter
open scoped Topology

private theorem forcing_zero (Ω : Set Space) (T : ℝ) (f : SpaceTime → Space)
    (hf : ContDiff ℝ ⊤ f) (hs : tsupport f ⊆ cylinder Ω T) : f = 0 := by
  let z₀ : SpaceTime := (0, -1)
  have hopen : IsOpen {z : SpaceTime | z.2 < 0} :=
    isOpen_lt continuous_snd continuous_const
  have hneg : ∀ᶠ z : SpaceTime in 𝓝 z₀, z.2 < 0 := hopen.mem_nhds (by
    change (-1 : ℝ) < 0
    norm_num)
  have hlocal : f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hneg] with z hz
    by_contra hn
    have hzQ := hs (subset_tsupport f hn)
    exact (not_lt_of_ge hz.le) hzQ.2.1
  have han : AnalyticOnNhd ℝ f (univ : Set SpaceTime) := hf.analyticOnNhd
  have he := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z₀) hlocal
  exact funext fun z => he (mem_univ z)

theorem OMA.solution : type_of% @OMA.S_mo_58227.main := by
  intro Ω _ _ T _ r s r₁ s₁ p _ _ _ _ _ _ _ _ a b f _ _ hf
  have hzero := forcing_zero Ω T f hf.1 hf.2.2
  subst f
  let v : LpVelocity Ω T p :=
    { u := 0
      dt := 0
      dx := 0
      dxx := 0
      u_mem := MemLp.zero
      dt_mem := MemLp.zero
      dx_mem := fun _ => MemLp.zero
      dxx_mem := fun _ _ => MemLp.zero
      weak_dt := fun _ => by simp [HasWeakDerivative]
      weak_dx := fun _ _ => by simp [HasWeakDerivative]
      weak_dxx := fun _ _ _ => by simp [HasWeakDerivative] }
  refine ⟨v, 0, 0, ?_⟩
  refine ⟨integrableOn_zero.locallyIntegrableOn, integrableOn_zero.locallyIntegrableOn,
    fun _ => by simp [HasWeakDerivative], ?_⟩
  exact Filter.Eventually.of_forall fun z => by simp [v]
