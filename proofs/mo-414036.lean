import OMAStatements.S_mo_414036

open Set Filter
open scoped Topology

namespace OMA.Mo414036

open OMA.S_mo_414036

private noncomputable def field (p : ℂ × ℂ) : ℂ × ℂ := (2 * p.1, -p.2)

private noncomputable def integral (p : ℂ × ℂ) : ℂ := p.1 * p.2 ^ 2

private theorem zero_mem_interval : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
private theorem one_mem_interval : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

private theorem locallyConstant_interval {A : Type*} (f : ℝ → A)
    (H : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0,
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball s δ, f t = f s) :
    f 0 = f 1 := by
  let S := Icc (0 : ℝ) 1
  let : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  have hl : IsLocallyConstant (fun s : S => f s.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    obtain ⟨δ, hδ, h⟩ := H s.val s.property
    have he : ∀ᶠ t : S in 𝓝 s, t.val ∈ Metric.ball s.val δ :=
      continuous_subtype_val.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)
    exact he.mono fun t ht => h t.val ⟨t.property, ht⟩
  exact hl.apply_eq_of_preconnectedSpace ⟨0, zero_mem_interval⟩ ⟨1, one_mem_interval⟩

private theorem integral_deriv {φ : ℂ → ℂ × ℂ} {v : ℂ × ℂ} {t : ℂ}
    (h : HasDerivAt φ v t) :
    HasDerivAt (fun z => integral (φ z))
      (v.1 * (φ t).2 ^ 2 + (φ t).1 * (2 * (φ t).2 * v.2)) t := by
  have h₁ : HasDerivAt (fun z => (φ z).1) v.1 t := by
    simpa using h.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun z => (φ z).2) v.2 t := by
    simpa using h.hasFDerivAt.snd.hasDerivAt
  refine (h₁.mul (h₂.pow 2)).congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

private theorem integral_constant_chart {φ : ℂ → ℂ × ℂ} {r : ℝ}
    (hr : 0 < r)
    (hφ : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt φ (field (φ z)) z)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) r) :
    integral (φ t) = integral (φ 0) := by
  have hzero (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
      HasDerivAt (fun w => integral (φ w)) 0 z := by
    convert integral_deriv (hφ z hz) using 1
    simp only [field]
    ring
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun z hz => (hzero z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hzero z hz).deriv) ht (Metric.mem_ball_self hr)

private theorem integral_eq_of_leaf {p q : ℂ × ℂ} (hq : q ∈ Leaf field p) :
    integral p = integral q := by
  obtain ⟨γ, hγ, h0, h1⟩ := hq
  rw [← h0, ← h1]
  apply locallyConstant_interval (fun s => integral (γ s))
  intro s hs
  obtain ⟨δ, hδ, r, hr, φ, τ, he, hφ, _, _, hloc⟩ := hγ.2.2 s hs
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨ht', he'⟩ := hloc t ht
  rw [he', ← he]
  exact integral_constant_chart hr hφ ht'

/-- Transport the germ of the conserved quantity along the lifted path. -/
private theorem integral_eq_of_holonomy {γ : ℝ → ℂ × ℂ}
    {σ : ℂ → ℂ × ℂ} {h : ℂ → ℂ} (hh : IsHolonomyMap field γ σ h) :
    (fun u => integral (σ u)) =ᶠ[𝓝 (0 : ℂ)] (fun u => integral (σ (h u))) := by
  obtain ⟨ρ, hρ, _, _, Γ, _, _, _, hend, hloc⟩ := hh
  have hconst : (fun u => integral (Γ (0, u))) =ᶠ[𝓝 (0 : ℂ)]
      (fun u => integral (Γ (1, u))) := by
    apply Filter.Germ.coe_eq.mp
    apply locallyConstant_interval (fun s =>
      (↑(fun u : ℂ => integral (Γ (s, u))) : Filter.Germ (𝓝 (0 : ℂ)) ℂ))
    intro s hs
    obtain ⟨δ, hδ, r, hr, ρ', hρ', _, Ψ, τ, η, _, _, hΨ, _, _, _, _, _, H⟩ := hloc s hs
    refine ⟨δ, hδ, fun t ht => Filter.Germ.coe_eq.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ'] with u hu
    obtain ⟨htτ, hη, htΓ⟩ := H t ht u hu
    obtain ⟨hsτ, _, hsΓ⟩ := H s ⟨hs, Metric.mem_ball_self hδ⟩ u hu
    rw [htΓ, hsΓ]
    exact (integral_constant_chart hr (fun z hz => hΨ z hz (η u) hη) htτ).trans
      (integral_constant_chart hr (fun z hz => hΨ z hz (η u) hη) hsτ).symm
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ, hconst] with u hu he
  simpa only [(hend u hu).1, (hend u hu).2] using he

private theorem holonomy_trivial {p : ℂ × ℂ} {γ : ℝ → ℂ × ℂ}
    {σ : ℂ → ℂ × ℂ} {h : ℂ → ℂ} (hp : p.2 ≠ 0)
    (hσ : IsTransversal field p σ) (hh : IsHolonomyMap field γ σ h) :
    (fun u => h u) =ᶠ[𝓝 (0 : ℂ)] (fun u => u) := by
  obtain ⟨r, hr, hdiff, hbase, hdet⟩ := hσ
  let f : ℂ → ℂ := fun u => integral (σ u)
  have hf : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    hdiff.fst.mul (hdiff.snd.pow 2)
  have han : AnalyticAt ℂ f 0 := hf.analyticAt (Metric.ball_mem_nhds _ hr)
  have hσd : HasDerivAt σ (deriv σ 0) 0 :=
    (hdiff.differentiableAt (Metric.ball_mem_nhds _ hr)).hasDerivAt
  have hd : deriv f 0 ≠ 0 := by
    change deriv (fun u => integral (σ u)) 0 ≠ 0
    rw [(integral_deriv hσd).deriv, hbase]
    convert mul_ne_zero (neg_ne_zero.mpr hp) hdet using 1
    simp only [field]
    ring
  have hstrict : HasStrictDerivAt f (deriv f 0) 0 := han.hasStrictDerivAt
  have hleft := hstrict.eventually_left_inverse hd
  have hc : Tendsto h (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    obtain ⟨ρ, hρ, hdiff', hh0, _⟩ := hh
    have hcont := hdiff'.continuousOn.continuousAt (Metric.ball_mem_nhds (0 : ℂ) hρ)
    simpa only [hh0] using hcont.tendsto
  have hleft' := hc.eventually hleft
  have he : f =ᶠ[𝓝 (0 : ℂ)] (fun u => f (h u)) := integral_eq_of_holonomy hh
  filter_upwards [hleft, hleft', he] with u hu hu' heu
  exact hu'.symm.trans ((congrArg _ heu.symm).trans hu)

private noncomputable def flow (p : ℂ × ℂ) (t : ℂ) : ℂ × ℂ :=
  (p.1 * Complex.exp (2 * t), p.2 * Complex.exp (-t))

private theorem flow_zero (p : ℂ × ℂ) : flow p 0 = p := by simp [flow]

private theorem flow_add (p : ℂ × ℂ) (s t : ℂ) : flow (flow p s) t = flow p (s + t) := by
  simp only [flow, mul_add, neg_add, Complex.exp_add, mul_assoc]

private theorem flow_deriv (p : ℂ × ℂ) (t : ℂ) :
    HasDerivAt (flow p) (field (flow p t)) t := by
  have h₁ := (((hasDerivAt_id t).const_mul (2 : ℂ)).cexp.const_mul p.1)
  have h₂ := ((hasDerivAt_id t).neg.cexp.const_mul p.2)
  refine (h₁.prodMk h₂).congr_deriv ?_
  apply Prod.ext
  · change p.1 * (Complex.exp (2 * t) * (2 * 1)) = 2 * (p.1 * Complex.exp (2 * t))
    ring
  · change p.2 * (Complex.exp (-t) * -1) = -(p.2 * Complex.exp (-t))
    ring

private theorem flow_regular {p : ℂ × ℂ} (hp : field p ≠ 0) (t : ℂ) :
    field (flow p t) ≠ 0 := by
  intro h
  have h₁ : 2 * (p.1 * Complex.exp (2 * t)) = 0 := congrArg Prod.fst h
  have h₂ : -(p.2 * Complex.exp (-t)) = 0 := congrArg Prod.snd h
  have hx : p.1 = 0 := by simpa [mul_eq_zero, Complex.exp_ne_zero] using h₁
  have hy : p.2 = 0 := by simpa [mul_eq_zero, Complex.exp_ne_zero] using h₂
  exact hp (by simp [field, hx, hy])

private theorem small {M N : Type*} [MetricSpace M] [MetricSpace N] {f : M → N}
    {p : M} {r : ℝ} (hf : ContinuousAt f p) (hr : 0 < r) :
    ∃ δ > 0, ∀ s ∈ Metric.ball p δ, f s ∈ Metric.ball (f p) r :=
  Metric.mem_nhds_iff.mp (hf (Metric.ball_mem_nhds _ hr))

private theorem time_shift (a : ℂ) (s : ℝ) :
    ∃ δ > 0, ∀ t ∈ Metric.ball s δ, a * ((t : ℂ) - s) ∈ Metric.ball (0 : ℂ) 1 := by
  have h := small (f := fun t : ℝ => a * ((t : ℂ) - s)) (p := s)
    (by fun_prop) zero_lt_one
  simpa using h

private theorem flow_path {p : ℂ × ℂ} (hp : field p ≠ 0) (a : ℂ) :
    IsLeafPath field (fun s : ℝ => flow p (a * (s : ℂ))) := by
  refine ⟨?_, fun t _ => flow_regular hp _, ?_⟩
  · unfold flow
    fun_prop
  intro s _
  obtain ⟨δ, hδ, hsmall⟩ := time_shift a s
  refine ⟨δ, hδ, 1, zero_lt_one, flow (flow p (a * (s : ℂ))),
    fun t => a * ((t : ℂ) - s), flow_zero _, fun t _ => flow_deriv _ t,
    ?_, by simp, fun t ht => ⟨hsmall t ht.2, ?_⟩⟩
  · fun_prop
  · rw [flow_add]
    apply congrArg (flow p)
    ring

private theorem axes_meet_real {p : ℂ × ℂ} (hp : field p ≠ 0) (hz : p.1 = 0 ∨ p.2 = 0) :
    ∃ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ Leaf field p := by
  rcases hz with hx | hy
  · have hy : p.2 ≠ 0 := fun h => hp (by simp [field, hx, h])
    refine ⟨0, 1, ⟨fun s : ℝ => flow p (Complex.log p.2 * (s : ℂ)),
      flow_path hp _, by simp [flow_zero], ?_⟩⟩
    simp [flow, hx, Complex.exp_neg, Complex.exp_log hy, hy]
  · have hx : p.1 ≠ 0 := fun h => hp (by simp [field, h, hy])
    refine ⟨1, 0, ⟨fun s : ℝ => flow p (-(Complex.log p.1) / 2 * (s : ℂ)),
      flow_path hp _, by simp [flow_zero], ?_⟩⟩
    have he : 2 * (-(Complex.log p.1) / 2) = -(Complex.log p.1) := by ring
    simp [flow, hy, he, Complex.exp_neg, Complex.exp_log hx, hx]

/-- One turn around the first axis changes the sign of the second coordinate. -/
private theorem has_cycle : IsComplexLimitCycle field (1, 0) := by
  let a : ℂ := (Real.pi : ℂ) * Complex.I
  have he : Complex.exp (2 * a) = 1 := by
    simpa only [a, mul_assoc] using Complex.exp_two_pi_mul_I
  have he' : Complex.exp (-a) = -1 := by
    simp [a, Complex.exp_neg, Complex.exp_pi_mul_I]
  let γ : ℝ → ℂ × ℂ := fun s => flow (1, 0) (a * (s : ℂ))
  let σ : ℂ → ℂ × ℂ := fun u => (1, u)
  have hreg : field (1, 0) ≠ 0 := by
    intro h
    have hh : (2 : ℂ) * 1 = 0 := congrArg Prod.fst h
    norm_num at hh
  have hγ : IsLeafPath field γ := flow_path hreg a
  have hγ0 : γ 0 = (1, 0) := by simp [γ, flow_zero]
  have hγ1 : γ 1 = (1, 0) := by simp [γ, flow, he]
  have σ_deriv : HasDerivAt σ (0, 1) 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).prodMk (hasDerivAt_id (0 : ℂ))
  refine ⟨hreg, (1, 0), ⟨γ, hγ, hγ0, hγ1⟩, γ, σ, fun u => -u, hγ, hγ0, hγ1,
    ⟨1, zero_lt_one, by dsimp [σ]; fun_prop, rfl, by rw [σ_deriv.deriv]; norm_num [field]⟩,
    ?_, ?_⟩
  · let Γ : ℝ × ℂ → ℂ × ℂ := fun v => flow (σ v.2) (a * (v.1 : ℂ))
    refine ⟨1, zero_lt_one, by fun_prop, neg_zero, Γ, ?_, ?_, fun s _ => rfl, ?_, ?_⟩
    · dsimp [Γ, σ, flow]
      fun_prop
    · intro s _ u _
      apply flow_regular
      intro h
      have hh : (2 : ℂ) * 1 = 0 := congrArg Prod.fst h
      norm_num at hh
    · intro u _
      constructor
      · simp [Γ, flow_zero]
      · simp [Γ, σ, flow, he, he']
    · intro s _
      obtain ⟨δ, hδ, ht⟩ := time_shift a s
      let η : ℂ → ℂ := fun u => u * Complex.exp (-(a * (s : ℂ)))
      have hη0 : η 0 = 0 := by simp [η]
      have hηc : Continuous η := by dsimp [η]; fun_prop
      obtain ⟨e, he0, hη⟩ := small hηc.continuousAt (p := (0 : ℂ)) zero_lt_one
      let c := Complex.exp (2 * (a * (s : ℂ)))
      let Ψ : ℂ × ℂ → ℂ × ℂ := fun v => flow (c, v.2) v.1
      let τ : ℝ × ℂ → ℂ := fun v => a * ((v.1 : ℂ) - s)
      have hΨw : HasDerivAt (fun w => Ψ (0, w)) (0, 1) 0 := by
        simpa only [Ψ, flow_zero, id_eq] using
          (hasDerivAt_const (0 : ℂ) c).prodMk (hasDerivAt_id (0 : ℂ))
      refine ⟨δ, hδ, 1, zero_lt_one, min e 1, lt_min he0 zero_lt_one, min_le_right _ _,
        Ψ, τ, η, ?_, ?_, fun t _ w _ => flow_deriv (c, w) t, ?_,
        ?_, hηc.continuousOn, by simp [τ], hη0, ?_⟩
      · dsimp [Ψ, flow]
        fun_prop
      · simp [Ψ, γ, flow, c]
      · rw [(flow_deriv (c, 0) 0).deriv, hΨw.deriv, flow_zero]
        simp [field, c, Complex.exp_ne_zero]
      · dsimp [τ]
        fun_prop
      · intro t ht' u hu
        refine ⟨ht t ht'.2, ?_, ?_⟩
        · rw [← hη0]
          exact hη u (Metric.ball_subset_ball (min_le_left _ _) hu)
        · have heq : (c, η u) = flow (σ u) (a * (s : ℂ)) := by
            simp [c, η, flow, σ]
          change flow (σ u) (a * (t : ℂ)) = flow (c, η u) (a * ((t : ℂ) - s))
          rw [heq, flow_add]
          congr 1
          ring
  · intro ε hε
    let u : ℂ := (ε / 2 : ℝ)
    have hu : u ≠ 0 := by
      dsimp [u]
      exact_mod_cast (ne_of_gt (half_pos hε))
    refine ⟨u, ?_, ?_⟩
    · simp [u, Metric.mem_ball, dist_zero_right, abs_of_pos hε]
      linarith
    · intro heq
      apply hu
      linear_combination -(heq / 2)

private theorem polynomials :
    ∃ P Q : MvPolynomial (Fin 2) ℝ, IsRelPrime P Q ∧ evalVec P Q = field := by
  let X : Fin 2 → MvPolynomial (Fin 2) ℝ := MvPolynomial.X
  refine ⟨MvPolynomial.C 2 * X 0, MvPolynomial.C (-1) * X 1, ?_, ?_⟩
  · have h₂ : IsUnit (MvPolynomial.C (σ := Fin 2) (2 : ℝ)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map MvPolynomial.C
    have h₁ : IsUnit (MvPolynomial.C (σ := Fin 2) (-1 : ℝ)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0)).map MvPolynomial.C
    rw [isRelPrime_mul_unit_left_left h₂, isRelPrime_mul_unit_left_right h₁]
    exact (MvPolynomial.X_prime (R := ℝ) (i := (0 : Fin 2))).irreducible
      |>.isRelPrime_iff_not_dvd.mpr (by simp [X, MvPolynomial.X_dvd_X])
  · funext p
    simp [evalVec, field, X, MvPolynomial.eval₂_mul]


private theorem cycle_meets_real {p₀ : ℂ × ℂ} (hp₀ : IsComplexLimitCycle field p₀) :
    ∃ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ Leaf field p₀ := by
  obtain ⟨hreg, p, hp, γ, σ, h, _, _, _, hσ, hh, hn⟩ := hp₀
  have hy : p.2 = 0 := by
    by_contra hy
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (holonomy_trivial hy hσ hh)
    obtain ⟨u, hu, hne⟩ := hn ε hε
    exact hne (hball hu)
  have hf : integral p₀ = 0 := (integral_eq_of_leaf hp).trans (by simp [integral, hy])
  rcases mul_eq_zero.mp hf with hx | hy₀
  · exact axes_meet_real hreg (Or.inl hx)
  · exact axes_meet_real hreg (Or.inr (by simpa [pow_two, mul_eq_zero] using hy₀))

end OMA.Mo414036

open OMA.Mo414036

theorem OMA.solution : type_of% @OMA.S_mo_414036.main := by
  obtain ⟨P, Q, hpq, he⟩ := polynomials
  refine ⟨P, Q, hpq, ?_⟩
  rw [he]
  exact ⟨⟨(1, 0), has_cycle⟩, fun _ hp => cycle_meets_real hp⟩
