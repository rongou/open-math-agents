import OMAStatements.S_mo_303932

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace OMA.S_mo_303932

section
def lifetime (u : ℝ) := 2/u^2

def horizon (u v : ℝ) := max 1 (max (lifetime u) (lifetime v))

theorem field_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => field z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ => bump (z.1*z.2^2)) :=
    bump.contDiff.comp (by fun_prop)
  exact (contDiff_snd.mul h).prodMk (contDiff_fst.mul (contDiff_snd.mul h))

theorem particle_zero (t u : ℝ) (ht : 0 ≤ t) :
    field t u = 0 ↔ u = 0 ∨ 2 ≤ t*u^2 := by
  have eq : bump (t*u^2) = 0 ↔ 2 ≤ t*u^2 := by
    have hs := bump.support_eq
    have he : bump (t*u^2) ≠ 0 ↔ dist (t*u^2) 0 < 2 := by
      change t*u^2 ∈ Function.support bump ↔ _
      rw [hs];rfl
    simpa [Real.dist_eq,abs_of_nonneg ht] using not_congr he
  constructor
  · intro h
    have hh := congrArg Prod.fst h
    change u * bump (t*u^2) = 0 at hh
    exact (mul_eq_zero.mp hh).imp id eq.mp
  · rintro (rfl|h)
    · simp [field]
    · simp [field,eq.mpr h]

theorem traj_absorb {u v t : ℝ} (ht : 0 ≤ t) (hz : trajectory u v t = 0)
    (h : ℝ) (hh : 0 ≤ h) : trajectory u v (t+h) = 0 := by
  have one (x : ℝ) (hx : field t x = 0) : field (t+h) x = 0 := by
    apply (particle_zero _ _ (by linarith)).mpr
    rcases (particle_zero _ _ ht).mp hx with he|he
    · exact Or.inl he
    · exact Or.inr (he.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)))
  exact Prod.ext (one u (congrArg Prod.fst hz)) (one v (congrArg Prod.snd hz))

theorem traj_dead (u v t : ℝ) (ht : horizon u v ≤ t) : trajectory u v t = 0 := by
  have hp : 1 ≤ t := (le_max_left 1 _).trans ht
  have one (x : ℝ) (hl : lifetime x ≤ t) : field t x = 0 := by
    apply (particle_zero _ _ (by linarith)).mpr
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr ((div_le_iff₀ (sq_pos_of_ne_zero h)).mp hl)
  exact Prod.ext (one u ((le_max_left _ _).trans ((le_max_right _ _).trans ht)))
    (one v ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))

theorem derivative_at_zero (t : ℝ) : HasDerivAt (field t) (1,t) 0 := by
  have ht : Tendsto (fun u : ℝ => t*u^2) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun u : ℝ => t*u^2) by fun_prop).continuousAt (x:=0)
  have eq : field t =ᶠ[𝓝 0] (fun u : ℝ => (u,t*u)) := by
    filter_upwards [ht.eventually bump.eventuallyEq_one] with u hu
    change bump (t*u^2) = 1 at hu
    simp [field,hu]
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  simpa using (hasDerivAt_id (0:ℝ)).prodMk ((hasDerivAt_id (0:ℝ)).const_mul t)
end

section
theorem time_recovery (u v t : ℝ) (hz : trajectory u v t ≠ 0) :
    age (trajectory u v t) = t := by
  let x := u*bump (t*u^2)
  let y := v*bump (t*v^2)
  change (if x = 0 then t*y/y else t*x/x) = t
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro he;apply hz
      change ((x,t*x),(y,t*y)) = _
      simp [hx,he]
    simp [hx,hy]
  · simp [hx]

theorem evolve_zero (u v h : ℝ) : evolution u v h 0 = 0 := by simp [evolution,live]

theorem path_evolution (u v t h : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    evolution u v h (trajectory u v t) = trajectory u v (t+h) := by
  by_cases h0 : h = 0
  · simp [h0,evolution]
  by_cases hz : trajectory u v t = 0
  · rw [hz,evolve_zero,traj_absorb ht hz h hh]
  have e := time_recovery u v t hz
  have hl : live u v (trajectory u v t) := ⟨hz,by rwa [e],by rw [e]⟩
  simp [evolution,h0,hl,e]

theorem semigroup (u v s h : ℝ) (hs : 0 ≤ s) (hh : 0 ≤ h) (z : State) :
    evolution u v (s+h) z = evolution u v h (evolution u v s z) := by
  by_cases h0 : h = 0
  · simp [h0,evolution]
  by_cases s0 : s = 0
  · subst s
    rw [zero_add,show evolution u v 0 z = z by simp [evolution]]
  have non : s+h ≠ 0 := by intro he;apply s0;linarith
  by_cases hl : live u v z
  · have pos := hl.2.1
    rw [evolution,if_neg non,if_pos hl,show evolution u v s z = trajectory u v (age z+s) by simp [evolution,s0,hl]]
    rw [path_evolution u v (age z+s) h (by linarith) hh,add_assoc]
  · rw [show evolution u v (s+h) z = 0 by simp [evolution,non,hl],
      show evolution u v s z = 0 by simp [evolution,s0,hl],evolve_zero]

theorem trajectory_cont (u v : ℝ) : Continuous (trajectory u v) := by
  have f (x : ℝ) : Continuous (fun t => field t x) :=
    field_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact (f u).prodMk (f v)

theorem measurable_evolution (u v h : ℝ) : Measurable (evolution u v h) := by
  classical
  have ma : Measurable age := by
    apply Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const) <;> fun_prop
  have ml : MeasurableSet {z | live u v z} := by
    apply MeasurableSet.inter (measurableSet_singleton (0:State)).compl
    exact (measurableSet_le measurable_const ma).inter
      (measurableSet_eq_fun ((trajectory_cont u v).measurable.comp ma) measurable_id)
  by_cases hz : h = 0
  · subst h
    rw [show evolution u v 0 = id by funext z;simp [evolution]]
    exact measurable_id
  · change Measurable (fun z => if h = 0 then z else if live u v z then _ else _)
    simp only [if_neg hz]
    exact Measurable.ite ml ((trajectory_cont u v).measurable.comp (ma.add measurable_const)) measurable_const

theorem collapse (u v h : ℝ) (hh : horizon u v ≤ h) (z : State) : evolution u v h z = 0 := by
  have hp : 1 ≤ h := (le_max_left _ _).trans hh
  by_cases hl : live u v z
  · have ht := hl.2.1
    simp only [evolution,if_neg (by linarith : h ≠ 0),if_pos hl]
    apply traj_dead;linarith
  · simp [evolution,hl,show h ≠ 0 by linarith]

theorem unique_invariant (u v : ℝ) (μ : Measure State) [IsProbabilityMeasure μ] :
    Invariant u v μ ↔ μ = Measure.dirac 0 := by
  constructor
  · intro hi
    have h := hi (horizon u v) (le_trans zero_le_one (le_max_left _ _))
    rw [show evolution u v (horizon u v) = (fun _ => (0:State)) from funext (collapse _ _ _ le_rfl)] at h
    simpa using h.symm
  · rintro rfl h _
    rw [Measure.map_dirac' (measurable_evolution u v h),evolve_zero]
end

section
theorem pair_law (u v : ℝ) (F : State → ℝ) (hm : Measurable F) (C : ℝ) (hb : ∀ z, |F z| ≤ C) :
    Tendsto (average (fun t => F (trajectory u v t))) atTop (𝓝 (F 0)) := by
  let H := horizon u v
  let f := fun t => F (trajectory u v t)
  let A := (∫ t in (0:ℝ)..H, f t) - H*F 0
  have int (a b : ℝ) : IntervalIntegrable f volume a b := by
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.of_bound (measure_Ioc_lt_top) (hm.comp (trajectory_cont u v).measurable).aestronglyMeasurable C
    exact Eventually.of_forall (fun t => hb _)
  have ht : Tendsto (fun t : ℝ => A/t + F 0) atTop (𝓝 (F 0)) := by
    simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x:=A)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).add_const (F 0)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop H,eventually_gt_atTop (0:ℝ)] with T hT hp
  have eq : (∫ s in H..T, f s) = (T-H)*F 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => F 0) (fun s hs => ?_),intervalIntegral.integral_const]
    · rfl
    · change F (trajectory u v s) = F 0
      rw [traj_dead u v s ((uIcc_of_le hT ▸ hs).1)]
  change A/T + F 0 = (∫ s in (0:ℝ)..T, f s)/T
  rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 H) (int H T),eq]
  dsimp [A]
  field_simp
  ring

theorem test_cont : Continuous test := by unfold test;fun_prop

theorem test_bound (z : State) : |test z| ≤ 1 := by
  rw [test,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]; exact neg_nonpos.mpr (abs_nonneg _)

theorem escaped : Tendsto (average (fun t => test (differentiated t))) atTop (𝓝 0) := by
  have exp_limit : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (fun t : ℝ => (1-Real.exp (-t))/t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x:=(1:ℝ))).sub exp_limit).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  unfold average
  congr 1
  have he : (∫ s in (0:ℝ)..T, test (differentiated s)) = ∫ s in (0:ℝ)..T, Real.exp (-s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hp := (uIcc_of_le hT ▸ hs).1
    simp [test,differentiated,(derivative_at_zero s).deriv,abs_of_nonneg hp]
  rw [he,intervalIntegral.integral_comp_neg,integral_exp]
  simp

theorem no_law (μ : Measure State) [IsProbabilityMeasure μ] :
    ¬ Tendsto (average (fun t => test (differentiated t))) atTop (𝓝 (∫ z, test z ∂μ)) := by
  have hi : Integrable test μ :=
    Integrable.of_bound test_cont.measurable.aestronglyMeasurable 1 (Eventually.of_forall test_bound)
  have hp : 0 < ∫ z, test z ∂μ := integral_exp_pos hi
  intro h
  exact hp.ne (tendsto_nhds_unique escaped h)

theorem full : ContDiff ℝ ∞ (fun z : ℝ × ℝ => field z.1 z.2) ∧
    (∀ t : ℝ, HasDerivAt (field t) (1,t) 0) ∧
    (∀ u v : ℝ, (evolution u v 0 = id) ∧
      (∀ h : ℝ, Measurable (evolution u v h)) ∧
      (∀ s h : ℝ, 0 ≤ s → 0 ≤ h → ∀ z, evolution u v (s+h) z = evolution u v h (evolution u v s z)) ∧
      (∀ t h : ℝ, 0 ≤ t → 0 ≤ h → evolution u v h (trajectory u v t) = trajectory u v (t+h)) ∧
      (∀ μ : Measure State, IsProbabilityMeasure μ → (Invariant u v μ ↔ μ = Measure.dirac 0)) ∧
      (∀ F : State → ℝ, Measurable F → ∀ C : ℝ, (∀ z, |F z| ≤ C) →
        Tendsto (average (fun t => F (trajectory u v t))) atTop (𝓝 (F 0)))) ∧
    Continuous test ∧ (∀ z, |test z| ≤ 1) ∧
    (∀ μ : Measure State, IsProbabilityMeasure μ →
      ¬ Tendsto (average (fun t => test (differentiated t))) atTop (𝓝 (∫ z, test z ∂μ))) := by
  refine ⟨field_smooth,derivative_at_zero,?_,test_cont,test_bound,fun μ _ => no_law μ⟩
  intro u v
  exact ⟨by funext z;simp [evolution],measurable_evolution u v,semigroup u v,
    path_evolution u v,fun μ _ => unique_invariant u v μ,pair_law u v⟩
end

end OMA.S_mo_303932

theorem OMA.solution : type_of% @OMA.S_mo_303932.main := by
  exact OMA.S_mo_303932.full
