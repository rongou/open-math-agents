import OMAStatements.S_mo_282719
import Mathlib

-- Problem: mo-282719
-- Upstream: https://mathoverflow.net/questions/282719
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Filter Topology


namespace OMA.Aux_mo_282719
open OMA.S_mo_282719
noncomputable section

private theorem fixed_all_of_nonzero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : G → E →L[ℂ] E} (hA : Irred A) {v : E} (hv : v ≠ 0)
    (hfix : ∀ g, A g v = v) : ∀ g w, A g w = w := by
  let W : Submodule ℂ E :=
    { carrier := {w | ∀ g, A g w = w}
      zero_mem' := fun g => map_zero (A g)
      add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g]
      smul_mem' := fun c {a} ha g => by rw [map_smul, ha g] }
  have hclosed : IsClosed (W : Set E) := by
    change IsClosed {w : E | ∀ g, A g w = w}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (A g).continuous continuous_id
  have hstable : ∀ g, ∀ w ∈ W, A g w ∈ W := by
    intro g w hw
    have hg : A g w = w := hw g
    rwa [hg]
  rcases hA.2 W hclosed hstable with hbot | htop
  · have hm : v ∈ W := hfix
    rw [hbot, Submodule.mem_bot] at hm
    exact (hv hm).elim
  · intro g w
    have hm : w ∈ W := by rw [htop]; exact Submodule.mem_top
    exact hm g

private def translate (t : ℝ) : G := ⟨(((1, 0), (0, 1)), (t, 0)), by norm_num⟩

private def halfPlane (x : X) : ℂ := if 0 ≤ x.1.1 / x.2 then 1 else 0

private def shifted (t : ℝ) : X → ℂ := halfPlane ∘ act (translate t)

private theorem shifted_apply (t : ℝ) (x : X) :
    shifted t x = if 0 ≤ (x.1.1 + t * x.2) / x.2 then 1 else 0 := by
  simp [shifted, halfPlane, act, translate]

private theorem shifted_measurable (t : ℝ) : Measurable (shifted t) := by
  have h : Measurable (fun x : X => (x.1.1 + t * x.2) / x.2) :=
    (measurable_fst.fst.add (measurable_const.mul measurable_snd)).div measurable_snd
  have heq : shifted t = Set.piecewise {x : X | 0 ≤ (x.1.1 + t * x.2) / x.2}
      (fun _ => (1 : ℂ)) (fun _ => 0) := funext (shifted_apply t)
  rw [heq]
  exact measurable_const.piecewise (measurableSet_le measurable_const h) measurable_const

private theorem shifted_projective (μ : Measure X) [IsFiniteMeasure μ] (t : ℝ) :
    ProjectiveL2 μ (shifted t) := by
  refine ⟨?_, MemLp.of_bound (shifted_measurable t).aestronglyMeasurable 1 ?_⟩
  · intro r hr x
    rw [shifted_apply, shifted_apply]
    change (if 0 ≤ (r * x.1.1 + t * (r * x.2)) / (r * x.2) then (1 : ℂ) else 0) = _
    have h : r * x.1.1 + t * (r * x.2) = r * (x.1.1 + t * x.2) := by ring
    rw [h, mul_div_mul_left _ _ hr]
  · exact Eventually.of_forall fun x => by rw [shifted_apply]; split <;> simp

private theorem halfPlane_projective (μ : Measure X) [IsFiniteMeasure μ] :
    ProjectiveL2 μ halfPlane := by
  have h : shifted 0 = halfPlane := by funext x; simp [shifted_apply, halfPlane]
  rw [← h]
  exact shifted_projective μ 0

private def tail (n : ℕ) : X → ℂ :=
  (fun _ => 1) - (shifted (n : ℝ) - shifted (-(n : ℝ)))

private theorem projective_sub {μ : Measure X} {f h : X → ℂ}
    (hf : ProjectiveL2 μ f) (hh : ProjectiveL2 μ h) : ProjectiveL2 μ (f - h) :=
  ⟨fun r hr x => by simp only [Pi.sub_apply, hf.1 r hr x, hh.1 r hr x], hf.2.sub hh.2⟩

private theorem tail_projective (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) :
    ProjectiveL2 μ (tail n) :=
  projective_sub ⟨fun _ _ _ => rfl, memLp_const _⟩
    (projective_sub (shifted_projective μ (n : ℝ)) (shifted_projective μ (-(n : ℝ))))

private theorem tail_tendsto (μ : Measure X) [IsFiniteMeasure μ]
    (hchart : ∀ᵐ x ∂μ, x.2 ≠ 0) :
    Tendsto (fun n => ∫ x, ‖tail n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖tail n x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hchart] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop |x.1.1 / x.2|)] with n hn
    have hpos : 0 ≤ (x.1.1 + (n : ℝ) * x.2) / x.2 := by
      rw [add_div, mul_div_cancel_right₀ _ hx]
      have h := neg_abs_le (x.1.1 / x.2)
      linarith
    have hneg : ¬ 0 ≤ (x.1.1 + -(n : ℝ) * x.2) / x.2 := by
      rw [add_div, mul_div_cancel_right₀ _ hx]
      have h := le_abs_self (x.1.1 / x.2)
      linarith
    simp only [tail, Pi.sub_apply, shifted_apply, if_pos hpos, if_neg hneg,
      sub_zero, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x => ‖tail n x‖ ^ 2) μ :=
    ((tail_projective μ n).2.aestronglyMeasurable.norm).pow 2
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖‖tail n x‖ ^ 2‖ ≤ (9 : ℝ) := by
    apply Eventually.of_forall
    intro x
    dsimp only [tail, Pi.sub_apply]
    rw [shifted_apply, shifted_apply]
    split <;> split <;> norm_num [show (1 : ℂ) - (0 - 1) = 2 by ring]
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun _ : X => (9 : ℝ)) hmeas
      (integrable_const _) hbound hlim

end
end OMA.Aux_mo_282719

open OMA.S_mo_282719 OMA.Aux_mo_282719 in
theorem OMA.solution : type_of% @OMA.S_mo_282719.main := by
  intro μ _ hμ hchart I _ ν V _ _ A T C hirred hbound hsub hact
  have hone : ProjectiveL2 μ (fun _ => 1) := ⟨fun _ _ _ => rfl, memLp_const _⟩
  have hzero : ProjectiveL2 μ (fun _ => 0) := ⟨fun _ _ _ => rfl, memLp_const _⟩
  have hfix (g : G) : ∀ᵐ i ∂ν, A i g (T (fun _ => 1) i) = T (fun _ => 1) i :=
    (hact g (fun _ => 1) hone hone).mono fun _ h => h.symm
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense G
  let : Countable s := hs.to_subtype
  have hfixDense : ∀ᵐ i ∂ν, ∀ g : s, A i g (T (fun _ => 1) i) = T (fun _ => 1) i :=
    ae_all_iff.mpr fun g => hfix g
  have htrivial : ∀ᵐ i ∂ν, T (fun _ => 1) i ≠ 0 → ∀ g w, A i g w = w := by
    filter_upwards [hirred, hfixDense] with i hi hdi
    intro hne
    apply fixed_all_of_nonzero hi hne
    have hc : IsClosed {g : G | A i g (T (fun _ => 1) i) = T (fun _ => 1) i} :=
      isClosed_eq (hi.1 _) continuous_const
    have hh := closure_minimal (s := s) (fun g hg => hdi ⟨g, hg⟩) hc
    rw [hd.closure_eq] at hh
    exact fun g => hh (Set.mem_univ g)
  have hle (n : ℕ) :
      (∫ i, ‖T (fun _ => 1) i‖ ^ 2 ∂ν) ≤ C * ∫ x, ‖tail n x‖ ^ 2 ∂μ := by
    have hp := shifted_projective μ (n : ℝ)
    have hm := shifted_projective μ (-(n : ℝ))
    have hdif : ProjectiveL2 μ (shifted (n : ℝ) - shifted (-(n : ℝ))) :=
      projective_sub hp hm
    refine le_trans (integral_mono_ae (hbound _ hone).1
      (hbound _ (tail_projective μ n)).1 ?_) (hbound _ (tail_projective μ n)).2
    filter_upwards [htrivial, hact (translate (n : ℝ)) halfPlane (halfPlane_projective μ) hp,
      hact (translate (-(n : ℝ))) halfPlane (halfPlane_projective μ) hm,
      hsub _ _ hp hm, hsub _ _ hone hdif] with i hi hip him hid hit
    by_cases hz : T (fun _ => 1) i = 0
    · simp [hz]
    · change T (shifted (n : ℝ)) i = _ at hip
      change T (shifted (-(n : ℝ))) i = _ at him
      rw [hi hz _ _] at hip him
      change T (tail n) i = _ at hit
      rw [hid, hip, him, sub_self, sub_zero] at hit
      rw [hit]
  have hlim : Tendsto (fun n => C * ∫ x, ‖tail n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tail_tendsto μ hchart)
  have hnonneg : 0 ≤ᵐ[ν] fun i => ‖T (fun _ => 1) i‖ ^ 2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hintegral : (∫ i, ‖T (fun _ => 1) i‖ ^ 2 ∂ν) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle)
      (integral_nonneg_of_ae hnonneg)
  have hvanish : ∀ᵐ i ∂ν, T (fun _ => 1) i = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg (hbound _ hone).1).mp
      hintegral] with i hi
    simpa using hi
  refine ⟨hvanish, ?_⟩
  rintro ⟨R, hR, hrec⟩
  have hz : ∀ᵐ i ∂ν, T (fun _ => 0) i = 0 := by
    filter_upwards [hsub _ _ hzero hzero] with i hi
    simpa [Pi.zero_def] using hi
  have hsection : ∀ᵐ i ∂ν, T (fun _ => 1) i = T (fun _ => 0) i := by
    filter_upwards [hvanish, hz] with i hi hzi
    exact hi.trans hzi.symm
  have heq : (fun _ : X => (1 : ℂ)) =ᵐ[μ] (fun _ => 0) :=
    (hrec _ hone).symm.trans ((hR _ _ hsection).trans (hrec _ hzero))
  have hempty : ∀ᵐ _ ∂μ, False := heq.mono fun _ hx => one_ne_zero hx
  exact hμ (by simpa using hempty)
