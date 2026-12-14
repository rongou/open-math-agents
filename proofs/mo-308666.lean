import OMAStatements.S_mo_308666

/- For every g : ℝ → ℝ and L : ℝ≥0 with LipschitzWith L g, every x : ℝ
with 0 < x, every t : ℝ, and every n : ℕ, the individual expectations
E[1_{T_(n+1) ≤ t} (g(x_(n+1)) - g(x_n))] and
E[max(0, min(t, T_(n+1)) - T_n) * JumpOperator density g x_n]
are equal.
The expectation on both sides is under the law of independent draws
(e_i,u_i) with e_i unit exponential and u_i of law fractionLaw. The
recursions are x_0 = x, T_0 = 0, x_(i+1) = x_i (1-u_i), and
T_(i+1) = T_i + x_i e_i. The finite-step invariant is
0 < x_n ≤ x / 2^n and T_n < T_(n+1). -/

namespace OMA.ExitCounterexample

open S_mo_308666 MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

abbrev Wait := Ioi (0 : ℝ)
abbrev Fraction := Ioo (1 / 2 : ℝ) (3 / 4)
abbrev Draw := Wait × Fraction
abbrev Noise := ℕ → Draw

def state (x : ℝ) (ω : Noise) : ℕ → ℝ
  | 0 => x
  | n + 1 => state x ω n * (1 - (ω n).2.val)

def arrival (x : ℝ) (ω : Noise) : ℕ → ℝ
  | 0 => 0
  | n + 1 => arrival x ω n + state x ω n * (ω n).1.val

lemma state_pos (x : ℝ) (ω : Noise) (hx : 0 < x) (n : ℕ) : 0 < state x ω n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h := (ω n).2.property.2
    exact mul_pos ih (by linarith [show (ω n).2.val < 3 / 4 from h])

lemma state_antitone (x : ℝ) (ω : Noise) (hx : 0 < x) : Antitone (state x ω) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : 1 / 2 < (ω n).2.val := (ω n).2.property.1
  simp only [state]
  exact mul_le_of_le_one_right (state_pos x ω hx n).le (by linarith)

lemma state_bound (x : ℝ) (ω : Noise) (hx : 0 < x) (n : ℕ) :
    state x ω n ≤ x * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    have h : 1 / 2 < (ω n).2.val := (ω n).2.property.1
    rw [state, pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith) (state_pos x ω hx n).le).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

lemma arrival_strictMono (x : ℝ) (ω : Noise) (hx : 0 < x) :
    StrictMono (arrival x ω) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [arrival]
  exact lt_add_of_pos_right _ (mul_pos (state_pos x ω hx n) (ω n).1.property)

lemma measurable_state (n : ℕ) : Measurable (fun p : ℝ × Noise => state p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    simp only [state]
    exact ih.mul (measurable_const.sub (measurable_subtype_coe.comp
      (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))))

lemma measurable_arrival (n : ℕ) :
    Measurable (fun p : ℝ × Noise => arrival p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [arrival]
    exact ih.add ((measurable_state n).mul (measurable_subtype_coe.comp
      (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))))

noncomputable def run (x : ℝ) (t : ℝ) (ω : Noise) : ℝ :=
  if x ≤ 0 then x else
    ∑' n, if arrival x ω n ≤ t ∧ t < arrival x ω (n + 1) then state x ω n else 0

lemma measurable_run : Measurable (fun p : ℝ × ℝ × Noise => run p.1 p.2.1 p.2.2) := by
  have mp : Measurable (fun p : ℝ × ℝ × Noise => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have mt : Measurable (fun p : ℝ × ℝ × Noise => p.2.1) :=
    measurable_fst.comp measurable_snd
  unfold run
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_fst ?_
  apply Measurable.tsum
  intro n
  exact Measurable.ite ((measurableSet_le ((measurable_arrival n).comp mp) mt).inter
    (measurableSet_lt mt ((measurable_arrival (n + 1)).comp mp)))
    ((measurable_state n).comp mp) measurable_const

lemma run_on_stage {x t : ℝ} {ω : Noise} (hx : 0 < x) (n : ℕ)
    (hn : arrival x ω n ≤ t ∧ t < arrival x ω (n + 1)) :
    run x t ω = state x ω n := by
  classical
  rw [run, if_neg hx.not_ge, tsum_eq_single n, if_pos hn]
  intro m hmn
  refine if_neg ?_
  intro hm
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (hm.2.trans_le
      ((arrival_strictMono x ω hx).monotone (Nat.succ_le_of_lt h))).not_ge hn.1
  · exact (hn.2.trans_le
      ((arrival_strictMono x ω hx).monotone (Nat.succ_le_of_lt h))).not_ge hm.1

lemma run_after {x t : ℝ} {ω : Noise} (hx : 0 < x)
    (ht : ∀ n, arrival x ω n ≤ t) : run x t ω = 0 := by
  rw [run, if_neg hx.not_ge]
  simp only [not_lt_of_ge (ht _), and_false, if_false, tsum_zero]

lemma stage_or_after {x t : ℝ} {ω : Noise} (ht : 0 ≤ t) :
    (∃ n, arrival x ω n ≤ t ∧ t < arrival x ω (n + 1)) ∨
      (∀ n, arrival x ω n ≤ t) := by
  classical
  by_cases h : ∃ n, t < arrival x ω n
  · left
    obtain ⟨n, hn⟩ : ∃ n, Nat.find h = n + 1 := by
      cases he : Nat.find h with
      | zero =>
        have hh := Nat.find_spec h
        rw [he, arrival] at hh
        exact (hh.not_ge ht).elim
      | succ n => exact ⟨n, rfl⟩
    refine ⟨n, not_lt.mp (Nat.find_min h ?_), ?_⟩
    · rw [hn]
      exact Nat.lt_succ_self _
    · rw [← hn]
      exact Nat.find_spec h
  · right
    intro n
    exact le_of_not_gt fun hn => h ⟨n, hn⟩

lemma run_zero (x : ℝ) (ω : Noise) : run x 0 ω = x := by
  by_cases hx : 0 < x
  · apply run_on_stage hx 0
    exact ⟨le_rfl, arrival_strictMono x ω hx (Nat.zero_lt_succ 0)⟩
  · exact if_pos (le_of_not_gt hx)

abbrev Sample := ℝ × Noise

noncomputable def path (t : ℝ≥0) (p : Sample) : ℝ := run p.1 t p.2

lemma measurable_path (t : ℝ≥0) : Measurable (path t) :=
  measurable_run.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

lemma run_antitone (x : ℝ) (ω : Noise) : Antitone (fun t : ℝ≥0 => run x t ω) := by
  intro s t hst
  change run x t ω ≤ run x s ω
  by_cases hx : 0 < x
  · rcases stage_or_after (x := x) (ω := ω) (NNReal.coe_nonneg s) with ⟨m, hm⟩ | hs
    · rw [run_on_stage hx m hm]
      rcases stage_or_after (x := x) (ω := ω) (NNReal.coe_nonneg t) with ⟨n, hn⟩ | ht
      · rw [run_on_stage hx n hn]
        apply state_antitone x ω hx
        apply le_of_not_gt
        intro hnm
        have hst' : (s : ℝ) ≤ t := hst
        exact (hn.2.trans_le ((arrival_strictMono x ω hx).monotone
          (Nat.succ_le_of_lt hnm))).not_ge (hm.1.trans hst')
      · rw [run_after hx ht]
        exact (state_pos x ω hx m).le
    · have ht (n : ℕ) : arrival x ω n ≤ t := (hs n).trans hst
      rw [run_after hx hs, run_after hx ht]
  · simp [run, le_of_not_gt hx]

lemma run_rightContinuous (x : ℝ) (ω : Noise) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => run x s ω) (Ici t) t := by
  by_cases hx : 0 < x
  · rcases stage_or_after (NNReal.coe_nonneg t) with ⟨n, hn⟩ | ht
    · have upper : ∀ᶠ s : ℝ≥0 in 𝓝[Ici t] t, (s : ℝ) < arrival x ω (n + 1) :=
        (continuous_subtype_val.continuousWithinAt.tendsto).eventually (Iio_mem_nhds hn.2)
      have lower : ∀ᶠ s : ℝ≥0 in 𝓝[Ici t] t, t ≤ s := self_mem_nhdsWithin
      have he : (fun s : ℝ≥0 => run x s ω) =ᶠ[𝓝[Ici t] t] fun _ => state x ω n := by
        filter_upwards [upper, lower] with s hs₁ hs₂
        exact run_on_stage hx n ⟨hn.1.trans hs₂, hs₁⟩
      exact (he.congr_continuousWithinAt_of_mem self_mem_Ici).2 continuousWithinAt_const
    · have he : EqOn (fun s : ℝ≥0 => run x s ω) (fun _ => (0 : ℝ)) (Ici t) :=
        fun _ hs => run_after hx (fun n => (ht n).trans hs)
      exact (continuousWithinAt_congr_of_mem he self_mem_Ici).2 continuousWithinAt_const
  · simpa only [run, if_pos (le_of_not_gt hx)] using
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => x) (Ici t) t)

lemma hits_zero {x : ℝ} {ω : Noise} (hx : 0 < x)
    (hb : BddAbove (range (arrival x ω))) :
    ∃ t : ℝ≥0, firstExitTime path (x, ω) = (t : ℝ≥0∞) ∧ path t (x, ω) = 0 := by
  let T := sSup (range (arrival x ω))
  have hT (n : ℕ) : arrival x ω n ≤ T := le_csSup hb (mem_range_self n)
  have hTp : 0 < T :=
    (arrival_strictMono x ω hx (Nat.zero_lt_succ 0)).trans_le (hT 1)
  refine ⟨⟨T, hTp.le⟩, ?_, run_after hx hT⟩
  unfold firstExitTime
  apply le_antisymm
  · apply sInf_le
    exact ⟨⟨T, hTp.le⟩, ⟨hTp, (run_after hx hT).le⟩, rfl⟩
  · apply le_sInf
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    apply ENNReal.coe_le_coe.mpr
    change T ≤ (s : ℝ)
    apply csSup_le (range_nonempty _)
    rintro _ ⟨n, rfl⟩
    rcases stage_or_after (NNReal.coe_nonneg s) with ⟨m, hm⟩ | ha
    · have hz : 0 < path s (x, ω) := by
        rw [path, run_on_stage hx m hm]
        exact state_pos x ω hx m
      exact (hz.not_ge hs').elim
    · exact ha n

def prepend {D : Type*} (a : D) (ω : ℕ → D) : ℕ → D
  | 0 => a
  | n + 1 => ω n

lemma measurable_prepend {D : Type*} [MeasurableSpace D] :
    Measurable (fun p : D × (ℕ → D) => prepend p.1 p.2) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

lemma state_prepend (x : ℝ) (a : Draw) (ω : Noise) (n : ℕ) :
    state x (prepend a ω) (n + 1) = state (x * (1 - a.2.val)) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state, prepend] at ih ⊢
    rw [ih]

lemma arrival_prepend (x : ℝ) (a : Draw) (ω : Noise) (n : ℕ) :
    arrival x (prepend a ω) (n + 1) =
      x * a.1.val + arrival (x * (1 - a.2.val)) ω n := by
  induction n with
  | zero => simp [arrival, state, prepend]
  | succ n ih =>
    simp only [arrival, state_prepend, prepend]
    change arrival x (prepend a ω) (n + 1) +
      state (x * (1 - a.2.val)) ω n * (ω n).1.val = _
    rw [ih, add_assoc]

lemma run_prepend_of_lt {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (a : Draw) (ω : Noise)
    (h : t < x * a.1.val) : run x t (prepend a ω) = x := by
  apply run_on_stage hx 0
  simpa [arrival, state, prepend] using And.intro ht h

lemma run_prepend_of_le {x t : ℝ} (hx : 0 < x) (a : Draw) (ω : Noise)
    (h : x * a.1.val ≤ t) :
    run x t (prepend a ω) = run (x * (1 - a.2.val)) (t - x * a.1.val) ω := by
  let y := x * (1 - a.2.val)
  have hy : 0 < y := by
    have hu : a.2.val < 3 / 4 := a.2.property.2
    exact mul_pos hx (by linarith)
  rcases stage_or_after (x := y) (ω := ω) (sub_nonneg.mpr h) with ⟨n, hn⟩ | ht
  · rw [run_on_stage hy n hn, ← state_prepend]
    apply run_on_stage hx (n + 1)
    rw [arrival_prepend, arrival_prepend]
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  · rw [run_after hy ht]
    apply run_after hx
    intro n
    cases n with
    | zero => exact (mul_nonneg hx.le a.1.property.le).trans h
    | succ n =>
      rw [arrival_prepend]
      linarith [ht n]

section Product

variable {D : Type*} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]

noncomputable def noiseLaw : Measure (ℕ → D) := Measure.infinitePi fun _ : ℕ => ρ

instance noiseLaw_probability : IsProbabilityMeasure (noiseLaw ρ) := by
  unfold noiseLaw
  infer_instance

lemma map_prepend :
    ((ρ.prod (noiseLaw ρ)).map (fun p => prepend p.1 p.2)) = noiseLaw ρ := by
  classical
  apply Measure.eq_infinitePi (fun _ : ℕ => ρ)
  intro s u hu
  let v : ℕ → Set D := fun n => if n ∈ s then u n else univ
  have hv (n : ℕ) : MeasurableSet (v n) := by
    by_cases h : n ∈ s <;> simp [v, h, hu]
  have hset : (↑s : Set ℕ).pi u = univ.pi v := by
    ext ω
    simp only [Set.mem_pi, mem_univ, forall_const]
    constructor
    · intro h n
      by_cases hn : n ∈ s
      · simpa only [v, if_pos hn] using h n hn
      · simp [v, hn]
    · intro h n hn
      change n ∈ s at hn
      simpa only [v, if_pos hn] using h n
  have hpre :
      (fun p : D × (ℕ → D) => prepend p.1 p.2) ⁻¹' (univ.pi v) =
        (v 0) ×ˢ (univ.pi (fun n => v (n + 1))) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_prod]
    exact ⟨fun h => ⟨h 0, fun n => h (n + 1)⟩, fun h n => by
      cases n with
      | zero => exact h.1
      | succ n => exact h.2 n⟩
  have hle (n : ℕ) : ρ (v n) ≤ 1 := prob_le_one
  have hprod : (∏' n : ℕ, ρ (v n)) = ρ (v 0) * ∏' n : ℕ, ρ (v (n + 1)) := by
    have h₁ := (ENNReal.multipliable_of_le_one hle).tendsto_prod_tprod_nat
    have h₂ := (ENNReal.multipliable_of_le_one fun n => hle (n + 1)).tendsto_prod_tprod_nat
    have h₃ := (ENNReal.continuous_const_mul
      ((hle 0).trans_lt ENNReal.one_lt_top).ne).continuousAt.tendsto.comp h₂
    apply tendsto_nhds_unique (h₁.comp (tendsto_add_atTop_nat 1))
    convert h₃ using 1
    funext n
    change (∏ i ∈ Finset.range (n + 1), ρ (v i)) = ρ (v 0) * ∏ i ∈ Finset.range n, ρ (v (i + 1))
    rw [Finset.prod_range_succ', mul_comm]
  have hmv : MeasurableSet (univ.pi v) :=
    MeasurableSet.pi (to_countable _) (fun n _ => hv n)
  calc
    _ = (ρ.prod (noiseLaw ρ)) ((v 0) ×ˢ (univ.pi (fun n => v (n + 1)))) := by
      rw [hset, Measure.map_apply measurable_prepend hmv, hpre]
    _ = ρ (v 0) * noiseLaw ρ (univ.pi (fun n => v (n + 1))) := Measure.prod_prod _ _
    _ = ρ (v 0) * ∏' n : ℕ, ρ (v (n + 1)) := congrArg (ρ (v 0) * ·)
      (Measure.infinitePi_pi_univ (fun _ : ℕ => ρ) (fun n => hv (n + 1)))
    _ = ∏' n : ℕ, ρ (v n) := hprod.symm
    _ = noiseLaw ρ (univ.pi v) := (Measure.infinitePi_pi_univ (fun _ : ℕ => ρ) hv).symm
    _ = ∏ i ∈ s, ρ (u i) := by
      rw [← hset]
      exact Measure.infinitePi_pi (fun _ : ℕ => ρ) (fun i _ => hu i)

lemma lintegral_prepend {f : (ℕ → D) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(noiseLaw ρ) = ∫⁻ a, ∫⁻ ω, f (prepend a ω) ∂(noiseLaw ρ) ∂ρ := by
  conv_lhs => rw [← map_prepend ρ, lintegral_map hf measurable_prepend]
  exact lintegral_prod _ (hf.comp measurable_prepend).aemeasurable

lemma integral_prepend {f : (ℕ → D) → ℝ} (hf : Measurable f)
    (hi : Integrable f (noiseLaw ρ)) :
    ∫ ω, f ω ∂(noiseLaw ρ) = ∫ a, ∫ ω, f (prepend a ω) ∂(noiseLaw ρ) ∂ρ := by
  have hint : Integrable f ((ρ.prod (noiseLaw ρ)).map (fun p => prepend p.1 p.2)) := by
    rwa [map_prepend]
  conv_lhs => rw [← map_prepend ρ, integral_map measurable_prepend.aemeasurable
    hf.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hf.aestronglyMeasurable
    measurable_prepend.aemeasurable).mp hint)

end Product

section Laws

variable (ρ : Measure Draw) [IsProbabilityMeasure ρ]

noncomputable def kernel (t : ℝ≥0) : Kernel ℝ ℝ := by
  refine ⟨fun x => (noiseLaw ρ).map (run x t), Measure.measurable_of_measurable_coe _ ?_⟩
  intro B hB
  have hm : Measurable (fun p : ℝ × Noise => run p.1 t p.2) :=
    measurable_run.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  convert measurable_measure_prodMk_left (ν := noiseLaw ρ) (hm hB) using 1
  funext x
  have hm' : Measurable (run x t) := hm.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm' hB]
  rfl

lemma kernel_apply_law (t : ℝ≥0) (x : ℝ) :
    kernel ρ t x = (noiseLaw ρ).map (run x t) := rfl

instance kernel_markov (t : ℝ≥0) : IsMarkovKernel (kernel ρ t) :=
  ⟨fun x => Measure.isProbabilityMeasure_map
    (measurable_run.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).aemeasurable⟩

noncomputable def startLaw (x : ℝ) : Measure Sample :=
  (noiseLaw ρ).map (fun ω => (x, ω))

instance startLaw_probability (x : ℝ) : IsProbabilityMeasure (startLaw ρ x) :=
  Measure.isProbabilityMeasure_map (measurable_const.prodMk measurable_id).aemeasurable

end Laws

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

lemma exp_tail (t : ℝ) (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  have hc : (expMeasure 1).real (Iic t) = 1 - Real.exp (-t) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, if_pos ht, one_mul]
  have he : expMeasure 1 (Iic t) ≤ 1 := prob_le_one
  have h := measure_compl (μ := expMeasure 1) (s := Iic t) measurableSet_Iic
    (ne_top_of_le_ne_top ENNReal.one_ne_top he)
  rw [compl_Iic, measure_univ] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sub_of_le he ENNReal.one_ne_top, ENNReal.toReal_one] at hr
  change (expMeasure 1).real (Ioi t) = 1 - (expMeasure 1).real (Iic t) at hr
  rw [hc, sub_sub_cancel] at hr
  rw [← hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

noncomputable def waitLaw : Measure Wait := (expMeasure 1).comap Subtype.val

lemma map_waitLaw : waitLaw.map Subtype.val = expMeasure 1 := by
  rw [waitLaw, map_comap_subtype_coe measurableSet_Ioi]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change expMeasure 1 (Ioi (0 : ℝ))ᶜ = 0
  rw [measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, exp_tail 0 le_rfl]
  simp

instance waitLaw_probability : IsProbabilityMeasure waitLaw where
  measure_univ := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) map_waitLaw
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
    exact h.trans (measure_univ (μ := expMeasure 1))

lemma wait_tail (s : ℝ) :
    waitLaw {e | s < e.val} = ENNReal.ofReal (Real.exp (-max 0 s)) := by
  by_cases hs : 0 ≤ s
  · have h := congrArg (fun μ : Measure ℝ => μ (Ioi s)) map_waitLaw
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioi, exp_tail s hs] at h
    rw [max_eq_right hs]
    change waitLaw (Subtype.val ⁻¹' Ioi s) = _
    exact h
  · rw [max_eq_left (le_of_not_ge hs), neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    have he : {e : Wait | s < e.val} = univ :=
      eq_univ_of_forall fun e => (lt_of_not_ge hs).trans e.property
    rw [he, measure_univ]

def shiftWait (s : ℝ) (hs : 0 ≤ s) (e : Wait) : Wait :=
  ⟨s + e.val, add_pos_of_nonneg_of_pos hs e.property⟩

lemma measurable_shiftWait (s : ℝ) (hs : 0 ≤ s) : Measurable (shiftWait s hs) :=
  (measurable_const.add measurable_subtype_coe).subtype_mk

lemma restrict_waitLaw (s : ℝ) (hs : 0 ≤ s) :
    waitLaw.restrict {e | s < e.val} =
      ENNReal.ofReal (Real.exp (-s)) • waitLaw.map (shiftWait s hs) := by
  let μ := waitLaw.restrict {e | s < e.val}
  let ν := ENNReal.ofReal (Real.exp (-s)) • waitLaw.map (shiftWait s hs)
  have hμ : IsFiniteMeasure (μ.map Subtype.val) := by
    dsimp [μ]
    infer_instance
  have hν : IsFiniteMeasure (ν.map Subtype.val) := by
    dsimp [ν]
    rw [isFiniteMeasure_iff, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_shiftWait s hs) MeasurableSet.univ, preimage_univ,
      measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have htail (r : ℝ) : (μ.map Subtype.val) (Ioi r) = (ν.map Subtype.val) (Ioi r) := by
    have hm : {e : Wait | r < e.val} ∩ {e | s < e.val} = {e | max s r < e.val} := by
      ext e
      change (r < e.val ∧ s < e.val) ↔ max s r < e.val
      exact ⟨fun h => max_lt h.2 h.1, fun h => ⟨lt_of_le_of_lt (le_max_right _ _) h,
        lt_of_le_of_lt (le_max_left _ _) h⟩⟩
    have hn : shiftWait s hs ⁻¹' {e : Wait | r < e.val} = {e | r - s < e.val} := by
      ext e
      change (r < s + e.val) ↔ (r - s < e.val)
      constructor <;> intro hh <;> linarith
    change μ.map Subtype.val (Ioi r) = ν.map Subtype.val (Ioi r)
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioi,
      Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
    change μ {e | r < e.val} = ν {e | r < e.val}
    dsimp only [μ, ν]
    rw [Measure.restrict_apply (measurableSet_lt measurable_const measurable_subtype_coe),
      hm, Measure.smul_apply, Measure.map_apply (measurable_shiftWait s hs)
        (measurableSet_lt measurable_const measurable_subtype_coe), hn, wait_tail, wait_tail]
    simp only [smul_eq_mul, max_eq_right (hs.trans (le_max_left s r)), ← ENNReal.ofReal_mul
      (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    rcases le_total s r with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      ring
    · simp only [max_eq_left h, max_eq_left (sub_nonpos.mpr h), neg_zero, add_zero]
  have htotal : (μ.map Subtype.val) univ = (ν.map Subtype.val) univ := by
    simpa only [Measure.map_apply measurable_subtype_coe measurableSet_Ioi,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      show (Subtype.val : Wait → ℝ) ⁻¹' Ioi 0 = univ from
        eq_univ_of_forall fun e => e.property] using htail 0
  apply (MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi).map_injective
  apply Measure.ext_of_Iic
  intro r
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), htail, htotal]

noncomputable def bump (u : ℝ) : ℝ := max 0 (min (u - 1 / 2) (3 / 4 - u))

lemma bump_nonneg (u : ℝ) : 0 ≤ bump u := le_max_left _ _

lemma continuous_bump : Continuous bump := by
  unfold bump
  fun_prop

lemma bump_zero (u : ℝ) (hu : u ∉ Ioo (1 / 2 : ℝ) (3 / 4)) : bump u = 0 := by
  unfold bump
  apply max_eq_left
  by_cases h : u ≤ 1 / 2
  · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
  · have h' : 3 / 4 ≤ u := le_of_not_gt fun hu' => hu ⟨lt_of_not_ge h, hu'⟩
    exact (min_le_right _ _).trans (sub_nonpos.mpr h')

lemma compactSupport_bump : HasCompactSupport bump :=
  HasCompactSupport.of_support_subset_isCompact (K := Icc (1 / 2 : ℝ) (3 / 4))
    isCompact_Icc (fun u hu => by
      have h : u ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
        by_contra h
        exact hu (bump_zero u h)
      exact ⟨h.1.le, h.2.le⟩)

noncomputable def mass : ℝ := ∫ u, bump u

lemma mass_pos : 0 < mass :=
  continuous_bump.integral_pos_of_hasCompactSupport_nonneg_nonzero
    compactSupport_bump bump_nonneg (x := 5 / 8) (by norm_num [bump])

noncomputable def pdf (u : ℝ) : ℝ := bump u / mass

lemma continuous_pdf : Continuous pdf := continuous_bump.div_const _

lemma pdf_nonneg (u : ℝ) : 0 ≤ pdf u := div_nonneg (bump_nonneg u) mass_pos.le

lemma pdf_zero (u : ℝ) (hu : u ∉ Ioo (1 / 2 : ℝ) (3 / 4)) : pdf u = 0 := by
  simp [pdf, bump_zero u hu]

lemma pdf_integral : ∫ u, pdf u = 1 := by
  rw [show pdf = fun u => bump u / mass from rfl, integral_div]
  exact div_self mass_pos.ne'

lemma pdf_integrable : Integrable pdf := by
  exact (continuous_bump.integrable_of_hasCompactSupport compactSupport_bump).div_const mass

noncomputable def fractionLaw : Measure Fraction :=
  ((volume : Measure ℝ).comap Subtype.val).withDensity
    (fun u => ENNReal.ofReal (pdf u.val))

instance fractionLaw_probability : IsProbabilityMeasure fractionLaw where
  measure_univ := by
    rw [fractionLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_subtype_comap measurableSet_Ioo (fun u => ENNReal.ofReal (pdf u))]
    rw [← lintegral_indicator measurableSet_Ioo]
    have he : (Ioo (1 / 2 : ℝ) (3 / 4)).indicator (fun u => ENNReal.ofReal (pdf u)) =
        fun u => ENNReal.ofReal (pdf u) := by
      funext u
      by_cases h : u ∈ Ioo (1 / 2 : ℝ) (3 / 4)
      · exact indicator_of_mem h _
      · simp [indicator_of_notMem h, pdf_zero u h]
    rw [he, ← ofReal_integral_eq_lintegral_ofReal pdf_integrable
      (ae_of_all _ pdf_nonneg), pdf_integral, ENNReal.ofReal_one]

noncomputable def draws : Measure Draw := waitLaw.prod fractionLaw

instance draws_probability : IsProbabilityMeasure draws := by
  unfold draws
  infer_instance

noncomputable def density : JumpDensity :=
  fun p => if 0 < p.1 then Real.toNNReal (pdf (p.2.val / p.1) / p.1 ^ 2) else 0

lemma continuous_density : Continuous density := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hval : Continuous (fun q : ℝ × Ioi (0 : ℝ) => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  by_cases hp : 0 < p.1
  · have hh : ContinuousAt (fun q : ℝ × Ioi (0 : ℝ) =>
        Real.toNNReal (pdf (q.2.val / q.1) / q.1 ^ 2)) p :=
      continuous_real_toNNReal.continuousAt.comp
        ((continuous_pdf.continuousAt.comp
          (hval.continuousAt.div continuous_fst.continuousAt hp.ne')).div
          (continuous_fst.continuousAt.pow 2) (pow_ne_zero _ hp.ne'))
    apply hh.congr
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hp)] with q hq
    exact (if_pos hq).symm
  · have hlt : p.1 < p.2.val := (le_of_not_gt hp).trans_lt p.2.property
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ × Ioi (0 : ℝ) => (0 : ℝ≥0)) p).congr
    filter_upwards [(hval.continuousAt.sub continuous_fst.continuousAt).eventually
      (Ioi_mem_nhds (sub_pos.mpr hlt))] with q hq
    have hq' : q.1 < q.2.val := sub_pos.mp hq
    by_cases h : 0 < q.1
    · have hr : 1 < q.2.val / q.1 := (lt_div_iff₀ h).2 (by simpa using hq')
      have hn : q.2.val / q.1 ∉ Ioo (1 / 2 : ℝ) (3 / 4) :=
        fun hmem => (by linarith [hmem.2] : False)
      simp [density, h, pdf_zero _ hn]
    · simp [density, h]

lemma density_real {x : ℝ} (hx : 0 < x) (y : Wait) :
    (density (x, y) : ℝ) = pdf (y.val / x) / x ^ 2 := by
  rw [density, if_pos hx, Real.coe_toNNReal _ (div_nonneg (pdf_nonneg _) (sq_nonneg x))]

lemma integral_pdf_restrict (f : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : Ioo (1 / 2 : ℝ) (3 / 4) ⊆ S) :
    (∫ u in S, pdf u * f u) = ∫ u, pdf u * f u := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ S
  · exact indicator_of_mem hu _
  · rw [indicator_of_notMem hu, pdf_zero u (fun h => hu (hsub h)), zero_mul]

lemma integral_fraction (f : ℝ → ℝ) :
    (∫ u : Fraction, f u.val ∂fractionLaw) = ∫ u, pdf u * f u := by
  change (∫ u : Fraction, f u.val ∂((volume : Measure ℝ).comap Subtype.val).withDensity
    (fun u => ((pdf u.val).toNNReal : ℝ≥0∞))) = _
  have hd : Measurable (fun u : Fraction => (pdf u.val).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (continuous_pdf.measurable.comp
      measurable_subtype_coe)
  rw [integral_withDensity_eq_integral_smul hd]
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pdf_nonneg _)]
  rw [integral_subtype_comap measurableSet_Ioo (fun u => pdf u * f u),
    integral_pdf_restrict f measurableSet_Ioo Subset.rfl]

lemma integral_density {x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) :
    (∫ y : Wait, f y.val * (density (x, y) : ℝ) ∂((volume : Measure ℝ).comap Subtype.val)) =
      (∫ u : Fraction, f (x * u.val) ∂fractionLaw) / x := by
  let F : ℝ → ℝ := fun u => pdf u * f (x * u)
  have hf (y : Wait) : f y.val * (density (x, y) : ℝ) = F (x⁻¹ * y.val) / x ^ 2 := by
    rw [density_real hx]
    have h₁ : x * (x⁻¹ * y.val) = y.val := by field_simp
    have h₂ : x⁻¹ * y.val = y.val / x := by rw [div_eq_mul_inv, mul_comm]
    dsimp only [F]
    rw [h₁, h₂]
    ring
  simp_rw [hf]
  rw [integral_subtype_comap measurableSet_Ioi (fun y => F (x⁻¹ * y) / x ^ 2),
    integral_div, integral_comp_mul_left_Ioi F 0 (inv_pos.mpr hx),
    mul_zero, inv_inv, smul_eq_mul, integral_pdf_restrict _ measurableSet_Ioi
      (fun u hu => (show (0 : ℝ) < 1 / 2 by norm_num).trans hu.1),
    integral_fraction (fun u => f (x * u))]
  change x * (∫ u, F u) / x ^ 2 = (∫ u, F u) / x
  field_simp

lemma jumpOperator_formula {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) :
    JumpOperator density g x =
      (∫ u : Fraction, (g (x * (1 - u.val)) - g x) ∂fractionLaw) / x := by
  unfold JumpOperator
  rw [integral_density hx (fun y => g (x - y) - g x)]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [show x - x * u.val = x * (1 - u.val) by ring]

lemma jumpOperator_of_nonpos {x : ℝ} (hx : x ≤ 0) (g : ℝ → ℝ) :
    JumpOperator density g x = 0 := by
  simp [JumpOperator, density, not_lt_of_ge hx]

lemma jumpOperator_measurable {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (JumpOperator density g) := by
  let F : ℝ × Fraction → ℝ := fun p => g (p.1 * (1 - p.2.val)) - g p.1
  have hF : Continuous F :=
    (hg.comp (continuous_fst.mul (continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)))).sub (hg.comp continuous_fst)
  have hI : Measurable (fun x : ℝ => ∫ u, F (x, u) ∂fractionLaw) :=
    (hF.measurable.stronglyMeasurable.integral_prod_right' (ν := fractionLaw)).measurable
  have heq : JumpOperator density g =
      fun x => if 0 < x then (∫ u, F (x, u) ∂fractionLaw) / x else 0 := by
    funext x
    by_cases hx : 0 < x
    · rw [if_pos hx, jumpOperator_formula hx]
    · rw [if_neg hx, jumpOperator_of_nonpos (le_of_not_gt hx)]
  rw [heq]
  exact (hI.div measurable_id).ite (measurableSet_lt measurable_const measurable_id) measurable_const

lemma norm_jump {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x : ℝ} (hx : 0 < x) (u : Fraction) :
    ‖g (x * (1 - u.val)) - g x‖ ≤ (L : ℝ) * x := by
  have hu₀ : 0 < u.val := (show (0 : ℝ) < 1 / 2 by norm_num).trans u.property.1
  have hu₁ : u.val ≤ 1 := u.property.2.le.trans (by norm_num)
  have hdiff : x * (1 - u.val) - x = -(x * u.val) := by ring
  have hdist := hg.dist_le_mul (x * (1 - u.val)) x
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_neg, abs_of_nonneg (mul_nonneg hx.le hu₀.le)] at hdist
  rw [Real.norm_eq_abs]
  exact hdist.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx.le hu₁) L.property)

lemma norm_jumpOperator {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (x : ℝ) :
    ‖JumpOperator density g x‖ ≤ (L : ℝ) := by
  by_cases hx : 0 < x
  · rw [jumpOperator_formula hx, norm_div, Real.norm_eq_abs x, abs_of_pos hx, div_le_iff₀ hx]
    have h := norm_integral_le_of_norm_le_const
      (μ := fractionLaw) (ae_of_all _ (norm_jump hg hx))
    simpa [measureReal_def] using h
  · simp [jumpOperator_of_nonpos (le_of_not_gt hx)]

lemma smooth_lipschitz {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (hs : HasCompactSupport g) :
    ∃ L : ℝ≥0, LipschitzWith L g := by
  obtain ⟨C, hC⟩ := hs.deriv.isCompact.exists_bound_of_continuousOn
    (hg.continuous_deriv (by simp)).continuousOn
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_deriv_le (hg.differentiable (by simp)) fun x => ?_⟩
  by_cases hx : x ∈ tsupport (deriv g)
  · exact (NNReal.coe_le_coe.mp ((hC x hx).trans (Real.le_coe_toNNReal C)))
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma uniform_density : HasUniformJumpBound density := by
  refine ⟨1, fun x => ?_⟩
  by_cases hx : 0 < x
  · let F : ℝ → ℝ := fun y => y * (pdf (y / x) / x ^ 2)
    have hf : Continuous F :=
      continuous_id.mul ((continuous_pdf.comp (continuous_id.div_const x)).div_const _)
    have hF : HasCompactSupport F := by
      apply HasCompactSupport.of_support_subset_isCompact
        (K := Icc (x * (1 / 2)) (x * (3 / 4))) isCompact_Icc
      intro y hy
      have hu : y / x ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
        by_contra h
        exact hy (by simp [F, pdf_zero _ h])
      exact ⟨by linarith [(lt_div_iff₀ hx).mp hu.1], by linarith [(div_lt_iff₀ hx).mp hu.2]⟩
    have hfi : Integrable F ((volume : Measure ℝ).restrict (Ioi 0)) :=
      (hf.integrable_of_hasCompactSupport hF).integrableOn
    have hfi' : Integrable (fun y : Wait => y.val * (density (x, y) : ℝ))
        ((volume : Measure ℝ).comap Subtype.val) := by
      have he := (MeasurableEmbedding.subtype_coe (s := Ioi (0 : ℝ)) measurableSet_Ioi)
      rw [← map_comap_subtype_coe measurableSet_Ioi] at hfi
      have hi := he.integrable_map_iff.mp hfi
      simpa only [Function.comp_def, F, density_real hx] using hi
    have hn (y : Wait) : 0 ≤ y.val * (density (x, y) : ℝ) :=
      mul_nonneg y.property.le (NNReal.coe_nonneg _)
    refine (lintegral_mono (g := fun y : Wait => ENNReal.ofReal
      (y.val * (density (x, y) : ℝ))) ?_).trans ?_
    · intro y
      change ENNReal.ofReal (min 1 y.val) * (density (x, y) : ℝ≥0∞) ≤
        ENNReal.ofReal (y.val * (density (x, y) : ℝ))
      rw [ENNReal.ofReal_mul y.property.le, ENNReal.ofReal_coe_nnreal]
      gcongr
      exact min_le_right _ _
    · rw [← ofReal_integral_eq_lintegral_ofReal hfi' (ae_of_all _ hn),
        integral_density hx (fun y => y)]
      have hbound : (∫ u : Fraction, x * u.val ∂fractionLaw) ≤ x := by
        simpa using (integral_mono_of_nonneg (μ := fractionLaw) (f := fun u : Fraction => x * u.val)
          (g := fun _ : Fraction => x)
          (ae_of_all _ fun u => mul_nonneg hx.le (by linarith [u.property.1]))
          (integrable_const _) (ae_of_all _ fun u =>
            mul_le_of_le_one_right hx.le (by linarith [u.property.2])))
      simpa only [id_eq, ENNReal.coe_one, ← ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal ((div_le_iff₀ hx).mpr (by simpa using hbound))
  · simp [density, hx]

lemma tail_wait_coordinate (n : ℕ) :
    noiseLaw draws {ω | (n : ℝ) < (ω n).1.val} = ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  let U : Set Wait := {e | (n : ℝ) < e.val}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_subtype_coe
  have hprod := Measure.infinitePi_map_eval (fun _ : ℕ => draws) n
  calc
    _ = ((noiseLaw draws).map (fun ω => ω n)) (U ×ˢ (univ : Set Fraction)) := by
      rw [Measure.map_apply (measurable_pi_apply n) (hU.prod MeasurableSet.univ)]
      congr 1
      ext ω
      simp [U]
    _ = draws (U ×ˢ (univ : Set Fraction)) := congrArg (fun μ : Measure Draw => μ _) hprod
    _ = waitLaw U := by rw [draws, Measure.prod_prod, measure_univ, mul_one]
    _ = _ := by simpa only [U, max_eq_right (Nat.cast_nonneg n)] using wait_tail n

lemma eventually_small_wait :
    ∀ᵐ ω ∂(noiseLaw draws), ∀ᶠ n : ℕ in atTop, (ω n).1.val ≤ (n : ℝ) := by
  have hs : Summable (fun n : ℕ => Real.exp (-(n : ℝ))) := by
    have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    convert summable_geometric_of_lt_one (Real.exp_pos (-1)).le he using 1
    ext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum : (∑' n : ℕ, noiseLaw draws {ω | (n : ℝ) < (ω n).1.val}) ≠ ∞ := by
    simp only [tail_wait_coordinate, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => (Real.exp_pos _).le) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω h
  filter_upwards [h] with n hn
  exact le_of_not_gt hn

lemma arrivals_bounded (x : ℝ) (hx : 0 < x) :
    ∀ᵐ ω ∂(noiseLaw draws), BddAbove (range (arrival x ω)) := by
  filter_upwards [eventually_small_wait] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  let term := fun n => state x ω n * (ω n).1.val
  have hpos (n : ℕ) : 0 ≤ term n :=
    mul_nonneg (state_pos x ω hx n).le (ω n).1.property.le
  have hs : Summable (fun n : ℕ => x * (1 / 2 : ℝ) ^ n * n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := 1 / 2) (by norm_num)
    simpa only [pow_one, mul_left_comm, mul_assoc, mul_comm] using h.mul_left x
  have hs' : Summable term := by
    apply (summable_nat_add_iff N).mp
    refine Summable.of_nonneg_of_le (fun n => hpos (n + N)) ?_ ((summable_nat_add_iff N).mpr hs)
    intro n
    exact mul_le_mul (state_bound x ω hx (n + N)) (hN _ (by omega))
      (ω (n + N)).1.property.le (by positivity)
  have he (n : ℕ) : arrival x ω n = ∑ i ∈ Finset.range n, term i := by
    induction n with
    | zero => simp [arrival]
    | succ n ih => rw [arrival, Finset.sum_range_succ, ih]
  refine ⟨∑' n, term n, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [he]
  exact hs'.sum_le_tsum _ (fun i _ => hpos i)

lemma starts (x : ℝ) : ∀ᵐ p ∂(startLaw draws x), p.1 = x := by
  rw [ae_iff]
  have hm : Measurable (fun ω : Noise => (x, ω)) :=
    measurable_const.prodMk measurable_id
  have hc : MeasurableSet {p : Sample | ¬ p.1 = x} :=
    ((measurableSet_singleton x).preimage (measurable_fst : Measurable (Prod.fst : Sample → ℝ))).compl
  rw [startLaw, Measure.map_apply hm hc]
  simp [preimage]

lemma full_exit (x : ℝ) (hx : 0 < x) :
    startLaw draws x {p | ∃ t : ℝ≥0, firstExitTime path p = (t : ℝ≥0∞) ∧ path t p = 0} = 1 := by
  have hsnd : (startLaw draws x).map Prod.snd = noiseLaw draws := by
    have hm : Measurable (fun ω : Noise => (x, ω)) :=
      measurable_const.prodMk measurable_id
    rw [startLaw, Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have hb : ∀ᵐ p : Sample ∂(startLaw draws x), BddAbove (range (arrival x p.2)) := by
    apply ae_of_ae_map (p := fun ω : Noise => BddAbove (range (arrival x ω)))
      measurable_snd.aemeasurable
    rw [hsnd]
    exact arrivals_bounded x hx
  have he : ∀ᵐ p ∂(startLaw draws x),
      ∃ t : ℝ≥0, firstExitTime path p = (t : ℝ≥0∞) ∧ path t p = 0 := by
    filter_upwards [starts x, hb] with p hp hba
    obtain ⟨y, ω⟩ := p
    change y = x at hp
    subst y
    exact hits_zero hx hba
  simpa only [measure_univ] using measure_congr (show
    {p | ∃ t : ℝ≥0, firstExitTime path p = (t : ℝ≥0∞) ∧ path t p = 0} =ᵐ[startLaw draws x]
      (univ : Set Sample) from he.mono fun _ h => propext (iff_true_intro h))

def stage (x s : ℝ) (n : ℕ) : Set Noise :=
  {ω | arrival x ω n ≤ s ∧ s < arrival x ω (n + 1)}

lemma measurableSet_stage (x s : ℝ) (n : ℕ) : MeasurableSet (stage x s n) :=
  (measurableSet_le ((measurable_arrival n).comp
    (measurable_const.prodMk measurable_id)) measurable_const).inter
  (measurableSet_lt measurable_const ((measurable_arrival (n + 1)).comp
    (measurable_const.prodMk measurable_id)))

lemma measurable_run_section (x t : ℝ) : Measurable (run x t) :=
  measurable_run.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma setLIntegral_prepend {A : Set Noise} {f : Noise → ℝ≥0∞}
    (hA : MeasurableSet A) (hf : Measurable f) :
    ∫⁻ ω in A, f ω ∂(noiseLaw draws) =
      ∫⁻ a, ∫⁻ ω in (prepend a) ⁻¹' A, f (prepend a ω) ∂(noiseLaw draws) ∂draws := by
  rw [← lintegral_indicator hA, lintegral_prepend draws (hf.indicator hA)]
  apply lintegral_congr
  intro a
  have hm : Measurable (prepend a) :=
    measurable_prepend.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator (hA.preimage hm)]
  apply lintegral_congr
  intro ω
  by_cases h : prepend a ω ∈ A <;> simp [h, indicator]

lemma stage_zero_prepend {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (a : Draw) (ω : Noise) :
    prepend a ω ∈ stage x s 0 ↔ s / x < a.1.val := by
  change (0 ≤ s ∧ s < 0 + x * a.1.val) ↔ _
  simp only [hs, true_and, zero_add, div_lt_iff₀ hx, mul_comm]

lemma run_shiftWait {x s t : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (a : Draw) (ω : Noise) :
    run x (s + t) (prepend (shiftWait (s / x) (div_nonneg hs hx.le) a.1, a.2) ω) =
      run x t (prepend a ω) := by
  let b : Draw := (shiftWait (s / x) (div_nonneg hs hx.le) a.1, a.2)
  have hb : x * b.1.val = s + x * a.1.val := by
    dsimp [b, shiftWait]
    rw [mul_add]
    congr 1
    field_simp
  change run x (s + t) (prepend b ω) = _
  by_cases h : t < x * a.1.val
  · rw [run_prepend_of_lt hx (add_nonneg hs ht) b ω (by rw [hb]; linarith),
      run_prepend_of_lt hx ht a ω h]
  · rw [run_prepend_of_le hx b ω (by rw [hb]; linarith [le_of_not_gt h]),
      run_prepend_of_le hx a ω (le_of_not_gt h), hb]
    congr 1
    ring

lemma stage_zero_lintegral {x s t : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in stage x s 0, f (run x (s + t) ω) ∂(noiseLaw draws) =
      ENNReal.ofReal (Real.exp (-(s / x))) * ∫⁻ ω, f (run x t ω) ∂(noiseLaw draws) := by
  let U : Set Wait := {e | s / x < e.val}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_subtype_coe
  let F : Draw → ℝ≥0∞ := fun a => ∫⁻ ω, f (run x (s + t) (prepend a ω)) ∂(noiseLaw draws)
  have hF : Measurable F := Measurable.lintegral_prod_right
    ((hf.comp (measurable_run_section x (s + t))).comp measurable_prepend)
  let G : Wait → ℝ≥0∞ := fun e => ∫⁻ u, F (e, u) ∂fractionLaw
  have hG : Measurable G := Measurable.lintegral_prod_right hF
  have hleft : ∫⁻ ω in stage x s 0, f (run x (s + t) ω) ∂(noiseLaw draws) =
      ∫⁻ e in U, G e ∂waitLaw := by
    rw [setLIntegral_prepend (f := fun ω => f (run x (s + t) ω)) (measurableSet_stage x s 0)
      (hf.comp (measurable_run_section x (s + t)))]
    calc
      _ = ∫⁻ a, (Prod.fst ⁻¹' U).indicator F a ∂draws := by
        apply lintegral_congr
        intro a
        by_cases h : a.1 ∈ U
        · have he : prepend a ⁻¹' stage x s 0 = univ :=
            eq_univ_of_forall fun ω => (stage_zero_prepend hx hs a ω).2 h
          simp [he, h, F]
        · have he : prepend a ⁻¹' stage x s 0 = ∅ := by
            ext ω
            simp only [mem_preimage, stage_zero_prepend hx hs, mem_empty_iff_false]
            exact iff_false_intro h
          simp [he, h]
      _ = _ := by
        rw [draws, lintegral_prod _ (hF.indicator (hU.preimage measurable_fst)).aemeasurable,
          ← lintegral_indicator hU]
        apply lintegral_congr
        intro e
        by_cases h : e ∈ U <;> simp [h, G]
  rw [hleft, restrict_waitLaw (s / x) (div_nonneg hs hx.le), lintegral_smul_measure,
    lintegral_map hG (measurable_shiftWait (s / x) (div_nonneg hs hx.le)), smul_eq_mul,
    lintegral_prepend draws (f := fun ω => f (run x t ω))
      (hf.comp (measurable_run_section x t))]
  congr 1
  symm
  have hm : Measurable (fun a : Draw =>
    ∫⁻ ω, f (run x t (prepend a ω)) ∂(noiseLaw draws)) :=
    Measurable.lintegral_prod_right ((hf.comp (measurable_run_section x t)).comp measurable_prepend)
  rw [show (∫⁻ a, (∫⁻ ω, f (run x t (prepend a ω)) ∂(noiseLaw draws)) ∂draws) =
      ∫⁻ e, ∫⁻ u, ∫⁻ ω, f (run x t (prepend (e, u) ω)) ∂(noiseLaw draws) ∂fractionLaw ∂waitLaw
    from lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro e
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro ω
  exact congrArg f (run_shiftWait hx hs ht (e, u) ω).symm

noncomputable def readPast (x s : ℝ) (ω : Noise) (r : Icc (0 : ℝ) s) : ℝ := run x r.val ω

noncomputable abbrev Past (x s : ℝ) : MeasurableSpace Noise :=
  MeasurableSpace.comap (readPast x s) inferInstance

lemma measurable_readPast (x s : ℝ) :
    @Measurable Noise (Icc (0 : ℝ) s → ℝ) (Past x s) inferInstance (readPast x s) :=
  measurable_iff_comap_le.mpr le_rfl

lemma past_event_ambient {x s : ℝ} {A : Set Noise}
    (hA : @MeasurableSet Noise (Past x s) A) : MeasurableSet A := by
  rcases MeasurableSpace.measurableSet_comap.mp hA with ⟨C, hC, rfl⟩
  exact (measurable_pi_lambda _ (fun r => measurable_run_section x r.val)) hC

lemma past_event_agrees {x s : ℝ} {A : Set Noise} (hA : @MeasurableSet Noise (Past x s) A)
    {ω ω' : Noise} (he : readPast x s ω = readPast x s ω') : ω ∈ A ↔ ω' ∈ A := by
  rcases MeasurableSpace.measurableSet_comap.mp hA with ⟨C, _, rfl⟩
  change readPast x s ω ∈ C ↔ readPast x s ω' ∈ C
  rw [he]

lemma past_event_prepend {x s : ℝ} (hx : 0 < x) (a : Draw)
    {A : Set Noise} (hA : @MeasurableSet Noise (Past x s) A) :
    @MeasurableSet Noise (Past (x * (1 - a.2.val)) (s - x * a.1.val)) (prepend a ⁻¹' A) := by
  rcases MeasurableSpace.measurableSet_comap.mp hA with ⟨C, hC, rfl⟩
  have hm : @Measurable Noise (Icc (0 : ℝ) s → ℝ)
      (Past (x * (1 - a.2.val)) (s - x * a.1.val)) inferInstance
      (fun ω => readPast x s (prepend a ω)) := by
    letI : MeasurableSpace Noise := Past (x * (1 - a.2.val)) (s - x * a.1.val)
    refine measurable_pi_lambda _ ?_
    intro r
    by_cases hr : x * a.1.val ≤ r.val
    · let u : Icc (0 : ℝ) (s - x * a.1.val) :=
        ⟨r.val - x * a.1.val, sub_nonneg.mpr hr, sub_le_sub_right r.property.2 _⟩
      have he : (fun ω => readPast x s (prepend a ω) r) =
          fun ω => readPast (x * (1 - a.2.val)) (s - x * a.1.val) ω u :=
        funext fun ω => run_prepend_of_le hx a ω hr
      rw [he]
      exact (measurable_pi_apply u).comp (measurable_readPast _ _)
    · have he : (fun ω => readPast x s (prepend a ω) r) = fun _ : Noise => x :=
        funext fun ω => run_prepend_of_lt hx r.property.1 a ω (lt_of_not_ge hr)
      rw [he]
      exact measurable_const
  exact hm hC

noncomputable def expected (t : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, f (run x t ω) ∂(noiseLaw draws)

lemma measurable_expected (t : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (expected t f) :=
  Measurable.lintegral_prod_right (hf.comp (measurable_run.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))

lemma stage_markov_zero {x s t : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {A : Set Noise} (hA : @MeasurableSet Noise (Past x s) A)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A ∩ stage x s 0, f (run x (s + t) ω) ∂(noiseLaw draws) =
      ∫⁻ ω in A ∩ stage x s 0, expected t f (run x s ω) ∂(noiseLaw draws) := by
  by_cases ha : (A ∩ stage x s 0).Nonempty
  · obtain ⟨ω', hω'⟩ := ha
    have hz : A ∩ stage x s 0 = stage x s 0 := by
      apply subset_antisymm inter_subset_right
      intro ω hω
      refine ⟨(past_event_agrees hA ?_).2 hω'.1, hω⟩
      funext r
      have he (v : Noise) (hv : v ∈ stage x s 0) : readPast x s v r = x :=
        run_on_stage hx 0 ⟨r.property.1, r.property.2.trans_lt hv.2⟩
      exact (he ω hω).trans (he ω' hω'.2).symm
    rw [hz, stage_zero_lintegral hx hs ht hf]
    have hm : ∀ᵐ ω ∂((noiseLaw draws).restrict (stage x s 0)),
        expected t f (run x s ω) = expected t f x := by
      filter_upwards [ae_restrict_mem (μ := noiseLaw draws) (measurableSet_stage x s 0)]
        with ω hω
      rw [run_on_stage hx 0 hω]
      rfl
    rw [lintegral_congr_ae hm, lintegral_const, Measure.restrict_apply_univ]
    have hp := stage_zero_lintegral hx hs ht
      (f := fun _ => 1) measurable_const
    simp only [lintegral_const, Measure.restrict_apply_univ, measure_univ, one_mul, mul_one] at hp
    rw [hp, mul_comm]
    rfl
  · rw [not_nonempty_iff_eq_empty.mp ha, Measure.restrict_empty, lintegral_zero_measure,
      lintegral_zero_measure]

lemma stage_markov (n : ℕ) {x s t : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {A : Set Noise} (hA : @MeasurableSet Noise (Past x s) A)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A ∩ stage x s n, f (run x (s + t) ω) ∂(noiseLaw draws) =
      ∫⁻ ω in A ∩ stage x s n, expected t f (run x s ω) ∂(noiseLaw draws) := by
  induction n generalizing x s A with
  | zero => exact stage_markov_zero hx hs ht hA hf
  | succ n ih =>
    have hmA := (past_event_ambient hA).inter (measurableSet_stage x s (n + 1))
    rw [setLIntegral_prepend (f := fun ω => f (run x (s + t) ω)) hmA
      (hf.comp (measurable_run_section x (s + t))),
      setLIntegral_prepend (f := fun ω => expected t f (run x s ω)) hmA
        ((measurable_expected t hf).comp (measurable_run_section x s))]
    apply lintegral_congr
    intro a
    let y := x * (1 - a.2.val)
    let w := x * a.1.val
    let B := prepend a ⁻¹' A
    have hy : 0 < y := by
      have hu : a.2.val < 3 / 4 := a.2.property.2
      exact mul_pos hx (by linarith)
    have hstage (ω : Noise) :
        prepend a ω ∈ stage x s (n + 1) ↔ ω ∈ stage y (s - w) n := by
      change (arrival x (prepend a ω) (n + 1) ≤ s ∧
        s < arrival x (prepend a ω) (n + 1 + 1)) ↔
        (arrival y ω n ≤ s - w ∧ s - w < arrival y ω (n + 1))
      rw [arrival_prepend, arrival_prepend]
      change (w + arrival y ω n ≤ s ∧ s < w + arrival y ω (n + 1)) ↔ _
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hset : prepend a ⁻¹' (A ∩ stage x s (n + 1)) = B ∩ stage y (s - w) n := by
      ext ω
      exact and_congr Iff.rfl (hstage ω)
    by_cases hw : w ≤ s
    · have hu : w ≤ s + t := by linarith
      have hB : @MeasurableSet Noise (Past y (s - w)) B := past_event_prepend hx a hA
      have htime : s + t - w = (s - w) + t := by ring
      have hfuture (ω : Noise) : run x (s + t) (prepend a ω) = run y ((s - w) + t) ω :=
        (run_prepend_of_le hx a ω hu).trans (by rw [htime])
      simp only [hset, hfuture, run_prepend_of_le hx a _ hw]
      exact ih hy (sub_nonneg.mpr hw) hB
    · have hempty : B ∩ stage y (s - w) n = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have hh : 0 ≤ arrival y ω n := (arrival_strictMono y ω hy).monotone (Nat.zero_le n)
        exact hw (by linarith [hω.2.1])
      rw [hset, hempty, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero_measure]

def absorbed (x s : ℝ) : Set Noise := {ω | ∀ n, arrival x ω n ≤ s}

lemma measurableSet_absorbed (x s : ℝ) : MeasurableSet (absorbed x s) := by
  have he : absorbed x s = ⋂ n : ℕ, {ω | arrival x ω n ≤ s} := by
    ext ω
    simp [absorbed]
  rw [he]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le ((measurable_arrival n).comp
      (measurable_const.prodMk measurable_id)) measurable_const

lemma disjoint_stages {x s : ℝ} (hx : 0 < x) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (stage x s m) (stage x s n) := by
  rw [Set.disjoint_left]
  intro ω hm hn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (hm.2.trans_le ((arrival_strictMono x ω hx).monotone
      (Nat.succ_le_of_lt h))).not_ge hn.1
  · exact (hn.2.trans_le ((arrival_strictMono x ω hx).monotone
      (Nat.succ_le_of_lt h))).not_ge hm.1

lemma disjoint_absorbed_stage (x s : ℝ) (n : ℕ) : Disjoint (absorbed x s) (stage x s n) :=
  Set.disjoint_left.mpr fun _ h hn => hn.2.not_ge (h (n + 1))

lemma run_markov {x s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {A : Set Noise} (hA : @MeasurableSet Noise (Past x s) A)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (run x (s + t) ω) ∂(noiseLaw draws) =
      ∫⁻ ω in A, expected t f (run x s ω) ∂(noiseLaw draws) := by
  by_cases hx : 0 < x
  · let C : Option ℕ → Set Noise
      | none => absorbed x s
      | some n => stage x s n
    have hcover : A = ⋃ i, A ∩ C i := by
      ext ω
      rw [mem_iUnion]
      constructor
      · intro ha
        rcases stage_or_after (x := x) (ω := ω) hs with ⟨n, hn⟩ | h
        · exact ⟨some n, ha, hn⟩
        · exact ⟨none, ha, h⟩
      · rintro ⟨_, h, _⟩
        exact h
    have hm (i : Option ℕ) : MeasurableSet (A ∩ C i) :=
      (past_event_ambient hA).inter (by
        cases i with
        | none => exact measurableSet_absorbed x s
        | some n => exact measurableSet_stage x s n)
    have hd : Pairwise (Function.onFun Disjoint (fun i => A ∩ C i)) := by
      intro i j hij
      apply Disjoint.mono inter_subset_right inter_subset_right
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some n => exact disjoint_absorbed_stage x s n
      | some m =>
        cases j with
        | none => exact (disjoint_absorbed_stage x s m).symm
        | some n => exact disjoint_stages hx (fun h => hij (congrArg some h))
    rw [hcover, lintegral_iUnion hm hd, lintegral_iUnion hm hd]
    apply tsum_congr
    intro i
    cases i with
    | some n => exact stage_markov n hx hs ht hA hf
    | none =>
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := noiseLaw draws) (hm none)] with ω hω
      have hω' : ω ∈ absorbed x s := hω.2
      rw [run_after hx hω', run_after hx (fun n => (hω' n).trans (le_add_of_nonneg_right ht))]
      simp [expected, run]
  · simp only [expected, run, if_pos (le_of_not_gt hx), lintegral_const, measure_univ, mul_one]

lemma past_event_from_history (x : ℝ) (s : ℝ≥0) {A : Set Sample}
    (hA : @MeasurableSet Sample (NaturalHistory path s) A) :
    @MeasurableSet Noise (Past x s) ((fun ω => (x, ω)) ⁻¹' A) := by
  have hm : @Measurable Noise Sample (Past x s) (NaturalHistory path s)
      (fun ω => (x, ω)) := by
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (fun ω : Noise => (x, ω))
      (⨆ r : Iic s, MeasurableSpace.comap (path r.val) inferInstance) ≤ Past x s
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun r => ?_
    apply measurable_iff_comap_le.mp
    intro E hE
    rcases MeasurableSpace.measurableSet_comap.mp hE with ⟨D, hD, rfl⟩
    let u : Icc (0 : ℝ) (s : ℝ) := ⟨r.val, NNReal.coe_nonneg _, r.property⟩
    exact ((measurable_pi_apply u).comp (measurable_readPast x s)) hD
  exact hm hA

lemma expected_indicator (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) (x : ℝ) :
    expected t (B.indicator 1) x = kernel draws t x B := by
  rw [kernel_apply_law, Measure.map_apply (measurable_run_section x t) hB]
  unfold expected
  rw [← lintegral_indicator_one (hB.preimage (measurable_run_section x t))]
  congr 1

lemma markov_counterexample (x : ℝ) (s t : ℝ≥0) (A : Set Sample) (B : Set ℝ)
    (hA : @MeasurableSet Sample (NaturalHistory path s) A) (hB : MeasurableSet B) :
    startLaw draws x (A ∩ (path (s + t)) ⁻¹' B) =
      ∫⁻ p in A, kernel draws t (path s p) B ∂(startLaw draws x) := by
  have ha : MeasurableSet A :=
    (iSup_le fun r : Iic s => (measurable_path r.val).comap_le) A hA
  have hmap : Measurable (fun ω : Noise => (x, ω)) :=
    measurable_const.prodMk measurable_id
  have hkernel : Measurable (fun p : Sample => kernel draws t (path s p) B) :=
    (Kernel.measurable_coe _ hB).comp (measurable_path s)
  rw [startLaw, Measure.map_apply hmap (ha.inter (hB.preimage (measurable_path _))),
    Measure.restrict_map hmap ha, lintegral_map hkernel hmap]
  let A' : Set Noise := (fun ω => (x, ω)) ⁻¹' A
  let f : ℝ → ℝ≥0∞ := B.indicator 1
  have hE : MeasurableSet ((run x ((s : ℝ) + (t : ℝ))) ⁻¹' B) :=
    hB.preimage (measurable_run_section _ _)
  have hm := run_markov (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)
    (past_event_from_history x s hA) (f := f) (measurable_const.indicator hB)
  change noiseLaw draws (A' ∩ (run x ((s : ℝ) + (t : ℝ))) ⁻¹' B) =
    ∫⁻ ω in A', kernel draws t (run x (s : ℝ) ω) B ∂(noiseLaw draws)
  calc
    _ = ∫⁻ ω in A', ((run x ((s : ℝ) + (t : ℝ))) ⁻¹' B).indicator 1 ω ∂(noiseLaw draws) := by
      rw [lintegral_indicator_one hE, Measure.restrict_apply hE, inter_comm]
    _ = ∫⁻ ω in A', f (run x ((s : ℝ) + (t : ℝ)) ω) ∂(noiseLaw draws) := by
      apply lintegral_congr
      intro ω
      by_cases h : run x ((s : ℝ) + (t : ℝ)) ω ∈ B <;> simp [f, h, indicator]
    _ = _ := hm.trans (lintegral_congr fun ω => expected_indicator t hB (run x s ω))

noncomputable def jumpContribution (g : ℝ → ℝ) (x t : ℝ) (ω : Noise) (n : ℕ) : ℝ :=
  if arrival x ω (n + 1) ≤ t then g (state x ω (n + 1)) - g (state x ω n) else 0

lemma jumpContribution_bound {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x : ℝ} (hx : 0 < x) (t : ℝ) (ω : Noise) (n : ℕ) :
    ‖jumpContribution g x t ω n‖ ≤ ((L : ℝ) * x) * (1 / 2 : ℝ) ^ n := by
  by_cases h : arrival x ω (n + 1) ≤ t
  · rw [jumpContribution, if_pos h, state, mul_assoc]
    exact (norm_jump hg (state_pos x ω hx n) (ω n).2).trans
      (mul_le_mul_of_nonneg_left (state_bound x ω hx n) L.property)
  · rw [jumpContribution, if_neg h, norm_zero]
    positivity

lemma jumpContribution_sum {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (ω : Noise) :
    (∑' n, jumpContribution g x t ω n) = g (run x t ω) - g x := by
  have hpartial (n : ℕ) (hn : arrival x ω n ≤ t) :
      (∑ i ∈ Finset.range n, jumpContribution g x t ω i) = g (state x ω n) - g x := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (((arrival_strictMono x ω hx) (Nat.lt_succ_self n)).le.trans hn),
        jumpContribution, if_pos hn]
      ring
  rcases stage_or_after (x := x) (ω := ω) ht with ⟨n, hn⟩ | ha
  · rw [run_on_stage hx n hn, ← hpartial n hn.1]
    apply tsum_eq_sum
    intro i hi
    have hni : n ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    have hit : t < arrival x ω (i + 1) :=
      hn.2.trans_le ((arrival_strictMono x ω hx).monotone (Nat.succ_le_succ hni))
    exact if_neg hit.not_ge
  · rw [run_after hx ha]
    have hs : Summable (fun n => ‖jumpContribution g x t ω n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (jumpContribution_bound hg hx t ω)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_left _)
    apply tendsto_nhds_unique hs.of_norm.tendsto_sum_tsum_nat
    have hst : Tendsto (state x ω) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => (state_pos x ω hx n).le) (state_bound x ω hx)
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul x
    have hgst := (hg.continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hst
    exact (hgst.sub_const (g x)).congr fun n => (hpartial n (ha n)).symm


lemma integral_wait_cutoff {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    (∫ e : Wait, min T (x * e.val) ∂waitLaw) = x * (1 - Real.exp (-(T / x))) := by
  let μ : Measure ℝ := volume.restrict (Ico 0 T)
  let S : Set (ℝ × Wait) := {p | p.1 < x * p.2.val}
  let F : ℝ × Wait → ℝ := S.indicator 1
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_fst (measurable_const.mul (measurable_subtype_coe.comp measurable_snd))
  have hF : Integrable F (μ.prod waitLaw) := by
    apply Integrable.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
    refine ae_of_all _ fun p => ?_
    change ‖S.indicator (fun _ => (1 : ℝ)) p‖ ≤ 1
    by_cases h : p ∈ S
    · rw [indicator_of_mem h, norm_one]
    · rw [indicator_of_notMem h, norm_zero]
      norm_num
  have hleft (e : Wait) : (∫ s, F (s, e) ∂μ) = min T (x * e.val) := by
    have he : 0 ≤ x * e.val := (mul_pos hx e.property).le
    have heq : (fun s => F (s, e)) = (Iio (x * e.val)).indicator (fun _ => (1 : ℝ)) := by
      funext s
      by_cases h : s < x * e.val <;> simp [F, S, h]
    rw [heq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply measurableSet_Iio]
    have hi : Iio (x * e.val) ∩ Ico 0 T = Ico 0 (min T (x * e.val)) := by
      ext s
      simp only [mem_inter_iff, mem_Ico, mem_Iio, lt_min_iff]
      tauto
    rw [hi, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (le_min hT he)]
  have hright (s : ℝ) (hs : s ∈ Ico 0 T) :
      (∫ e, F (s, e) ∂waitLaw) = Real.exp (-(s / x)) := by
    let B : Set Wait := {e | s / x < e.val}
    have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_subtype_coe
    have heq : (fun e => F (s, e)) = B.indicator (fun _ => (1 : ℝ)) := by
      funext e
      have he : (s, e) ∈ S ↔ e ∈ B := by
        change s < x * e.val ↔ s / x < e.val
        rw [div_lt_iff₀ hx, mul_comm]
      by_cases h : e ∈ B
      · simp only [F, indicator_of_mem (he.mpr h), indicator_of_mem h, Pi.one_apply]
      · simp only [F, indicator_of_notMem (he.not.mpr h), indicator_of_notMem h]
    rw [heq, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    change (waitLaw {e | s / x < e.val}).toReal = _
    rw [wait_tail, max_eq_right (div_nonneg hs.1 hx.le), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hcalc : (∫ s in Ico 0 T, Real.exp (-(s / x))) =
      x * (1 - Real.exp (-(T / x))) := by
    rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT]
    have heq (s : ℝ) : -(s / x) = (-x⁻¹) * s := by rw [div_eq_mul_inv]; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr (inv_ne_zero hx.ne')),
      integral_exp]
    simp only [mul_zero, Real.exp_zero, smul_eq_mul, inv_neg, inv_inv]
    ring
  calc
    _ = ∫ e, ∫ s, F (s, e) ∂μ ∂waitLaw := by simp_rw [hleft]
    _ = ∫ p, F p ∂(μ.prod waitLaw) := (integral_prod_symm F hF).symm
    _ = ∫ s, ∫ e, F (s, e) ∂waitLaw ∂μ := integral_prod F hF
    _ = ∫ s in Ico 0 T, Real.exp (-(s / x)) :=
      setIntegral_congr_fun measurableSet_Ico hright
    _ = _ := hcalc

lemma wait_hit_real {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    waitLaw.real {e : Wait | x * e.val ≤ t} = 1 - Real.exp (-(t / x)) := by
  let B : Set Wait := {e | t / x < e.val}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_subtype_coe
  have he : {e : Wait | x * e.val ≤ t} = Bᶜ := by
    ext e
    change x * e.val ≤ t ↔ ¬ t / x < e.val
    rw [not_lt, le_div_iff₀ hx, mul_comm]
  rw [he, measureReal_compl hB, measureReal_def, measure_univ, ENNReal.toReal_one]
  change 1 - (waitLaw {e | t / x < e.val}).toReal = _
  rw [wait_tail, max_eq_right (div_nonneg ht hx.le), ENNReal.toReal_ofReal (Real.exp_pos _).le]

noncomputable def holdDuration (x t : ℝ) (ω : Noise) (n : ℕ) : ℝ :=
  max 0 (min t (arrival x ω (n + 1)) - arrival x ω n)

noncomputable def holdContribution (g : ℝ → ℝ) (x t : ℝ) (ω : Noise) (n : ℕ) : ℝ :=
  holdDuration x t ω n * JumpOperator density g (state x ω n)

lemma measurable_jumpContribution {g : ℝ → ℝ} (hg : Continuous g) (x t : ℝ) (n : ℕ) :
    Measurable (fun ω => jumpContribution g x t ω n) := by
  let f : Noise → ℝ × Noise := fun ω => (x, ω)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  exact Measurable.ite (measurableSet_le ((measurable_arrival (n + 1)).comp hf) measurable_const)
    ((hg.measurable.comp ((measurable_state (n + 1)).comp hf)).sub
      (hg.measurable.comp ((measurable_state n).comp hf))) measurable_const

lemma measurable_holdContribution {g : ℝ → ℝ} (hg : Continuous g) (x t : ℝ) (n : ℕ) :
    Measurable (fun ω => holdContribution g x t ω n) := by
  let f : Noise → ℝ × Noise := fun ω => (x, ω)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  exact (measurable_const.max ((measurable_const.min ((measurable_arrival (n + 1)).comp hf)).sub
    ((measurable_arrival n).comp hf))).mul ((jumpOperator_measurable hg).comp ((measurable_state n).comp hf))

lemma integrable_jumpContribution {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) :
    Integrable (fun ω => jumpContribution g x t ω n) (noiseLaw draws) :=
  Integrable.of_bound (measurable_jumpContribution hg.continuous x t n).aestronglyMeasurable _
    (ae_of_all _ fun ω => jumpContribution_bound hg hx t ω n)

lemma arrival_nonneg {x : ℝ} (hx : 0 < x) (ω : Noise) (n : ℕ) : 0 ≤ arrival x ω n :=
  (arrival_strictMono x ω hx).monotone (Nat.zero_le n)

lemma integrable_holdContribution {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) :
    Integrable (fun ω => holdContribution g x t ω n) (noiseLaw draws) := by
  apply Integrable.of_bound (measurable_holdContribution hg.continuous x t n).aestronglyMeasurable
    (max 0 t * (L : ℝ))
  refine ae_of_all _ fun ω => ?_
  have h0 : 0 ≤ holdDuration x t ω n := le_max_left _ _
  have hb : holdDuration x t ω n ≤ max 0 t := by
    unfold holdDuration
    gcongr
    exact (sub_le_self _ (arrival_nonneg hx ω n)).trans (min_le_left _ _)
  rw [holdContribution, norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_mul hb (norm_jumpOperator hg _) (norm_nonneg _) (le_max_left _ _)

lemma expected_jump_zero {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    (∫ ω, jumpContribution g x t ω 0 ∂(noiseLaw draws)) =
      (1 - Real.exp (-(t / x))) *
        ∫ u : Fraction, (g (x * (1 - u.val)) - g x) ∂fractionLaw := by
  let B : Set Wait := {e | x * e.val ≤ t}
  have hB : MeasurableSet B := measurableSet_le (measurable_const.mul measurable_subtype_coe) measurable_const
  let f : Fraction → ℝ := fun u => g (x * (1 - u.val)) - g x
  let F : Draw → ℝ := (Prod.fst ⁻¹' B).indicator (fun a => f a.2)
  have hF : Measurable F :=
    ((hg.continuous.measurable.comp (measurable_const.mul (measurable_const.sub
      (measurable_subtype_coe.comp measurable_snd)))).sub measurable_const).indicator
      (hB.preimage measurable_fst)
  have hFi : Integrable F draws := by
    apply Integrable.of_bound hF.aestronglyMeasurable ((L : ℝ) * x)
    refine ae_of_all _ fun a => ?_
    by_cases ha : a.1 ∈ B
    · exact (congrArg norm (indicator_of_mem (show a ∈ Prod.fst ⁻¹' B from ha) _)).le.trans
        (norm_jump hg hx a.2)
    · simp only [F, indicator_of_notMem (show a ∉ Prod.fst ⁻¹' B from ha), norm_zero]
      positivity
  rw [integral_prepend draws (measurable_jumpContribution hg.continuous x t 0)
    (integrable_jumpContribution hg hx t 0)]
  calc
    _ = ∫ a, F a ∂draws := by
      apply integral_congr_ae
      refine ae_of_all _ fun a => ?_
      have he (ω : Noise) : jumpContribution g x t (prepend a ω) 0 = F a := by
        by_cases ha : x * a.1.val ≤ t
        · simp only [jumpContribution, arrival, state, prepend, zero_add, F, f, if_pos ha,
            indicator_of_mem (show a ∈ Prod.fst ⁻¹' B from ha)]
        · simp only [jumpContribution, arrival, state, prepend, zero_add, F, if_neg ha,
            indicator_of_notMem (show a ∉ Prod.fst ⁻¹' B from ha)]
      simp_rw [he, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    _ = ∫ e, B.indicator (fun _ => ∫ u, f u ∂fractionLaw) e ∂waitLaw := by
      rw [draws, integral_prod F hFi]
      apply integral_congr_ae
      refine ae_of_all _ fun e => ?_
      by_cases he : e ∈ B
      · have hm (u : Fraction) : (e, u) ∈ Prod.fst ⁻¹' B := he
        simp only [F, indicator_of_mem (hm _), indicator_of_mem he]
      · have hm (u : Fraction) : (e, u) ∉ Prod.fst ⁻¹' B := he
        simp only [F, indicator_of_notMem (hm _), indicator_of_notMem he, integral_zero]
    _ = _ := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
      exact congrArg (· * (∫ u, f u ∂fractionLaw)) (wait_hit_real hx ht)

lemma expected_hold_zero {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    (∫ ω, holdContribution g x t ω 0 ∂(noiseLaw draws)) =
      (1 - Real.exp (-(t / x))) *
        ∫ u : Fraction, (g (x * (1 - u.val)) - g x) ∂fractionLaw := by
  let F : Draw → ℝ := fun a => min t (x * a.1.val) * JumpOperator density g x
  have hF : Measurable F :=
    (measurable_const.min (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))).mul
      measurable_const
  have hFi : Integrable F draws := by
    apply Integrable.of_bound hF.aestronglyMeasurable (t * (L : ℝ))
    refine ae_of_all _ fun a => ?_
    have hp : 0 ≤ min t (x * a.1.val) := le_min ht (mul_nonneg hx.le a.1.property.le)
    change ‖min t (x * a.1.val) * JumpOperator density g x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hp]
    exact mul_le_mul (min_le_left _ _) (norm_jumpOperator hg _) (norm_nonneg _) ht
  rw [integral_prepend draws (measurable_holdContribution hg.continuous x t 0)
    (integrable_holdContribution hg hx t 0)]
  calc
    _ = ∫ a, F a ∂draws := by
      apply integral_congr_ae
      refine ae_of_all _ fun a => ?_
      have he (ω : Noise) : holdContribution g x t (prepend a ω) 0 = F a := by
        simp [holdContribution, holdDuration, state, arrival, prepend, F,
          max_eq_right (le_min ht (mul_nonneg hx.le a.1.property.le))]
      simp_rw [he, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    _ = ∫ e : Wait, min t (x * e.val) * JumpOperator density g x ∂waitLaw := by
      rw [draws, integral_prod F hFi]
      simp only [F, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    _ = _ := by
      rw [integral_mul_const, integral_wait_cutoff hx ht, jumpOperator_formula hx]
      field_simp

lemma expected_jump_eq_hold {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x : ℝ} (hx : 0 < x) (t : ℝ) (n : ℕ) :
    (∫ ω, jumpContribution g x t ω n ∂(noiseLaw draws)) =
      ∫ ω, holdContribution g x t ω n ∂(noiseLaw draws) := by
  induction n generalizing x t with
  | zero =>
    by_cases ht : 0 ≤ t
    · rw [expected_jump_zero hg hx ht, expected_hold_zero hg hx ht]
    · have hj (ω : Noise) : jumpContribution g x t ω 0 = 0 :=
        if_neg (not_le_of_gt ((lt_of_not_ge ht).trans_le (arrival_nonneg hx ω 1)))
      have hh (ω : Noise) : holdContribution g x t ω 0 = 0 := by
        have h : min t (arrival x ω 1) ≤ 0 := (min_le_left _ _).trans (le_of_not_ge ht)
        change max 0 (min t (arrival x ω 1) - 0) * _ = 0
        rw [sub_zero, max_eq_left h, zero_mul]
      simp_rw [hj, hh]
  | succ n ih =>
    rw [integral_prepend draws (measurable_jumpContribution hg.continuous x t (n + 1))
      (integrable_jumpContribution hg hx t (n + 1)),
      integral_prepend draws (measurable_holdContribution hg.continuous x t (n + 1))
        (integrable_holdContribution hg hx t (n + 1))]
    apply integral_congr_ae
    refine ae_of_all _ fun a => ?_
    let y : ℝ := x * (1 - a.2.val)
    let w : ℝ := x * a.1.val
    have hu : a.2.val < 3 / 4 := a.2.property.2
    have hy : 0 < y := mul_pos hx (by linarith)
    have hj (ω : Noise) :
        jumpContribution g x t (prepend a ω) (n + 1) = jumpContribution g y (t - w) ω n := by
      have he (r : ℝ) : x * a.1.val + r ≤ t ↔ r ≤ t - w := by
        dsimp [w]
        constructor <;> intro h <;> linarith
      simp only [jumpContribution, arrival_prepend, state_prepend, he, y, w]
    have hh (ω : Noise) :
        holdContribution g x t (prepend a ω) (n + 1) = holdContribution g y (t - w) ω n := by
      have he (a b : ℝ) : min t (w + b) - (w + a) = min (t - w) b - a := by
        calc
          _ = (min t (w + b) - w) - a := by ring
          _ = _ := by rw [← min_sub_sub_right, add_sub_cancel_left]
      simp only [holdContribution, holdDuration, state_prepend, arrival_prepend]
      change max 0 (min t (w + arrival y ω (n + 1)) - (w + arrival y ω n)) *
        JumpOperator density g (state y ω n) = _
      rw [he]
    simp_rw [hj, hh]
    exact ih hy (t - w)

lemma integral_hold_sum {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {x t : ℝ} (hx : 0 < x) :
    (∫ s in Ioc (0 : ℝ) t, ∫ ω, JumpOperator density g (run x s ω) ∂(noiseLaw draws)) =
      ∑' n, ∫ ω, holdContribution g x t ω n ∂(noiseLaw draws) := by
  let ν := noiseLaw draws
  let μ : Measure ℝ := volume.restrict (Ico 0 t)
  let M := μ.prod ν
  let Z : ℝ × Noise → ℝ × Noise := fun p => (x, p.2)
  have hZ : Measurable Z := measurable_const.prodMk measurable_snd
  let F : ℝ × Noise → ℝ := fun p => JumpOperator density g (run x p.1 p.2)
  have hFm : Measurable F := (jumpOperator_measurable hg.continuous).comp
    (measurable_run.comp (measurable_const.prodMk measurable_id))
  have hF : Integrable F M :=
    Integrable.of_bound hFm.aestronglyMeasurable (L : ℝ)
      (ae_of_all _ fun p => norm_jumpOperator hg (run x p.1 p.2))
  let C (n : ℕ) : Set (ℝ × Noise) := {p | p.2 ∈ stage x p.1 n}
  have hC (n : ℕ) : MeasurableSet (C n) :=
    (measurableSet_le ((measurable_arrival n).comp hZ) measurable_fst).inter
      (measurableSet_lt measurable_fst ((measurable_arrival (n + 1)).comp hZ))
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro p hm hn
    exact Set.disjoint_left.mp (disjoint_stages hx hmn) hm hn
  have hcover : F =ᵐ[M] (⋃ n, C n).indicator F := by
    have hmem : ∀ᵐ p ∂M, p.1 ∈ Ico 0 t := by
      dsimp only [M, μ]
      rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (μ := volume.prod ν)
        (measurableSet_Ico.prod MeasurableSet.univ)] with p hp
      exact hp.1
    filter_upwards [hmem] with p hp
    by_cases h : p ∈ ⋃ n, C n
    · exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem h]
      rcases stage_or_after (x := x) (ω := p.2) hp.1 with ⟨n, hn⟩ | ha
      · exact (h (mem_iUnion.mpr ⟨n, hn⟩)).elim
      · dsimp only [F]
        rw [run_after hx ha, jumpOperator_of_nonpos le_rfl]
  have hlocal (n : ℕ) :
      (∫ p in C n, F p ∂M) = ∫ ω, holdContribution g x t ω n ∂ν := by
    rw [← integral_indicator (hC n), integral_prod_symm _ (hF.indicator (hC n))]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    let a := arrival x ω n
    let b := arrival x ω (n + 1)
    let A := JumpOperator density g (state x ω n)
    have he : (fun s => (C n).indicator F (s, ω)) = (Ico a b).indicator (fun _ => A) := by
      funext s
      by_cases h : s ∈ Ico a b
      · rw [indicator_of_mem (show (s, ω) ∈ C n from h), indicator_of_mem h]
        exact congrArg (JumpOperator density g) (run_on_stage hx n h)
      · rw [indicator_of_notMem (show (s, ω) ∉ C n from h), indicator_of_notMem h]
    change (∫ s, (C n).indicator F (s, ω) ∂μ) = holdContribution g x t ω n
    rw [he, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
    change (volume.restrict (Ico 0 t)).real (Ico a b) * A = max 0 (min t b - a) * A
    rw [measureReal_restrict_apply measurableSet_Ico, Ico_inter_Ico, max_eq_left (arrival_nonneg hx ω n),
      min_comm b t, measureReal_def, Real.volume_Ico]
    congr 1
    rcases le_total 0 (min t b - a) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_right h]
    · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, max_eq_left h]
  calc
    _ = ∫ p, F p ∂M := by
      rw [restrict_Ico_eq_restrict_Ioc (μ := volume) (a := 0) (b := t) |>.symm]
      exact (integral_prod F hF).symm
    _ = ∫ p in ⋃ n, C n, F p ∂M := by
      rw [← integral_indicator (MeasurableSet.iUnion hC)]
      exact integral_congr_ae hcover
    _ = ∑' n, ∫ p in C n, F p ∂M := integral_iUnion hC hd hF.integrableOn
    _ = _ := tsum_congr hlocal

lemma generator_counterexample : HasJumpGenerator (kernel draws) density := by
  intro g hg hs x t
  have hm := jumpOperator_measurable hg.continuous
  have hi (s : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ y, f y ∂(kernel draws s x)) = ∫ ω, f (run x s ω) ∂(noiseLaw draws) := by
    rw [kernel_apply_law]
    exact integral_map (measurable_run_section x s).aemeasurable hf.aestronglyMeasurable
  rw [hi t g hg.continuous.measurable]
  simp_rw [hi _ _ hm]
  by_cases hx : 0 < x
  · obtain ⟨L, hL⟩ := smooth_lipschitz hg hs
    have hG : Integrable (fun ω => g (run x t ω)) (noiseLaw draws) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc 0 x) hg.continuous.continuousOn
      apply Integrable.of_bound
        (hg.continuous.measurable.comp (measurable_run_section x t)).aestronglyMeasurable C
      refine ae_of_all _ fun ω => hC _ ⟨?_, ?_⟩
      · rcases stage_or_after (x := x) (ω := ω) t.property with ⟨n, hn⟩ | ha
        · exact (state_pos x ω hx n).le.trans_eq (run_on_stage hx n hn).symm
        · exact (run_after hx ha).symm.le
      · exact ((run_antitone x ω) (show (0 : ℝ≥0) ≤ t from bot_le)).trans_eq (run_zero x ω)
    have hsum : (∫ ω, g (run x t ω) - g x ∂(noiseLaw draws)) =
        ∫ ω, ∑' n, jumpContribution g x t ω n ∂(noiseLaw draws) := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => (jumpContribution_sum hL hx t.property ω).symm
    have htime : (∫ s in Ioc (0 : ℝ) (t : ℝ),
        ∫ ω, JumpOperator density g (run x (s.toNNReal : ℝ) ω) ∂(noiseLaw draws)) =
        ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ ω, JumpOperator density g (run x s ω) ∂(noiseLaw draws) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      rw [Real.coe_toNNReal _ hs.1.le]
    have hbound (n : ℕ) : ∀ᵐ ω ∂(noiseLaw draws),
        ‖jumpContribution g x t ω n‖ ≤ ((L : ℝ) * x) * (1 / 2 : ℝ) ^ n :=
      ae_of_all _ fun ω => jumpContribution_bound hL hx t ω n
    have hj (n : ℕ) : Integrable (fun ω => jumpContribution g x t ω n) (noiseLaw draws) :=
      integrable_jumpContribution hL hx t n
    have habs : Summable (fun n => ∫ ω, ‖jumpContribution g x t ω n‖ ∂(noiseLaw draws)) := by
      apply Summable.of_nonneg_of_le (f := fun n => ((L : ℝ) * x) * (1 / 2 : ℝ) ^ n)
        (fun n => integral_nonneg fun _ => norm_nonneg _)
      · intro n
        have h := norm_integral_le_of_norm_le_const (f := fun ω => ‖jumpContribution g x t ω n‖)
          ((hbound n).mono fun ω h => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h)
        have hn : 0 ≤ ∫ ω, ‖jumpContribution g x t ω n‖ ∂(noiseLaw draws) :=
          integral_nonneg fun _ => norm_nonneg _
        rw [Real.norm_of_nonneg hn] at h
        simpa [measureReal_def] using h
      · exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_left ((L : ℝ) * x)
    have hchange : (∫ ω, g (run x t ω) ∂(noiseLaw draws)) - g x =
        ∑' n, ∫ ω, jumpContribution g x t ω n ∂(noiseLaw draws) := by
      rw [integral_tsum_of_summable_integral_norm hj habs, ← hsum,
        integral_sub hG (integrable_const _)]
      simp
    rw [hchange, htime, integral_hold_sum hL hx]
    exact tsum_congr (expected_jump_eq_hold hL hx t)
  · simp [run, le_of_not_gt hx, jumpOperator_of_nonpos]

lemma lifted_counterexample {Ω : Type*} [MeasurableSpace Ω] (e : Sample ≃ᵐ Ω) :
    IsDecreasingLevyTypeProcess (fun x => (startLaw draws x).map e)
      (fun t p => path t (e.symm p)) (kernel draws) density := by
  let X : ℝ≥0 → Ω → ℝ := fun t p => path t (e.symm p)
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_path t).comp e.symm.measurable
  have hx (t : ℝ≥0) (p : Sample) : X t (e p) = path t p := by simp [X]
  refine ⟨fun x => Measure.isProbabilityMeasure_map e.measurable.aemeasurable,
    fun t => inferInstance, hm, ?_, ?_, ?_, generator_counterexample⟩
  · intro x
    change ∀ᵐ p ∂((startLaw draws x).map e), X 0 p = x
    rw [ae_map_iff e.measurable.aemeasurable (measurableSet_eq_fun (hm 0) measurable_const)]
    filter_upwards [starts x] with p hp
    exact (hx 0 p).trans ((run_zero p.1 p.2).trans hp)
  · intro x
    exact Filter.Eventually.of_forall fun p =>
      ⟨run_antitone (e.symm p).1 (e.symm p).2, run_rightContinuous (e.symm p).1 (e.symm p).2⟩
  · intro x s t A B hA hB
    change (startLaw draws x).map e (A ∩ (X (s + t)) ⁻¹' B) =
      ∫⁻ p in A, kernel draws t (X s p) B ∂((startLaw draws x).map e)
    have ha : MeasurableSet A :=
      (iSup_le fun r : Iic s => (hm r.val).comap_le) A hA
    have he : @Measurable Sample Ω (NaturalHistory path s) (NaturalHistory X s) e := by
      apply measurable_iff_comap_le.mpr
      change MeasurableSpace.comap e
        (⨆ r : Iic s, MeasurableSpace.comap (X r.val) inferInstance) ≤ NaturalHistory path s
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun r => ?_
      change MeasurableSpace.comap e (MeasurableSpace.comap (X r.val) inferInstance) ≤ _
      rw [MeasurableSpace.comap_comp, show X r.val ∘ e = path r.val from funext (hx r.val)]
      exact le_iSup (fun r : Iic s => MeasurableSpace.comap (path r.val) inferInstance) r
    have hkernel : Measurable (fun p : Ω => kernel draws t (X s p) B) :=
      (Kernel.measurable_coe _ hB).comp (hm s)
    rw [e.map_apply, Measure.restrict_map e.measurable ha, lintegral_map hkernel e.measurable]
    simpa only [preimage_inter, preimage_preimage, Function.comp_def, hx] using
      markov_counterexample x s t (e ⁻¹' A) B (he hA) hB

lemma lifted_exit {Ω : Type*} [MeasurableSpace Ω] (e : Sample ≃ᵐ Ω) :
    (startLaw draws 1).map e {p | ∃ t : ℝ≥0,
      firstExitTime (fun s q => path s (e.symm q)) p = (t : ℝ≥0∞) ∧ path t (e.symm p) = 0} = 1 := by
  rw [e.map_apply]
  convert full_exit 1 zero_lt_one using 2
  ext p
  simp only [mem_preimage, mem_setOf_eq, firstExitTime, MeasurableEquiv.symm_apply_apply]

end OMA.ExitCounterexample

open OMA.ExitCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308666.main) := by
  intro h
  specialize h (Ω := ULift Sample)
  let e : Sample ≃ᵐ _ := MeasurableEquiv.ulift.symm
  have hz := h density (fun x => (startLaw draws x).map e) (fun t p => path t (e.symm p))
    (kernel draws) continuous_density uniform_density (lifted_counterexample e) 1 zero_lt_one
  exact one_ne_zero ((lifted_exit e).symm.trans hz)
