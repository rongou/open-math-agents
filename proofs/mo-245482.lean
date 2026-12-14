import OMAStatements.S_mo_245482

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ProbabilityTheory NNReal
open OMA.S_mo_245482

namespace OMA.P_mo_245482

lemma tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (Y : Ω → ℝ) (hY : Measurable Y) (hY01 : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {z | (n:ℝ) * s ≤ ∑ i, (Y (z i) - ∫ ω, Y ω ∂μ)} ≤ Real.exp (-2 * n * s ^ 2) := by
  set m := ∫ ω, Y ω ∂μ with hm
  set ν := Measure.pi (fun _ : Fin n => μ) with hν
  have hint : ∀ i : Fin n, ∫ z, Y (z i) ∂ν = m := by
    intro i
    have h1 : Measure.map (fun z : Fin n → Ω => z i) ν = μ :=
      (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
    rw [← integral_map (measurable_pi_apply i).aemeasurable hY.aestronglyMeasurable, h1]
  set c0 : ℝ≥0 := (‖(1:ℝ) - 0‖₊ / 2) ^ 2 with hc0
  have hc0' : (c0 : ℝ) = 1 / 4 := by
    simp [hc0]
    norm_num
  have hS : ∀ i : Fin n, HasSubgaussianMGF (fun z => Y (z i) - m) c0 ν := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun z => Y (z i)) (a := 0) (b := 1)
      ((hY.comp (measurable_pi_apply i)).aemeasurable) (ae_of_all _ (fun z => hY01 _))
    rw [hint i] at this
    exact this
  have hind : iIndepFun (fun i (z : Fin n → Ω) => Y (z i) - m) ν := by
    have := iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ ω => Y ω - m)
      (fun _ => (hY.sub_const m).aemeasurable)
    exact this
  have hU := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ) (c := fun _ => c0)
    (fun i _ => hS i) (ε := n * s) (by positivity)
  refine le_trans hU (le_of_eq ?_)
  congr 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, hc0']
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · have : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma twotail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (Y : Ω → ℝ) (hY : Measurable Y) (hY01 : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {z | t ≤ |(∑ i, Y (z i)) / n - ∫ ω, Y ω ∂μ|} ≤ 2 * Real.exp (-2 * n * t ^ 2) := by
  set m := ∫ ω, Y ω ∂μ with hm
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hY' : Measurable (fun ω => 1 - Y ω) := measurable_const.sub hY
  have hY01' : ∀ ω, 1 - Y ω ∈ Set.Icc (0:ℝ) 1 := by
    intro ω
    have := hY01 ω
    simp only [Set.mem_Icc] at this ⊢
    constructor <;> linarith
  have hint' : ∫ ω, (1 - Y ω) ∂μ = 1 - m := by
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1 hY.aemeasurable
      (ae_of_all _ hY01))]
    simp [hm]
  have h1 := tail μ n Y hY hY01 t ht
  have h2 := tail μ n (fun ω => 1 - Y ω) hY' hY01' t ht
  rw [hint'] at h2
  have hsub : {z : Fin n → Ω | t ≤ |(∑ i, Y (z i)) / n - m|} ⊆
      {z | (n:ℝ) * t ≤ ∑ i, (Y (z i) - m)} ∪ {z | (n:ℝ) * t ≤ ∑ i, ((1 - Y (z i)) - (1 - m))} := by
    intro z hz
    simp only [Set.mem_setOf_eq, Set.mem_union] at hz ⊢
    have e1 : ∑ i, (Y (z i) - m) = (∑ i, Y (z i)) - n * m := by
      simp [sum_sub_distrib]
    have e2 : ∑ i, ((1 - Y (z i)) - (1 - m)) = n * m - (∑ i, Y (z i)) := by
      have : ∀ i, ((1 - Y (z i)) - (1 - m)) = -(Y (z i) - m) := fun i => by ring
      simp only [this, sum_neg_distrib, e1]
      ring
    rw [e1, e2]
    have key : (∑ i, Y (z i)) / n - m = ((∑ i, Y (z i)) - n * m) / n := by
      field_simp
    rw [key] at hz
    rcases le_abs'.mp hz with h | h
    · right
      have : t ≤ (n * m - ∑ i, Y (z i)) / n := by
        rw [show (n * m - ∑ i, Y (z i)) / n = -(((∑ i, Y (z i)) - n * m) / n) by ring]
        linarith
      rw [le_div_iff₀ hnpos] at this
      linarith
    · left
      rw [le_div_iff₀ hnpos] at h
      linarith
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * n * t ^ 2) + Real.exp (-2 * n * t ^ 2) := add_le_add h1 h2
    _ = _ := by ring

lemma part2 {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H] [DecidableEq H]
    (n : ℕ) (hn : 0 < n) (x : Fin n → H) :
    (∑ h ∈ univ.image x, empiricalMass x h = 1) ∧
      ∀ (Q : Measure H) [IsProbabilityMeasure Q],
        (∏ i, Q.real {x i}) ≤ ∏ i, empiricalMass x (x i) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hcpos : ∀ i, (0:ℝ) < ((univ.filter (fun j => x j = x i)).card : ℝ) := by
    intro i
    exact_mod_cast Finset.card_pos.mpr ⟨i, by simp⟩
  have hp : ∀ i, 0 < empiricalMass x (x i) := fun i => div_pos (hcpos i) hnpos
  constructor
  · unfold empiricalMass
    rw [← Finset.sum_div, div_eq_one_iff_eq hn']
    have := Finset.card_eq_sum_card_image x (univ : Finset (Fin n))
    simp only [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  · intro Q _
    have hq : ∀ i, 0 ≤ Q.real {x i} := fun i => measureReal_nonneg
    have hz : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ Q.real {x i} / empiricalMass x (x i) :=
      fun i _ => div_nonneg (hq i) (hp i).le
    have hsum : ∑ i, (n:ℝ)⁻¹ * (Q.real {x i} / empiricalMass x (x i)) ≤ 1 := by
      calc ∑ i, (n:ℝ)⁻¹ * (Q.real {x i} / empiricalMass x (x i))
          = ∑ i, (fun h => Q.real {h} / ((univ.filter (fun j => x j = h)).card : ℝ)) (x i) := by
            refine sum_congr rfl (fun i _ => ?_)
            simp only [empiricalMass]
            have := (hcpos i).ne'
            field_simp
        _ = ∑ h ∈ univ.image x, (univ.filter (fun j => x j = h)).card •
              (fun h => Q.real {h} / ((univ.filter (fun j => x j = h)).card : ℝ)) h :=
            Finset.sum_comp (s := univ)
              (fun h => Q.real {h} / ((univ.filter (fun j => x j = h)).card : ℝ)) x
        _ = ∑ h ∈ univ.image x, Q.real {h} := by
            refine sum_congr rfl (fun h hh => ?_)
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
            rw [nsmul_eq_mul]
            have := (hcpos i).ne'
            field_simp
        _ = Q.real (↑(univ.image x) : Set H) := sum_measureReal_singleton _
        _ ≤ 1 := measureReal_le_one
    have amgm := Real.geom_mean_le_arith_mean_weighted (s := univ) (fun _ => (n:ℝ)⁻¹)
      (fun i => Q.real {x i} / empiricalMass x (x i))
      (fun _ _ => by positivity) (by simp [Finset.card_univ]; field_simp) hz
    rw [Real.finsetProd_rpow _ _ hz] at amgm
    have hge : 0 ≤ ∏ i, Q.real {x i} / empiricalMass x (x i) := Finset.prod_nonneg hz
    have h1 : (∏ i, Q.real {x i} / empiricalMass x (x i)) ≤ 1 := by
      have := amgm.trans hsum
      rw [← Real.rpow_inv_natCast_pow hge hn.ne']
      exact pow_le_one₀ (by positivity) this
    rw [Finset.prod_div_distrib, div_le_one (Finset.prod_pos (fun i _ => hp i))] at h1
    exact h1

lemma part3 :
    ((Measure.dirac false : Measure Bool) ≠ Measure.dirac true ∧
      ∀ n : ℕ, let K₀ := Kernel.const Bool (Measure.pi (fun _ : Fin n => Measure.dirac false));
        (⇑K₀ ∘ₘ Measure.dirac false) = (⇑K₀ ∘ₘ Measure.dirac true)) := by
  constructor
  · intro h
    have := congrArg (fun μ : Measure Bool => μ {true}) h
    simp at this
  · intro n
    simp only
    rw [Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)]
    simp

end OMA.P_mo_245482

theorem OMA.solution : type_of% @OMA.S_mo_245482.main := by
  intro H X _ _ _ _ _ _ P _ g _ K _ hK T hT hc
  refine ⟨?_, fun n hn x => OMA.P_mo_245482.part2 n hn x, OMA.P_mo_245482.part3⟩
  intro f hf hf01 e he
  set m : ℕ → ℝ := fun n => ∫ p, f (T n p.2) ∂(P ⊗ₘ K n) with hm
  have hfm : Measurable f := hf.measurable
  have hlim : Tendsto m atTop (𝓝 (∫ h, f h ∂P)) := by
    have hm' : ∀ n, m n = ∫ h, (∫ y, f (T n y) ∂(K n h)) ∂P := by
      intro n
      simp only [hm]
      rw [Measure.integral_compProd]
      exact Integrable.of_mem_Icc 0 1 ((hfm.comp ((hT n).comp measurable_snd)).aemeasurable)
        (ae_of_all _ (fun p => hf01 _))
    rw [show m = fun n => ∫ h, (∫ y, f (T n y) ∂(K n h)) ∂P from funext hm']
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (StronglyMeasurable.integral_kernel
        (hfm.comp (hT n)).stronglyMeasurable).aestronglyMeasurable
    · intro n
      refine ae_of_all _ (fun h => ?_)
      have := norm_integral_le_of_norm_le_const (μ := K n h) (f := fun y => f (T n y)) (C := 1)
        (ae_of_all _ (fun y => by
          have := hf01 (T n y)
          simp only [Set.mem_Icc] at this
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith))
      simpa using this
    · filter_upwards [hc] with h hh
      simp only [hK]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.mp hf h (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hh δ hδ)) (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_lt] at hNn
      set ν := Measure.pi (fun _ : Fin n => g h)
      set S := {y : Fin n → X | δ ≤ dist (T n y) h} with hSdef
      have hSm : MeasurableSet S :=
        measurableSet_le measurable_const ((hT n).dist measurable_const)
      have hInt : Integrable (fun y => f (T n y)) ν :=
        Integrable.of_mem_Icc 0 1 ((hfm.comp (hT n)).aemeasurable) (ae_of_all _ (fun y => hf01 _))
      have hpt : ∀ y, |f (T n y) - f h| ≤ ε / 2 + S.indicator (fun _ => (1:ℝ)) y := by
        intro y
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy]
          have h1 := hf01 (T n y)
          have h2 := hf01 h
          simp only [Set.mem_Icc] at h1 h2
          rw [abs_le]
          constructor <;> linarith
        · rw [Set.indicator_of_notMem hy]
          simp only [hSdef, Set.mem_setOf_eq, not_le] at hy
          have := hfδ (T n y) hy
          rw [Real.dist_eq] at this
          linarith
      rw [Real.dist_eq]
      calc |∫ y, f (T n y) ∂ν - f h| = |∫ y, (f (T n y) - f h) ∂ν| := by
            rw [integral_sub hInt (integrable_const _), integral_const]
            simp
        _ ≤ ∫ y, |f (T n y) - f h| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ y, (ε / 2 + S.indicator (fun _ => (1:ℝ)) y) ∂ν :=
            integral_mono (hInt.sub (integrable_const _)).abs
              ((integrable_const _).add ((integrable_const _).indicator hSm)) hpt
        _ = ε / 2 + ν.real S := by
            rw [integral_add (integrable_const _) ((integrable_const _).indicator hSm),
              integral_const, integral_indicator_const _ hSm]
            simp
        _ < ε := by linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (e / 2) (by linarith)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 0 < n := by omega
  have hNn := hN n (by omega)
  rw [Real.dist_eq] at hNn
  have hb := OMA.P_mo_245482.twotail (P ⊗ₘ K n) n hn1 (fun p => f (T n p.2))
    (hfm.comp ((hT n).comp measurable_snd)) (fun p => hf01 _) (e / 2) (by linarith)
  unfold panel
  refine le_trans (measureReal_mono ?_) hb
  intro z hz
  simp only [Set.mem_setOf_eq, fittedMean] at hz ⊢
  have := abs_sub_le ((∑ i, f (T n (z i).2)) / n) (m n) (∫ h, f h ∂P)
  simp only [hm] at this hNn
  linarith
