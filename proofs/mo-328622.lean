import OMAStatements.S_mo_328622

namespace OMA.S_mo_328622
open MeasureTheory ProbabilityTheory Finset

lemma gauss_finset_sum (n : ℕ) (s : Finset (Fin n)) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun x => ∑ i ∈ s, x i)
      = gaussianReal 0 s.card := by
  classical
  set P := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hind : iIndepFun (fun i (x : Fin n → ℝ) => x i) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  induction s using Finset.induction_on with
  | empty =>
    simp [gaussianReal_zero_var]
  | insert a s ha ih =>
    have h1 := hind.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i) ha
    have h2 : P.map (fun x : Fin n → ℝ => x a) = gaussianReal 0 1 :=
      (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) a).map_eq
    have hs : (∑ j ∈ s, fun (x : Fin n → ℝ) => x j) = fun x => ∑ j ∈ s, x j := by
      ext x; simp [Finset.sum_apply]
    rw [hs] at h1
    have := gaussianReal_add_gaussianReal_of_indepFun h1 ih h2
    have e : (fun x : Fin n → ℝ => ∑ i ∈ insert a s, x i)
        = (fun x => ∑ j ∈ s, x j) + (fun x => x a) := by
      ext x; simp [Finset.sum_insert ha, add_comm]
    rw [e, this, Finset.card_insert_of_notMem ha]
    simp

lemma gauss_norm (n : ℕ) (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun x => (∑ i, x i) / Real.sqrt n) = gaussianReal 0 1 := by
  have h := gauss_finset_sum n Finset.univ
  rw [show (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n)
      = (fun y => y / Real.sqrt n) ∘ (fun x => ∑ i, x i) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), h, gaussianReal_map_div_const]
  congr 1
  · simp
  · ext
    simp
    omega


lemma cost_cont : Continuous cost := by unfold cost; fun_prop

lemma costs_nonneg {μ ν : Measure ℝ} {r : ℝ} (h : r ∈ costs μ ν) : 0 ≤ r := by
  obtain ⟨γ, -, -, -, rfl⟩ := h
  exact integral_nonneg (fun p => abs_nonneg _)

lemma coupling (n : ℕ) (hn : 0 < n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (c : Fin n → ℝ)
    (hc : ∀ i, c i ∈ costs (μ i) (gaussianReal 0 1)) :
    ∃ r ∈ costs (normalizedLaw μ) (gaussianReal 0 1), r ≤ (∑ i, c i) / Real.sqrt n := by
  choose γ h1 h2 hint hval using hc
  have hprob : ∀ i, IsProbabilityMeasure (γ i) := by
    intro i
    constructor
    have := congrArg (fun m : Measure ℝ => m Set.univ) (h1 i)
    rw [Measure.map_apply measurable_fst MeasurableSet.univ] at this
    simpa using this
  set Γ := Measure.pi γ
  set F : (Fin n → ℝ × ℝ) → ℝ × ℝ :=
    fun z => ((∑ i, (z i).1) / Real.sqrt n, (∑ i, (z i).2) / Real.sqrt n) with hF
  have hFm : Measurable F := by
    rw [hF]; fun_prop
  have hcm : Measurable cost := cost_cont.measurable
  have hmp : ∀ i, MeasurePreserving (fun z : Fin n → ℝ × ℝ => z i) Γ (γ i) :=
    fun i => measurePreserving_eval γ i
  have hgi : ∀ i, Integrable (fun z : Fin n → ℝ × ℝ => cost (z i)) Γ :=
    fun i => (hmp i).integrable_comp_of_integrable (hint i)
  have hgint : Integrable (fun z : Fin n → ℝ × ℝ => (∑ i, cost (z i)) / Real.sqrt n) Γ :=
    (integrable_finsetSum _ (fun i _ => hgi i)).div_const _
  have hbound : ∀ z, cost (F z) ≤ (∑ i, cost (z i)) / Real.sqrt n := by
    intro z
    simp only [hF, cost]
    rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)),
      ← Finset.sum_sub_distrib]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _
  have hcF : Integrable (fun z => cost (F z)) Γ := by
    refine hgint.mono' (hcm.comp hFm).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold cost; exact abs_nonneg _)]; exact hbound z)
  refine ⟨∫ p, cost p ∂(Γ.map F), ⟨Γ.map F, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hFm]
    rw [show Prod.fst ∘ F = (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) ∘
        (fun z i => (z i).1) from rfl]
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [Measure.pi_map_pi (fun i => measurable_fst.aemeasurable)]
    simp only [h1]
    rfl
  · rw [Measure.map_map measurable_snd hFm]
    rw [show Prod.snd ∘ F = (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) ∘
        (fun z i => (z i).2) from rfl]
    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    rw [Measure.pi_map_pi (fun i => measurable_snd.aemeasurable)]
    simp only [h2]
    exact gauss_norm n hn
  · exact (integrable_map_measure hcm.aestronglyMeasurable hFm.aemeasurable).2 hcF
  · rw [integral_map hFm.aemeasurable hcm.aestronglyMeasurable]
    calc ∫ z, cost (F z) ∂Γ ≤ ∫ z, (∑ i, cost (z i)) / Real.sqrt n ∂Γ :=
          integral_mono hcF hgint hbound
      _ = (∑ i, c i) / Real.sqrt n := by
          rw [integral_div, integral_finsetSum _ (fun i _ => hgi i)]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← hval i, ← (hmp i).map_eq,
            integral_map (hmp i).measurable.aemeasurable hcm.aestronglyMeasurable]

lemma dirac_law (n : ℕ) :
    normalizedLaw (fun _ : Fin n => (Measure.dirac (0:ℝ))) = Measure.dirac 0 := by
  unfold normalizedLaw
  set P := Measure.pi (fun _ : Fin n => (Measure.dirac (0:ℝ)))
  have hi : ∀ i, ∀ᵐ x ∂P, x i = 0 := fun i =>
    (measurePreserving_eval (fun _ : Fin n => (Measure.dirac (0:ℝ))) i).quasiMeasurePreserving.ae
      (p := fun y => y = 0) (by rw [ae_dirac_eq]; simp)
  have hall : ∀ᵐ x ∂P, ∀ i, x i = 0 := ae_all_iff.2 hi
  have : (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) =ᵐ[P] fun _ => (0:ℝ) := by
    filter_upwards [hall] with x hx
    simp [hx]
  rw [Measure.map_congr this, Measure.map_const]
  simp

lemma part2 : ∀ (D : Measure ℝ → Measure ℝ → ℝ),
      (∀ μ ν, μ ≠ ν → 0 < D μ ν) → ∀ C : ℝ,
      ∃ (n : ℕ) (_ : 0 < n) (μ : Fin n → Measure ℝ),
        (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, (∫ x, x ∂μ i) = 0) ∧
        D (normalizedLaw μ) (gaussianReal 0 1) >
          C * (⨆ i, D (μ i) (gaussianReal 0 1)) / Real.sqrt n := by
  intro D hD C
  have hne : (Measure.dirac (0:ℝ)) ≠ gaussianReal 0 1 := by
    intro h
    have h1 := congrArg (fun m : Measure ℝ => m {0}) h
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    simp at h1
  have hpos := hD _ _ hne
  set n := Nat.ceil (C ^ 2) + 1
  have hn : 0 < n := Nat.succ_pos _
  refine ⟨n, hn, fun _ => Measure.dirac 0, fun _ => inferInstance, fun _ => by simp, ?_⟩
  rw [dirac_law]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [ciSup_const]
  have hs : C < Real.sqrt n := by
    apply Real.lt_sqrt_of_sq_lt
    have := Nat.le_ceil (C ^ 2)
    simp only [n]; push_cast; linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [gt_iff_lt, div_lt_iff₀ hsq]
  nlinarith

lemma part1 : ∀ (n : ℕ), 0 < n → ∀ (μ : Fin n → Measure ℝ)
      [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, (costs (μ i) (gaussianReal 0 1)).Nonempty) →
      wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤
        (∑ i, wassersteinOne (μ i) (gaussianReal 0 1)) / Real.sqrt n := by
  intro n hn μ _ hne
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hsq]
  refine le_of_forall_pos_le_add (fun δ hδ => ?_)
  have hc : ∀ i, ∃ c ∈ costs (μ i) (gaussianReal 0 1),
      c < wassersteinOne (μ i) (gaussianReal 0 1) + δ / n := fun i =>
    exists_lt_of_csInf_lt (hne i) (by unfold wassersteinOne; linarith [div_pos hδ hnr])
  choose c hcm hclt using hc
  obtain ⟨r, hr, hrle⟩ := coupling n hn μ c hcm
  have hW : wassersteinOne (normalizedLaw μ) (gaussianReal 0 1) ≤ r :=
    csInf_le ⟨0, fun _ h => costs_nonneg h⟩ hr
  have hsum : ∑ i, c i ≤ ∑ i, (wassersteinOne (μ i) (gaussianReal 0 1) + δ / n) :=
    Finset.sum_le_sum (fun i _ => (hclt i).le)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [mul_div_cancel₀ _ hnr.ne'] at hsum
  have := (le_div_iff₀ hsq).1 (hW.trans hrle)
  linarith

end OMA.S_mo_328622

theorem OMA.solution : type_of% @OMA.S_mo_328622.main :=
  ⟨OMA.S_mo_328622.part1, OMA.S_mo_328622.part2⟩
