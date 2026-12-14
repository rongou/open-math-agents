import OMAStatements.S_mo_256536

/-!
Independence and symmetry give the exact binomial law for the number of
observations below the location. This yields a valid interval without
estimating either scale. For the Student calculation at n=2 we split the
unit-scale logistic variables into signs and positive magnitudes. In the
unit square of magnitude ranks a polynomial subgraph, together with its
transpose, certifies enough same-sign coverage. Its area is 2701/3000.
All opposite signs satisfy the strict coverage inequality at zero noise.
Openness preserves sufficient probability at some positive noise scales.
-/

noncomputable section
namespace OMA.S_mo_256536

section
open Real Set MeasureTheory

noncomputable def poly (t : ℝ) := 17/20*t + 786/10000*t^3 + 244/10000*t^5 + 116/10000*t^7

noncomputable def slope (t : ℝ) := 17/20 + 3*(786/10000)*t^2 + 5*(244/10000)*t^4 + 7*(116/10000)*t^6

theorem poly_bounds {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ poly t ∧ poly t ≤ (999/1000)*t := by
  have hp (k : ℕ) : t^(k+1) ≤ t := by
    rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1 ht.2 (n:=k)) ht.1
  have hz := ht.1
  constructor
  · unfold poly; positivity
  · have h₃ : t^3 ≤ t := hp 2
    have h₅ : t^5 ≤ t := hp 4
    have h₇ : t^7 ≤ t := hp 6
    unfold poly; linarith

theorem poly_deriv (x : ℝ) : HasDerivAt poly (slope x) x := by
  have H := ((((hasDerivAt_id x).const_mul (17/20:ℝ)).add (((hasDerivAt_id x).pow 3).const_mul (786/10000:ℝ))).add
    (((hasDerivAt_id x).pow 5).const_mul (244/10000:ℝ))).add (((hasDerivAt_id x).pow 7).const_mul (116/10000:ℝ))
  apply H.congr_deriv
  norm_num [slope,id]; ring

theorem mag_deriv {x : ℝ} (hx : -1 < x) (hy : x < 1) : HasDerivAt mag (2/(1-x^2)) x := by
  have H := (((hasDerivAt_id x).const_add 1).log (by dsimp; linarith : (1:ℝ)+id x ≠ 0)).sub
    (((hasDerivAt_id x).const_sub 1).log (by dsimp; linarith : (1:ℝ)-id x ≠ 0))
  apply H.congr_deriv
  simp only [id_eq]
  field_simp [show 1-x^2≠0 by nlinarith [mul_pos (sub_pos.mpr hy) (by linarith : 0 < 1+x)],
    show 1+x≠0 by linarith,show 1-x≠0 by linarith] <;> ring

theorem mag_strict : StrictMonoOn mag (Ico 0 1) := by
  intro x hx y hy hxy
  unfold mag
  exact sub_lt_sub (Real.log_lt_log (by linarith [hx.1]) (by linarith)) (Real.log_lt_log (by linarith [hy.2]) (by linarith))

theorem poly_ode {t : ℝ} (ht : t ∈ Icc 0 1) :
    slope t * (1-t^2) ≤ 17/20*(1-(poly t)^2) := by
  have hz := ht.1
  have hp (k : ℕ) : t^(8+k) ≤ t^8 := by
    rw [pow_add]; simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1 ht.2 (n:=k)) (pow_nonneg ht.1 8)
  unfold poly slope
  have a : t^10 ≤ t^8 := hp 2
  have b : t^12 ≤ t^8 := hp 4
  have c : t^14 ≤ t^8 := hp 6
  ring_nf
  linarith only [a,b,c,pow_nonneg hz 2,pow_nonneg hz 4,pow_nonneg hz 6,pow_nonneg hz 8]

theorem poly_mag {t : ℝ} (ht : t ∈ Ico 0 1) : mag (poly t) ≤ 17/20*mag t := by
  let g := fun x => 17/20*mag x-mag (poly x)
  let d := fun x => 17/20*(2/(1-x^2))-2/(1-(poly x)^2)*slope x
  have hd (x : ℝ) (hx : x ∈ Ico 0 1) : HasDerivAt g (d x) x := by
    have hp := poly_bounds (t:=x) ⟨hx.1,hx.2.le⟩
    have h := mag_deriv (x:=poly x) (by linarith [hp.1]) (by linarith [hp.2,hx.2])
    exact ((mag_deriv (x:=x) (by linarith [hx.1]) hx.2).const_mul _).sub (h.comp _ (poly_deriv _))
  have hd₀ (x : ℝ) (hx : x ∈ Ico 0 1) : 0 ≤ d x := by
    have hp := poly_bounds (t:=x) ⟨hx.1,hx.2.le⟩
    have h₁ : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)]
    have h₂ : 0 < 1-(poly x)^2 := by nlinarith [mul_pos (by linarith [hx.2,hp.2] : 0 < 1-poly x) (by linarith [hp.1] : 0 < 1+poly x)]
    have HH := poly_ode (t:=x) ⟨hx.1,hx.2.le⟩
    dsimp [d]
    field_simp [h₁,h₂]
    nlinarith
  have hmono : MonotoneOn g (Ico 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg (f':=d) (convex_Ico ..)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hd₀ x (interior_subset hx))
  have H := hmono (show (0:ℝ) ∈ Ico 0 1 by simp) ht ht.1
  simpa [g,poly,mag] using H

end

section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

instance unif_probability : IsProbabilityMeasure unif := ⟨by simp [unif,Real.volume_Ioo]⟩

theorem unif_range : ∀ᵐ t ∂unif, t ∈ Ioo 0 1 := ae_restrict_mem measurableSet_Ioo

instance base_probability : IsProbabilityMeasure base := by unfold base; infer_instance

theorem mag_measurable : Measurable mag := by unfold mag; fun_prop

theorem mag_integrable : Integrable mag unif := by
  apply Integrable.sub
  · apply (integrableOn_Ioc_iff_integrableOn_Ioo ..).1
    exact ((show ContinuousOn (fun x : ℝ => Real.log (1+x)) (Icc 0 1) from
      (continuous_const.add continuous_id).continuousOn.log (fun x hx => by dsimp; linarith [hx.1])).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · apply (integrableOn_Ioc_iff_integrableOn_Ioo ..).1
    have h := (intervalIntegral.intervalIntegrable_log' (a:=(1:ℝ)) (b:=0)).comp_sub_left 1
    simpa using h.1

theorem magnitude_meas (s τ : ℝ) : Measurable (magnitude s τ) := by
  unfold magnitude; exact ((mag_measurable.comp measurable_fst).const_mul _).add (measurable_snd.const_mul _)

theorem magnitude_integrable (s τ : ℝ) : Integrable (magnitude s τ) base := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  exact ((mag_integrable.comp_fst (ν:=gaussianReal 0 1)).const_mul s).add ((hz.comp_snd (μ:=unif)).const_mul τ)

instance avg_probability {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (avg P Q) := by
  constructor
  simp [avg,Measure.add_apply,Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.inv_two_add_inv_two]

instance mag_probability (s τ : ℝ) : IsProbabilityMeasure (magnitudeLaw s τ) :=
  Measure.isProbabilityMeasure_map (magnitude_meas s τ).aemeasurable

instance centered_probability (u : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (centered u P) := by
  letI : IsProbabilityMeasure (P.map (fun v => u+v)) := Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (P.map (fun v => u-v)) := Measure.isProbabilityMeasure_map (by fun_prop)
  unfold centered; infer_instance

instance noisy_probability (u s τ : ℝ) : IsProbabilityMeasure (noisy u s τ) := centered_probability _ _

theorem avg_real {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] (A : Set α) :
    (avg P Q).real A = (P.real A + Q.real A)/2 := by
  simp [avg,measureReal_def,Measure.add_apply,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,
    ENNReal.toReal_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul]; ring

theorem centered_half (u : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] (h : P {0} = 0) :
    (centered u P).real (Iio u) = 1/2 := by
  rw [centered,avg_real]
  simp only [measureReal_def]
  rw [Measure.map_apply (f:=fun v : ℝ => u+v) (by fun_prop) measurableSet_Iio,
    Measure.map_apply (f:=fun v : ℝ => u-v) (by fun_prop) measurableSet_Iio]
  rw [show (fun v : ℝ => u+v) ⁻¹' Iio u = Iio 0 by ext; simp,
      show (fun v : ℝ => u-v) ⁻¹' Iio u = Ioi 0 by ext; simp]
  have hn : P (Ici 0) = P (Ioi 0) := measure_congr (Ioi_ae_eq_Ici' h).symm
  have hh := probReal_compl_eq_one_sub (μ:=P) (s:=Iio 0) measurableSet_Iio
  rw [compl_Iio, measureReal_def,hn,measureReal_def] at hh
  linarith

theorem magnitude_zero (s τ : ℝ) (hτ : τ ≠ 0) : magnitudeLaw s τ {0} = 0 := by
  rw [magnitudeLaw,Measure.map_apply (magnitude_meas _ _) (measurableSet_singleton _)]
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply Measure.measure_prod_null_of_ae_null ((magnitude_meas _ _) (measurableSet_singleton _))
  exact ae_of_all _ fun t => measure_mono_null (t:={-s*mag t/τ}) (fun z hz => by
    change s*mag t+τ*z=0 at hz
    change z=_
    apply (eq_div_iff hτ).2
    linarith only [hz,mul_comm z τ]) (measure_singleton _)

end

section
open MeasureTheory Set Finset
open scoped ENNReal

noncomputable def below {n : ℕ} (u : ℝ) (x : Fin n → ℝ) : Finset (Fin n) := univ.filter (fun i => x i < u)

theorem below_perm {n : ℕ} (u : ℝ) (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    (below u (x ∘ e)).card = (below u x).card := by
  have hh : (below u (x ∘ e)).map e.toEmbedding = below u x := by
    ext i; simp [below]
  rw [← hh, card_map]

theorem ordered_lt {n : ℕ} (u : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    ordered x j < u ↔ j.val < (below u x).card := by
  rw [← below_perm u x (Tuple.sort x)]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort x)).symm

theorem order_coverage_event {n : ℕ} (u : ℝ) (l r : Fin n) :
    {x : Fin n → ℝ | ordered x l < u ∧ u ≤ ordered x r} =
    {x | l.val < (below u x).card ∧ (below u x).card ≤ r.val} := by
  ext x; change (_ ∧ _ ≤ _) ↔ _ ∧ _ ≤ _
  rw [ordered_lt, ← not_lt (a:=ordered x r), ordered_lt, not_lt]

def cell {n : ℕ} (u : ℝ) (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i => if i ∈ s then Iio u else Ici u)

theorem cell_eq {n : ℕ} (u : ℝ) (s : Finset (Fin n)) : cell u s = {x | below u x = s} := by
  ext x
  simp only [cell, Set.mem_univ_pi, mem_setOf_eq, Finset.ext_iff, below, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i
    by_cases hi : i ∈ s <;> specialize h i <;> simp_all [not_lt]
  · intro h i
    by_cases hi : i ∈ s
    · simpa [hi] using (h i).2 hi
    · simpa [hi] using (le_of_not_gt (fun hh => hi ((h i).1 hh)))

theorem cell_measurable {n : ℕ} (u : ℝ) (s : Finset (Fin n)) : MeasurableSet (cell u s) := by
  apply MeasurableSet.univ_pi
  intro i
  split <;> measurability

theorem cell_mass {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ)
    (hhalf : μ.real (Iio u) = 1/2) (s : Finset (Fin n)) :
    (Measure.pi (fun _ : Fin n => μ)).real (cell u s) = (1/2 : ℝ)^n := by
  have hc : μ.real (Ici u) = 1/2 := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,hhalf]; norm_num
  rw [cell,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  calc
    _ = ∏ i : Fin n, (1/2:ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      split <;> assumption
    _ = _ := by simp

theorem mass_of_signs {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ)
    (hhalf : μ.real (Iio u) = 1/2) (s : Finset (Finset (Fin n))) :
    (Measure.pi (fun _ : Fin n => μ)).real ((below u) ⁻¹' (s : Set _)) = s.card * (1/2 : ℝ)^n := by
  rw [← sum_measureReal_preimage_singleton s]
  · simp only [show ∀ a : Finset (Fin n), (below u) ⁻¹' ({a} : Set _) = cell u a from
        fun a => (cell_eq u a).symm, cell_mass μ u hhalf, Finset.sum_const, nsmul_eq_mul]
  · intro a _; change MeasurableSet {x | below u x = a}; rw [← cell_eq]; exact cell_measurable u a

theorem count_mass {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ)
    (hhalf : μ.real (Iio u) = 1/2) (j : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | (below u x).card = j} = n.choose j * (1/2 : ℝ)^n := by
  let s := (univ : Finset (Fin n)).powersetCard j
  have hh : {x : Fin n → ℝ | (below u x).card = j} = (below u) ⁻¹' (s : Set _) := by
    ext x; simp [s]
  rw [hh, mass_of_signs μ u hhalf]
  simp [s]

theorem coverage (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ)
    (hhalf : μ.real (Iio u) = 1/2) (l r : Fin n) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | ordered x l < u ∧ u ≤ ordered x r} =
       ∑ j ∈ Finset.Ioc l.val r.val, (n.choose j : ℝ)*(1/2)^n := by
  rw [order_coverage_event]
  let count := fun x : Fin n → ℝ => (below u x).card
  rw [show {x : Fin n → ℝ | l.val < (below u x).card ∧ (below u x).card ≤ r.val} = count ⁻¹' (Finset.Ioc l.val r.val : Set ℕ) by ext x; simp [count]]
  rw [← sum_measureReal_preimage_singleton]
  · apply Finset.sum_congr rfl
    intro j _; exact count_mass μ u hhalf j
  · intro j _
    have hh : count ⁻¹' ({j} : Set ℕ) = ⋃ a ∈ (univ : Finset (Fin n)).powersetCard j, cell u a := by
      ext x; simp [cell_eq,count,eq_comm]
    rw [hh]; apply Finset.measurableSet_biUnion; intro a _; exact cell_measurable u a

end

section
open MeasureTheory Set Real

theorem unif_left {z : ℝ} (hz : z ∈ Icc 0 1) : unif.real (Iio z) = z := by
  have hI : Iio z ∩ Ioo 0 1 = Ioo 0 z := by
    ext x; simp only [mem_inter_iff,mem_Iio,mem_Ioo]; constructor
    · rintro ⟨a,b,c⟩; exact ⟨b,a⟩
    · rintro ⟨a,b⟩; exact ⟨b,a,b.trans_le hz.2⟩
  simp [unif,measureReal_def,Measure.restrict_apply measurableSet_Iio,hI,Real.volume_Ioo,ENNReal.toReal_ofReal hz.1]

theorem poly_mean : ∫ t, poly t ∂unif = 2701/6000 := by
  change ∫ t in Ioo (0:ℝ) 1, poly t = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  unfold poly
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, integral_id]
  norm_num
  rw [intervalIntegral.integral_const_mul (17/20:ℝ) (fun x => x), integral_id]
  norm_num

def subgraph : Set (ℝ × ℝ) := {p | p.2 < poly p.1}

theorem subgraph_meas : MeasurableSet subgraph := by unfold subgraph poly; measurability

theorem subgraph_area : (unif.prod unif).real subgraph = 2701/6000 := by
  rw [← integral_indicator_one subgraph_meas]
  have hi : Integrable (subgraph.indicator (1 : ℝ × ℝ → ℝ)) (unif.prod unif) :=
    (integrable_const (1:ℝ)).indicator subgraph_meas
  rw [integral_prod _ hi, ← poly_mean]
  apply integral_congr_ae
  filter_upwards [unif_range] with x hx
  have hp := poly_bounds (t:=x) ⟨hx.1.le,hx.2.le⟩
  change ∫ y, (Iio (poly x)).indicator (1 : ℝ → ℝ) y ∂unif = _
  rw [integral_indicator_one measurableSet_Iio,unif_left ⟨hp.1,by linarith [hp.2,hx.2]⟩]

def goodRanks : Set (ℝ × ℝ) := subgraph ∪ Prod.swap ⁻¹' subgraph

theorem goodRanks_meas : MeasurableSet goodRanks :=
  subgraph_meas.union (measurable_swap subgraph_meas)

theorem goodRanks_area : (unif.prod unif).real goodRanks = 2701/3000 := by
  have hs : (unif.prod unif).real (Prod.swap ⁻¹' subgraph) = (unif.prod unif).real subgraph :=
    congrArg ENNReal.toReal ((Measure.measurePreserving_swap (μ:=unif) (ν:=unif)).measure_preimage subgraph_meas.nullMeasurableSet)
  have hd : AEDisjoint (unif.prod unif) subgraph (Prod.swap ⁻¹' subgraph) := by
    apply measure_mono_null (t:= (Ioo (0:ℝ) 1 ×ˢ Ioo 0 1)ᶜ)
    · intro x h hin
      obtain ⟨h₁,h₂⟩ := hin
      have a := (poly_bounds (t:=x.1) ⟨h₁.1.le,h₁.2.le⟩).2
      have b := (poly_bounds (t:=x.2) ⟨h₂.1.le,h₂.2.le⟩).2
      obtain ⟨c,d⟩ := h
      change x.2 < poly x.1 at c
      change x.1 < poly x.2 at d
      linarith [h₁.1,h₂.1]
    · apply ae_iff.mp
      exact ((measurePreserving_fst (μ:=unif) (ν:=unif)).quasiMeasurePreserving.ae unif_range).and
        ((measurePreserving_snd (μ:=unif) (ν:=unif)).quasiMeasurePreserving.ae unif_range)
  rw [goodRanks,measureReal_union₀ (measurable_swap subgraph_meas).nullMeasurableSet hd,hs,subgraph_area]
  norm_num

end

section
open Set Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem mag_positive {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < mag t := by
  simpa [mag] using mag_strict (show (0:ℝ) ∈ Ico 0 1 by simp) (show t ∈ Ico 0 1 from ⟨ht.1.le,ht.2⟩) ht.1

theorem mag_no_tie {s : ℝ} (hs : 0 < s) (τ : ℝ) : magnitudeLaw s τ {0} = 0 := by
  by_cases hτ : τ = 0
  · subst τ
    rw [magnitudeLaw,Measure.map_apply (magnitude_meas _ _) (measurableSet_singleton _)]
    rw [show magnitude s 0 ⁻¹' ({0} : Set ℝ) = {w | ¬ magnitude s 0 w ≠ 0} by ext; simp]
    apply ae_iff.mp
    filter_upwards [(measurePreserving_fst (μ:=unif) (ν:=gaussianReal 0 1)).quasiMeasurePreserving.ae unif_range] with w hw
    exact (ne_of_gt (show 0 < magnitude s 0 w by simpa [magnitude] using mul_pos hs (mag_positive hw)))
  · exact magnitude_zero s τ hτ

theorem additive_representation (u s τ : ℝ) :
    noisy u s τ = avg (base.map (fun w => u+s*mag w.1+τ*w.2))
      (base.map (fun w => u-s*mag w.1+τ*w.2)) := by
  let flip := Prod.map (id : ℝ → ℝ) (fun z : ℝ => -z)
  have hz : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using (gaussianReal_map_neg (μ:=0) (v:=1))⟩
  have hh : MeasurePreserving flip base base := (MeasurePreserving.id unif).prod hz
  unfold noisy centered magnitudeLaw
  rw [Measure.map_map (by fun_prop) (magnitude_meas _ _), Measure.map_map (by fun_prop) (magnitude_meas _ _)]
  congr 1
  · congr 1; funext w; dsimp [magnitude]; ring
  · let f := fun w : ℝ × ℝ => u-s*mag w.1+τ*w.2
    have hf : Measurable f := ((measurable_const.sub ((mag_measurable.comp measurable_fst).const_mul _)).add
        (measurable_snd.const_mul _))
    change _ = base.map f
    conv_rhs => rw [← hh.map_eq,Measure.map_map hf hh.measurable]
    congr 1; funext w; dsimp [f,flip,magnitude]; ring

theorem mean_noisy (u s τ : ℝ) : Integrable id (noisy u s τ) ∧ (∫ x, x ∂noisy u s τ) = u := by
  let P := magnitudeLaw s τ
  have hv : Integrable id P := (integrable_map_measure (by fun_prop) (magnitude_meas _ _).aemeasurable).2 (magnitude_integrable _ _)
  let plus := fun v : ℝ => u+v
  let minus := fun v : ℝ => u-v
  have hp : Measurable plus := measurable_const.add measurable_id
  have hm : Measurable minus := measurable_const.sub measurable_id
  have h₁ : Integrable id (P.map plus) := (integrable_map_measure (by fun_prop) hp.aemeasurable).2 ((integrable_const u).add hv)
  have h₂ : Integrable id (P.map minus) := (integrable_map_measure (by fun_prop) hm.aemeasurable).2 ((integrable_const u).sub hv)
  change Integrable id ((1/2:ℝ≥0) • P.map plus + (1/2:ℝ≥0) • P.map minus) ∧ _
  refine ⟨h₁.smul_measure_nnreal.add_measure h₂.smul_measure_nnreal, ?_⟩
  change (∫ x, id x ∂((1/2:ℝ≥0) • P.map plus + (1/2:ℝ≥0) • P.map minus)) = u
  rw [integral_add_measure h₁.smul_measure_nnreal h₂.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,
    integral_map hp.aemeasurable (by fun_prop), integral_map hm.aemeasurable (by fun_prop)]
  change (1/2:ℝ≥0) • (∫ v, u+id v ∂P) + (1/2:ℝ≥0) • (∫ v, u-id v ∂P) = u
  rw [integral_add (integrable_const _) hv,integral_sub (integrable_const _) hv]
  simp [NNReal.smul_def,smul_eq_mul]; ring

theorem half_noisy (u s τ : ℝ) (hs : 0 < s) : (noisy u s τ).real (Iio u) = 1/2 :=
  centered_half u _ (mag_no_tie hs τ)

theorem noisy_no_tie (u s τ : ℝ) (hs : 0 < s) : noisy u s τ {u} = 0 := by
  let P := magnitudeLaw s τ
  have hh : P {0}=0 := mag_no_tie hs τ
  change avg _ _ {u} = _
  simp only [avg,Measure.add_apply,Measure.smul_apply]
  rw [Measure.map_apply (f:=fun v : ℝ => u+v) (by fun_prop) (measurableSet_singleton _),
    Measure.map_apply (f:=fun v : ℝ => u-v) (by fun_prop) (measurableSet_singleton _)]
  have hplus : (fun v : ℝ => u+v) ⁻¹' {u} = {0} := by ext; simp
  have hminus : (fun v : ℝ => u-v) ⁻¹' {u} = {0} := by ext; simp
  rw [hplus,hminus,mag_no_tie hs τ];simp

theorem logistic_quantile {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (1+exp (-(mag t)))⁻¹ = (1+t)/2 := by
  have hplus : 0 < 1+t := by linarith [ht.1]
  have hminus : 0 < 1-t := by linarith [ht.2]
  rw [mag,neg_sub,Real.exp_sub,Real.exp_log hminus,Real.exp_log hplus]
  field_simp
  ring

end

section
open MeasureTheory ProbabilityTheory Set Real

def accepts (c : ℝ) : Set (ℝ × ℝ) := {x | |x.1+x.2| < c*|x.1-x.2|}

theorem accepts_open (c : ℝ) : IsOpen (accepts c) := by
  apply isOpen_lt <;> fun_prop

noncomputable def branch (b : Bool) (τ : ℝ) (w : ℝ × ℝ) :=
  if b then magnitude 1 τ w else -magnitude 1 τ w

theorem branch_meas (b : Bool) (τ : ℝ) : Measurable (branch b τ) := by
  cases b
  · exact (magnitude_meas 1 τ).neg
  · exact magnitude_meas 1 τ

theorem noisy_branches (τ : ℝ) :
    noisy 0 1 τ = avg (base.map (branch true τ)) (base.map (branch false τ)) := by
  unfold noisy centered magnitudeLaw
  rw [Measure.map_map (by fun_prop) (magnitude_meas 1 τ),
      Measure.map_map (by fun_prop) (magnitude_meas 1 τ)]
  simp [Function.comp_def]; rfl

theorem avg_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) (R : Measure β) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    (avg P Q).prod R = avg (P.prod R) (Q.prod R) := by
  simp only [avg,Measure.add_prod,Measure.prod_smul_left]

theorem prod_avg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q R : Measure β) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] :
    P.prod (avg Q R) = avg (P.prod Q) (P.prod R) := by
  simp only [avg,Measure.prod_add,Measure.prod_smul_right]

noncomputable def pairMap (a b : Bool) (τ : ℝ) := Prod.map (branch a τ) (branch b τ)

noncomputable def branchEvent (a b : Bool) (c τ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (pairMap a b τ) ⁻¹' accepts c

theorem branchEvent_meas (a b : Bool) (c τ : ℝ) : MeasurableSet (branchEvent a b c τ) :=
  ((branch_meas a τ).prodMap (branch_meas b τ)) (accepts_open c).measurableSet

noncomputable def prob (a b : Bool) (c τ : ℝ) := (base.prod base).real (branchEvent a b c τ)

theorem paired (a b : Bool) (c τ : ℝ) :
    ((base.map (branch a τ)).prod (base.map (branch b τ))).real (accepts c) = prob a b c τ := by
  unfold prob branchEvent pairMap
  rw [Measure.map_prod_map _ _ (branch_meas _ _) (branch_meas _ _),measureReal_def,
    Measure.map_apply ((branch_meas _ _).prodMap (branch_meas _ _)) (accepts_open _).measurableSet]
  rfl

theorem coverage_two (c τ : ℝ) :
    ((noisy 0 1 τ).prod (noisy 0 1 τ)).real (accepts c) = (prob true true c τ + prob true false c τ)/2 := by
  have eq₁ : branchEvent false false c τ = branchEvent true true c τ := by
    ext x; let z := magnitude 1 τ x.1; let w := magnitude 1 τ x.2
    change abs (-z + -w) < c * abs (-z - -w) ↔ abs (z+w) < c * abs (z-w)
    rw [show -z + -w = -(z+w) by ring, show -z - -w= -(z-w) by ring, abs_neg, abs_neg]
  have eq₂ : branchEvent false true c τ = branchEvent true false c τ := by
    ext x; let z := magnitude 1 τ x.1; let w := magnitude 1 τ x.2
    change abs (-z + w) < c * abs (-z - w) ↔ abs (z+ -w) < c * abs (z- -w)
    rw [show -z+w= -(z+ -w) by ring, show -z-w= -(z- -w) by ring, abs_neg, abs_neg]
  letI (b : Bool) : IsProbabilityMeasure (base.map (branch b τ)) := Measure.isProbabilityMeasure_map (branch_meas b τ).aemeasurable
  rw [noisy_branches,avg_prod,avg_real,prod_avg,prod_avg,avg_real,avg_real]
  simp only [paired,prob,eq₁,eq₂]
  ring

theorem mag_pos {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < mag t := by
  simpa [mag] using mag_strict (show (0:ℝ) ∈ Ico 0 1 by simp) (show t ∈ Ico 0 1 from ⟨ht.1.le,ht.2⟩) ht.1

theorem sign_same_good {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hg : (x,y) ∈ goodRanks) : (mag x,mag y) ∈ accepts (37/3) := by
  have one {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (hh : s < poly t) :
      mag s < 17/20*mag t := by
    have hp := poly_bounds (t:=t) ⟨ht.1.le,ht.2.le⟩
    exact (mag_strict ⟨hs.1.le,hs.2⟩ ⟨hp.1,by linarith [hp.2,ht.2]⟩ hh).trans_le (poly_mag ⟨ht.1.le,ht.2⟩)
  have h₁ := mag_pos hx
  have h₂ := mag_pos hy
  change |mag x+mag y| < (37/3)*|mag x-mag y|
  rw [abs_of_pos (by linarith : 0 < mag x+mag y)]
  rcases hg with h|h
  · have H := one hy hx h
    rw [abs_of_pos (by linarith : 0 < mag x-mag y)]
    linarith
  · have H := one hx hy h
    rw [abs_of_neg (by linarith : mag x-mag y < 0)]
    linarith

theorem sign_opposite_good {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    (mag x,-mag y) ∈ accepts (37/3) := by
  have h₁ := mag_pos hx
  have h₂ := mag_pos hy
  change |mag x + -mag y| < 37/3 * |mag x - -mag y|
  rw [sub_neg_eq_add,abs_of_pos (by linarith : 0 < mag x+mag y),abs_lt]
  constructor <;> linarith

end

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

theorem rank_law : MeasurePreserving (Prod.map (Prod.fst : ℝ × ℝ → ℝ) Prod.fst)
    (base.prod base) (unif.prod unif) :=
  (measurePreserving_fst (μ:=unif) (ν:=gaussianReal 0 1)).prod (measurePreserving_fst (μ:=unif) (ν:=gaussianReal 0 1))

theorem same_and_opposite :
    2701/3000 ≤ prob true true (37/3) 0 ∧ 1 ≤ prob true false (37/3) 0 := by
  let f := Prod.map (Prod.fst : ℝ × ℝ → ℝ) (Prod.fst : ℝ × ℝ → ℝ)
  have hh : ∀ᵐ w ∂(base.prod base), w.1.1 ∈ Ioo (0:ℝ) 1 ∧ w.2.1 ∈ Ioo (0:ℝ) 1 :=
    rank_law.quasiMeasurePreserving.ae (((measurePreserving_fst (μ:=unif) (ν:=unif)).quasiMeasurePreserving.ae unif_range).and
      ((measurePreserving_snd (μ:=unif) (ν:=unif)).quasiMeasurePreserving.ae unif_range))
  constructor
  · have hs : f ⁻¹' goodRanks ≤ᵐ[base.prod base] branchEvent true true (37/3) 0 := by
      filter_upwards [hh] with w hw
      intro h
      change (branch true 0 w.1, branch true 0 w.2) ∈ accepts (37/3)
      simpa [branch,magnitude] using sign_same_good hw.1 hw.2 h
    rw [← goodRanks_area, measureReal_def, ← rank_law.measure_preimage goodRanks_meas.nullMeasurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  · have hs : (Set.univ : Set ((ℝ × ℝ) × (ℝ × ℝ))) ≤ᵐ[base.prod base] branchEvent true false (37/3) 0 := by
      filter_upwards [hh] with w hw
      intro _
      change (branch true 0 w.1, branch false 0 w.2) ∈ accepts (37/3)
      simpa [branch,magnitude] using sign_opposite_good hw.1 hw.2
    simpa [prob,measureReal_def] using ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)

theorem eventual_mass {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Set α) (A : ℕ → Set α) (c : ℝ) (hc : c < μ.real S)
    (h : ∀ x ∈ S, ∀ᶠ n in atTop, x ∈ A n) : ∀ᶠ n in atTop, c < μ.real (A n) := by
  let B := fun k : ℕ => ⋂ j, ⋂ (_ : k ≤ j), A j
  have hm : Monotone B := by
    intro k l hkl x hx
    simp only [B,mem_iInter] at *
    exact fun j hj => hx j (hkl.trans hj)
  have hS : S ⊆ ⋃ k, B k := by
    intro x hx
    obtain ⟨k,hk⟩ := eventually_atTop.1 (h x hx)
    simpa only [B,mem_iUnion,mem_iInter] using (show ∃ k, ∀ j, k ≤ j → x ∈ A j from ⟨k,hk⟩)
  have ht : Tendsto (fun k => μ.real (B k)) atTop (𝓝 (μ.real (⋃ k, B k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  filter_upwards [ht.eventually (lt_mem_nhds (hc.trans_le (measureReal_mono hS)))] with n hn
  exact hn.trans_le (measureReal_mono (by intro x hx; exact mem_iInter₂.1 hx n le_rfl : B n ⊆ A n))

noncomputable def scaleAt (n : ℕ) : ℝ := 1/(n+1:ℝ)

theorem branch_persistence (a b : Bool) (c q : ℝ) (h : q < prob a b c 0) :
    ∀ᶠ n in atTop, q < prob a b c (scaleAt n) := by
  apply eventual_mass (base.prod base) (branchEvent a b c 0) _ q h
  intro w hw
  have hc : Continuous (fun τ : ℝ => pairMap a b τ w) := by cases a <;> cases b <;> simp [pairMap,branch,magnitude] <;> constructor <;> fun_prop
  have ht : Tendsto (fun n => pairMap a b (scaleAt n) w) atTop (𝓝 (pairMap a b 0 w)) :=
    hc.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact ht.eventually ((accepts_open c).mem_nhds hw)

theorem overcoverage :
    ∀ᶠ n in atTop, 19/20 < ((noisy 0 1 (scaleAt n)).prod (noisy 0 1 (scaleAt n))).real (accepts (37/3)) := by
  obtain ⟨hs,ho⟩ := same_and_opposite
  filter_upwards [branch_persistence true true (37/3) (18005/20000) (by linarith),
    branch_persistence true false (37/3) (19999/20000) (by linarith)] with n h₁ h₂
  rw [coverage_two]
  linarith

end

section
open Real Filter MeasureTheory ProbabilityTheory Set

theorem student_quantile : 1/2+arctan studentOne95/π = 39/40 := by
  rw [studentOne95, ← tan_pi_div_two_sub, arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  ring

theorem student_bound : 37/3 < studentOne95 := by
  let x := π/40
  have hx : 0 < x := by dsimp [x]; positivity
  have hu : x < 79/1000 := by dsimp [x]; linarith [pi_lt_d2]
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by dsimp [x]; linarith [pi_pos])
  change 37/3 < (tan x)⁻¹
  rw [Real.tan_eq_sin_div_cos, inv_div, lt_div_iff₀ hs]
  nlinarith [sin_le hx.le,one_sub_sq_div_two_le_cos (x:=x),
    mul_nonneg (sub_nonneg.mpr hu.le) (show 0 ≤ 79/1000+x by linarith)]

theorem se_formula (x y : ℝ) : seTwo x y = |x-y|/2 := by
  rw [seTwo, show ((x-meanTwo x y)^2+(y-meanTwo x y)^2)/2 = ((x-y)/2)^2 by unfold meanTwo;ring,
    sqrt_sq_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem inclusion : accepts (37/3) ⊆ studentCovers studentOne95 := by
  rintro ⟨x,y⟩ h
  change |x+y| < (37/3)*|x-y| at h
  have hh := h.trans_le (mul_le_mul_of_nonneg_right student_bound.le (abs_nonneg (x-y)))
  rw [abs_lt] at hh
  change meanTwo x y - studentOne95*seTwo x y ≤ 0 ∧ 0 ≤ meanTwo x y + studentOne95*seTwo x y
  rw [meanTwo,se_formula]
  constructor <;> linarith [hh.1,hh.2]

theorem student_counterexample : ∃ τ : ℝ, 0 < τ ∧
    19/20 < ((noisy 0 1 τ).prod (noisy 0 1 τ)).real (studentCovers studentOne95) := by
  obtain ⟨n, hn⟩ := overcoverage.exists
  exact ⟨scaleAt n,by unfold scaleAt; positivity, hn.trans_le (measureReal_mono inclusion)⟩

end

section
open MeasureTheory ProbabilityTheory Set Real

theorem closed_coverage (n : ℕ) (u s τ : ℝ) (hs : 0 < s) (l r : Fin n) :
    (Measure.pi (fun _ : Fin n => noisy u s τ)).real {x | ordered x l ≤ u ∧ u ≤ ordered x r} =
      ∑ j ∈ Finset.Ioc l.val r.val, (n.choose j : ℝ)*(1/2)^n := by
  rw [← coverage n (noisy u s τ) u (half_noisy u s τ hs)]
  apply measureReal_congr
  have hn : ∀ᵐ y ∂(noisy u s τ), y ≠ u := by
    apply ae_iff.2
    simpa using noisy_no_tie u s τ hs
  have hall : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => noisy u s τ)), ∀ i, x i ≠ u :=
    ae_all_iff.2 fun i => (measurePreserving_eval (μ:=fun _ : Fin n => noisy u s τ) i).quasiMeasurePreserving.ae hn
  filter_upwards [hall] with x hx
  change (ordered x l ≤ u ∧ u ≤ ordered x r) = (ordered x l < u ∧ u ≤ ordered x r)
  rw [le_iff_lt_or_eq]; simp [ordered, hx]

theorem example_coverage (u s τ : ℝ) (hs : 0 < s) :
    (Measure.pi (fun _ : Fin 12 => noisy u s τ)).real {x | ordered x 2 ≤ u ∧ u ≤ ordered x 9} = 1969/2048 := by
  rw [closed_coverage 12 u s τ hs]
  change ∑ j ∈ Finset.Ioc (2:ℕ) 9, (Nat.choose 12 j:ℝ)*(1/2)^12 = _
  rw [show Finset.Ioc (2:ℕ) 9 = {3,4,5,6,7,8,9} by decide]
  norm_num [Nat.choose]

theorem endpoints : ordered observations 2 = 82/100 ∧ ordered observations 9 = 214/100 := by
  have hm : Monotone hundredths := by
    change ∀ (i j : Fin 12), i ≤ j → hundredths i ≤ hundredths j
    decide
  have hh : Monotone observations := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast hm hij
  have hs := Tuple.sort_eq_refl_iff_monotone.mpr hh
  simp only [ordered,hs,Equiv.refl_apply]
  constructor
  · change (↑(hundredths 2) : ℝ)/100 = 82/100
    rw [show hundredths 2 = 82 by decide]; norm_num
  · change (↑(hundredths 9) : ℝ)/100 = 214/100
    rw [show hundredths 9 = 214 by decide]; norm_num

theorem example_coverage99 (u s τ : ℝ) (hs : 0 < s) :
    (Measure.pi (fun _ : Fin 12 => noisy u s τ)).real {x | ordered x 1 ≤ u ∧ u ≤ ordered x 10} = 2035/2048 := by
  rw [closed_coverage 12 u s τ hs]
  change ∑ j ∈ Finset.Ioc (1:ℕ) 10, (Nat.choose 12 j:ℝ)*(1/2)^12 = _
  rw [show Finset.Ioc (1:ℕ) 10 = {2,3,4,5,6,7,8,9,10} by decide]
  norm_num [Nat.choose]

end

section
open MeasureTheory ProbabilityTheory Set Real

theorem signed_quantiles {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (1+exp (-(mag t)))⁻¹ = (1+t)/2 ∧ (1+exp (mag t))⁻¹ = (1-t)/2 := by
  refine ⟨logistic_quantile ht,?_⟩
  have hp : 0 < 1+t := by linarith [ht.1]
  have hm : 0 < 1-t := by linarith [ht.2]
  rw [mag,exp_sub,exp_log hp,exp_log hm]
  field_simp
  ring

end

end OMA.S_mo_256536

open OMA.S_mo_256536 MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_256536.main := by
  exact ⟨fun _ ht => signed_quantiles ht, additive_representation, mean_noisy, closed_coverage,
    fun u s τ hs => ⟨example_coverage u s τ hs,example_coverage99 u s τ hs⟩, endpoints,
    by constructor <;> norm_num, student_quantile, student_counterexample⟩
