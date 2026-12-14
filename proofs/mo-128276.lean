import OMAStatements.S_mo_128276

/-!
# Brownian paths that pass every smooth test

Gaussian scaling gives P(|W(t)| ≤ M t) → 0 as t decreases to zero. Choose
times tₖ with P(|W(tₖ)| ≤ k tₖ) bounded by a summable sequence.
Borel–Cantelli implies that the closed sets of zero-start paths with
|f(tₖ)| ≥ k tₖ for every k ≥ N increase to full probability. Such a path
has no finite right derivative at zero. Add the zero path, or all
zero-start members of a closed target F, to obtain nonempty closed test
events that violate the bound. The positive result uses openness and
closedness to pass from convergence of path pairs to event inclusion.
-/

noncomputable section
namespace OMA.S_mo_128276

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

theorem smallBall_scale {r : ℝ} (hr : 0 < r) (M : ℝ) :
    gaussianReal 0 (NNReal.mk (r^2) (sq_nonneg r)) {x : ℝ | |x| ≤ M*r^2} =
      gaussianReal 0 1 {z : ℝ | |z| ≤ M*r} := by
  have hmap := gaussianReal_map_const_mul (μ:=0) (v:=1) r
  simp only [mul_zero,mul_one] at hmap
  rw [← hmap,Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext z
  change |r*z| ≤ M*r^2 ↔ |z| ≤ M*r
  rw [abs_mul,abs_of_pos hr,show M*r^2 = r*(M*r) by ring,mul_le_mul_iff_right₀ hr]

end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

def radius (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

def moment (n : ℕ) := NNReal.mk ((radius n)^2) (sq_nonneg _)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem smallBall_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun n => P {ω | |B (moment n) ω| ≤ M*(radius n)^2}) atTop (𝓝 0) := by
  let N := gaussianReal 0 1
  let S (n : ℕ) := {z : ℝ | |z| ≤ M*radius n}
  have hh (n : ℕ) : P {ω | |B (moment n) ω| ≤ M*(radius n)^2} = N (S n) :=
    ((hB.hasLaw_eval _).measure_eq (measurableSet_le (by fun_prop) measurable_const)).trans
      (smallBall_scale (radius_pos n) M)
  simp_rw [hh]
  have hanti : Antitone S := by
    intro i j hij x hx
    exact le_trans hx (mul_le_mul_of_nonneg_left (by unfold radius; gcongr) hM)
  have hinter : (⋂ n, S n) = {0} := by
    ext x; simp only [mem_iInter,mem_singleton_iff]
    constructor
    · intro h
      have lim : Tendsto (fun n => M*radius n) atTop (𝓝 0) := by simpa using radius_zero.const_mul M
      exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds lim h) (abs_nonneg _))
    · rintro rfl n
      change |(0:ℝ)| ≤ M*radius n
      simpa only [abs_zero] using mul_nonneg hM (radius_pos n).le
  have ht := tendsto_measure_iInter_atTop (μ:=N) (s:=S)
    (fun _ => (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩
  have hz : N {(0:ℝ)} = 0 := (gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)) (by simp)
  rw [hinter,hz] at ht
  exact ht

end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

theorem diagonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    ∃ j : ℕ → ℕ, (∀ k, k ≤ j k) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, (k:ℝ) * (radius (j k))^2 < |B (moment (j k)) ω| := by
  have H (k : ℕ) : ∃ n : ℕ, k ≤ n ∧
      P {ω | |B (moment n) ω| ≤ (k:ℝ)*(radius n)^2} ≤ (2⁻¹ : ℝ≥0∞)^k := by
    have ev := (smallBall_limit hB (M:=(k:ℝ)) (by positivity)).eventually
      (gt_mem_nhds (show (0:ℝ≥0∞) < (2⁻¹ : ℝ≥0∞)^k from pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))))
    obtain ⟨n,hn,hp⟩ := ((eventually_ge_atTop k).and ev).exists
    exact ⟨n,hn,hp.le⟩
  choose j hj hb using H
  let A (k : ℕ) := {ω | |B (moment (j k)) ω| ≤ (k:ℝ)*(radius (j k))^2}
  have hsmall : ∑' k, P (A k) ≠ ∞ := ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; simp)
    (ENNReal.tsum_le_tsum hb)
  refine ⟨j,hj,?_⟩
  filter_upwards [ae_eventually_notMem hsmall] with ω hω
  filter_upwards [hω] with k hk
  exact lt_of_not_ge hk

end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

def rough (j : ℕ → ℕ) (N : ℕ) : Set Path :=
  started ∩ ⋂ k ≥ N, {f : Path | (k:ℝ)*(radius (j k))^2 ≤ |f (moment (j k))|}

theorem started_closed : IsClosed started := isClosed_eq (continuous_eval_const (0:ℝ≥0)) continuous_const

theorem rough_closed (j : ℕ → ℕ) (N : ℕ) : IsClosed (rough j N) :=
  started_closed.inter (isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_eval_const (moment (j k))).abs)

theorem rough_mono (j : ℕ → ℕ) : Monotone (rough j) := by
  intro a b hab f hf
  exact ⟨hf.1,mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hf.2 k (le_trans hab hk)⟩

theorem rough_nondiff {j : ℕ → ℕ} (hj : ∀ k, k ≤ j k) {N : ℕ} {f : Path}
    (hf : f ∈ rough j N) : ¬ rightDifferentiable f := by
  intro hd
  have hz : f 0 = 0 := hf.1
  obtain ⟨c,hc⟩ := Asymptotics.isBigO_iff.mp (DifferentiableWithinAt.isBigO_sub hd)
  have ht : Tendsto (fun k => (radius (j k))^2) atTop (𝓝 (0:ℝ)) := by
    simpa using (radius_zero.comp (tendsto_atTop_mono hj tendsto_id)).pow 2
  have hw : Tendsto (fun k => (radius (j k))^2) atTop (𝓝[Ici 0] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun k => show (0:ℝ) ≤ (radius (j k))^2 from sq_nonneg _⟩
  have large : ∀ᶠ k : ℕ in atTop, c < (k:ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c)
  obtain ⟨k,⟨hN,hk⟩,h⟩ := (((eventually_ge_atTop N).and large).and (hw.eventually hc)).exists
  have hco : ((radius (j k))^2).toNNReal = moment (j k) := by
    ext; simp [moment,Real.coe_toNNReal, sq_nonneg]
  simp only [Real.toNNReal_zero,hz,sub_zero,Real.norm_eq_abs,hco,abs_of_nonneg (sq_nonneg (radius (j k)))] at h
  have hb : (k:ℝ)*(radius (j k))^2 ≤ |f (moment (j k))| := mem_iInter₂.mp hf.2 k hN
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hk (sq_pos_of_pos (radius_pos _)))) (hb.trans h)

end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

theorem rough_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → Path)
    (hW : IsPreBrownianReal (fun t ω => W ω t) P) :
    ∃ j : ℕ → ℕ, (∀ k, k ≤ j k) ∧
      Tendsto (fun N => P (W ⁻¹' rough j N)) atTop (𝓝 1) := by
  haveI : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨j,hj,hw⟩ := diagonal hW
  refine ⟨j,hj,?_⟩
  let S (n : ℕ) := W ⁻¹' rough j n
  have hm : Monotone S := fun _ _ h => preimage_mono (rough_mono j h)
  have hmass : (⋃ n, S n) =ᵐ[P] univ := by
    filter_upwards [hW.eval_zero_ae_eq_zero,hw] with ω h0 htail
    obtain ⟨N,hN⟩ := eventually_atTop.mp htail
    have hmem : ω ∈ S N := ⟨h0,mem_iInter₂.mpr fun k hk => (hN k hk).le⟩
    exact propext ⟨fun _ => True.intro,fun _ => mem_iUnion.mpr ⟨N,hmem⟩⟩
  have hh := tendsto_measure_iUnion_atTop (μ:=P) hm
  rw [measure_congr hmass,measure_univ] at hh
  exact hh

theorem obstruction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → Path)
    (hW : IsPreBrownianReal (fun t ω => W ω t) P) (F : Set Path) (hF : IsClosed F)
    (hp : P (W ⁻¹' F) < 1) :
    ∃ E : Set Path, IsClosed E ∧ F ∩ started ⊆ E ∧
      (∀ f ∈ E, rightDifferentiable f → f ∈ F ∧ reconstruct f = f) ∧
      P (W ⁻¹' F) < P (W ⁻¹' E) := by
  obtain ⟨j,hj,hlim⟩ := rough_probability W hW
  obtain ⟨N,hN⟩ := (hlim.eventually (lt_mem_nhds hp)).exists
  refine ⟨rough j N ∪ (F ∩ started),(rough_closed j N).union (hF.inter started_closed),
    subset_union_right,?_,hN.trans_le (measure_mono (preimage_mono subset_union_left))⟩
  intro f hf hd
  rcases hf with bad|good
  · exact False.elim (rough_nondiff hj bad hd)
  · refine ⟨good.1,?_⟩
    ext t
    change f t - f 0 = f t
    rw [show f 0 = 0 from good.2,sub_zero]

theorem full_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → Path)
    (hW : IsPreBrownianReal (fun t ω => W ω t) P) (F : Set Path) :
    (∀ E : Set Path, IsClosed E →
       (∀ f ∈ E, rightDifferentiable f → reconstruct f ∈ F) →
       P (W ⁻¹' E) ≤ P (W ⁻¹' F)) ↔ P (W ⁻¹' F) = 1 := by
  haveI : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  constructor
  · intro h
    apply le_antisymm (prob_le_one) (le_of_not_gt ?_)
    intro hh
    obtain ⟨j,hj,hlim⟩ := rough_probability W hW
    obtain ⟨N,hN⟩ := (hlim.eventually (lt_mem_nhds hh)).exists
    exact hN.not_ge (h _ (rough_closed j N) (fun _ hf hd => False.elim (rough_nondiff hj hf hd)))
  · intro he E _ _
    rw [he]
    exact prob_le_one

end

section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

theorem zero_path_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → Path)
    (hW : IsPreBrownianReal (fun t ω => W ω t) P) :
    P (W ⁻¹' {(0 : Path)}) = 0 := by
  have hsub : W ⁻¹' {(0 : Path)} ⊆ (fun ω => W ω 1) ⁻¹' {(0 : ℝ)} := by
    intro ω h
    change W ω = 0 at h
    simp [h]
  have hn : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
    (gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) (by simp)
  apply le_antisymm _ (bot_le)
  calc
    _ ≤ _ := measure_mono hsub
    _ = _ := (hW.hasLaw_eval 1).measure_eq (measurableSet_singleton (0 : ℝ))
    _ = 0 := hn

theorem zero_example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → Path)
    (hW : IsPreBrownianReal (fun t ω => W ω t) P) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ E : Set Path, IsClosed E ∧ (0 : Path) ∈ E ∧
      (∀ f ∈ E, rightDifferentiable f → f = 0) ∧ a < P (W ⁻¹' E) := by
  obtain ⟨j,hj,hlim⟩ := rough_probability W hW
  obtain ⟨N,hN⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
  refine ⟨rough j N ∪ {(0 : Path)}, (rough_closed j N).union isClosed_singleton,
    Or.inr rfl, ?_, hN.trans_le (measure_mono (preimage_mono subset_union_left))⟩
  intro f hf hd
  rcases hf with hr | hz
  · exact False.elim (rough_nondiff hj hr hd)
  · exact hz

theorem approximation_rule {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X W : Ω → Path) (T : Path → Path) (S : Path → Prop) (E F : Set Path)
    (hE : IsOpen E) (hF : IsClosed F) (htest : ∀ f ∈ E, S f → T f ∈ F)
    (happrox : ∀ᵐ ω ∂P, ∃ x : ℕ → Path, (∀ n, S (x n)) ∧
      Tendsto x atTop (𝓝 (X ω)) ∧ Tendsto (T ∘ x) atTop (𝓝 (W ω))) :
    P (X ⁻¹' E) ≤ P (W ⁻¹' F) := by
  apply measure_mono_ae
  filter_upwards [happrox] with ω h
  intro hx
  obtain ⟨x,hs,hl,ht⟩ := h
  apply hF.mem_of_tendsto ht
  filter_upwards [hl.eventually (hE.mem_nhds hx)] with n hn
  exact htest _ hn (hs n)

theorem integral_identity {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ≥0) :
    (∫ u in (0:ℝ)..(t:ℝ), deriv g u) = g t - g 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => ((hg.differentiable (by simp)) u).hasDerivAt)
    ((hg.continuous_deriv (by simp)).intervalIntegrable _ _)

theorem complete_result :
    (∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → ∀ t : ℝ≥0,
      (∫ u in (0:ℝ)..(t:ℝ), deriv g u) = g t - g 0) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → Path),
      IsPreBrownianReal (fun t ω => W ω t) P →
      (∀ F : Set Path,
        (∀ E : Set Path, IsClosed E →
          (∀ f ∈ E, rightDifferentiable f → reconstruct f ∈ F) →
          P (W ⁻¹' E) ≤ P (W ⁻¹' F)) ↔ P (W ⁻¹' F) = 1) ∧
      (∀ F : Set Path, IsClosed F → P (W ⁻¹' F) < 1 →
        ∃ E : Set Path, IsClosed E ∧ F ∩ started ⊆ E ∧
          (∀ f ∈ E, rightDifferentiable f → f ∈ F ∧ reconstruct f = f) ∧
          P (W ⁻¹' F) < P (W ⁻¹' E)) ∧
      P (W ⁻¹' {(0 : Path)}) = 0 ∧
      (∀ a : ℝ≥0∞, a < 1 → ∃ E : Set Path, IsClosed E ∧ (0 : Path) ∈ E ∧
        (∀ f ∈ E, rightDifferentiable f → f = 0) ∧ a < P (W ⁻¹' E))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X W : Ω → Path)
      (T : Path → Path) (S : Path → Prop) (E F : Set Path),
      IsOpen E → IsClosed F → (∀ f ∈ E, S f → T f ∈ F) →
      (∀ᵐ ω ∂P, ∃ x : ℕ → Path, (∀ n, S (x n)) ∧
        Tendsto x atTop (𝓝 (X ω)) ∧ Tendsto (T ∘ x) atTop (𝓝 (W ω))) →
      P (X ⁻¹' E) ≤ P (W ⁻¹' F)) := by
  refine ⟨fun _ hg => integral_identity hg, ?_, fun P X W T S E F => approximation_rule P X W T S E F⟩
  intro Ω _ P W hW
  exact ⟨full_iff W hW,obstruction W hW,zero_path_null W hW,fun _ ha => zero_example W hW ha⟩

end

end OMA.S_mo_128276

theorem OMA.solution : type_of% @OMA.S_mo_128276.main :=
  OMA.S_mo_128276.complete_result
