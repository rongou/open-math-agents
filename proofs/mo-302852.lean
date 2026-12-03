import OMAStatements.S_mo_302852

open Real MeasureTheory Set Filter OMA.S_mo_302852
open scoped Topology RealInnerProductSpace

namespace OMA.X_mo_302852

abbrev I (n : ℕ) := Fin (n+1)
variable {d n : ℕ}

noncomputable def low (s : I n → ℝ) := Finset.univ.inf' Finset.univ_nonempty s
noncomputable def scores (X : I n → Space d) (w : I n → ℝ) (y : Space d) (i : I n) :=
  ‖y-X i‖^2 - w i
noncomputable def score (X : I n → Space d) (w : I n → ℝ) (y : Space d) :=
  low (scores X w y)
noncomputable def dual (ν : Measure (Space d)) (p : I n → ℝ) (X : I n → Space d)
    (w : I n → ℝ) := (∫ y, score X w y ∂ν) + ∑ i, p i*w i

lemma low_le (s : I n → ℝ) (i : I n) : low s ≤ s i := Finset.inf'_le _ (Finset.mem_univ i)
lemma low_attain (s : I n → ℝ) : ∃ i, low s = s i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty s
  exact ⟨i,hi⟩

lemma low_change {s t : I n → ℝ} {C : ℝ} (h : ∀ i, |s i-t i| ≤ C) :
    |low s-low t| ≤ C := by
  obtain ⟨i,hi⟩ := low_attain s
  obtain ⟨j,hj⟩ := low_attain t
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h i)).1,low_le t i],
    by linarith [(abs_le.mp (h j)).2,low_le s j]⟩

lemma low_shift (s : I n → ℝ) (r : ℝ) : low (fun i => s i+r) = low s+r := by
  obtain ⟨i,hi⟩ := low_attain (fun i => s i+r)
  obtain ⟨j,hj⟩ := low_attain s
  linarith [low_le s i,low_le (fun i => s i+r) j]

lemma low_eq_iff (X : I n → Space d) (w : I n → ℝ) (i : I n) (y : Space d) :
    y ∈ cell X w i ↔ scores X w y i = score X w y := by
  change (∀ j, scores X w y i ≤ scores X w y j) ↔ _
  obtain ⟨j,hj⟩ := low_attain (scores X w y)
  constructor
  · exact fun h => le_antisymm (by change _ ≤ low _; rw [hj]; exact h j) (low_le _ _)
  · intro h j
    rw [h]
    exact low_le _ _

lemma cont_score (X : I n → Space d) (w : I n → ℝ) : Continuous (score X w) := by
  unfold score low scores
  exact Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => by fun_prop)

lemma measurable_cell (X : I n → Space d) (w : I n → ℝ) (i : I n) : MeasurableSet (cell X w i) := by
  have he : cell X w i = {y | scores X w y i = score X w y} := Set.ext (low_eq_iff X w i)
  rw [he]
  exact measurableSet_eq_fun (by unfold scores; fun_prop) (cont_score _ _).measurable

lemma null_hyperplane (ν : Measure (Space d)) (hν : ν ≪ volume) (v : Space d) (hv : v ≠ 0)
    (c : ℝ) : ν {y : Space d | ⟪v,y⟫ = c} = 0 := by
  let f := (innerSL ℝ v).toLinearMap
  let H := (affineSpan ℝ ({c} : Set ℝ)).comap f.toAffineMap
  have hmem (y : Space d) : y ∈ H ↔ ⟪v,y⟫ = c := by
    rw [AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton]
    rfl
  have htop : H ≠ ⊤ := by
    intro h
    have all (y : Space d) : ⟪v,y⟫ = c := (hmem y).mp (by simp [h])
    have h₀ := all 0
    have h₁ := all v
    simp [real_inner_self_eq_norm_sq] at h₀ h₁
    exact hv (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
  apply hν
  rw [show {y : Space d | ⟪v,y⟫ = c} = (H : Set (Space d)) from Set.ext (fun y => (hmem y).symm)]
  exact Measure.addHaar_affineSubspace volume H htop

lemma unique_ae (ν : Measure (Space d)) (hν : ν ≪ volume) (X : I n → Space d)
    (hX : Function.Injective X) (w : I n → ℝ) :
    ∀ᵐ y ∂ν, Function.Injective (scores X w y) := by
  have h (i j : I n) (hij : i ≠ j) : ∀ᵐ y ∂ν, scores X w y i ≠ scores X w y j := by
    let c := (‖X i‖^2-‖X j‖^2-w i+w j)/2
    have hz := null_hyperplane ν hν (X i-X j) (sub_ne_zero.mpr (hX.ne hij)) c
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro y hy
    have h' : scores X w y i = scores X w y j := not_not.mp hy
    unfold scores at h'
    rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_comm (X i) y,real_inner_comm (X j) y] at h'
    change ⟪X i-X j,y⟫ = c
    rw [inner_sub_left]
    dsimp [c]
    linarith
  have hh (i j : I n) : ∀ᵐ y ∂ν, scores X w y i = scores X w y j → i=j := by
    by_cases hi : i=j
    · exact .of_forall fun _ _ => hi
    · filter_upwards [h i j hi] with y hy he
      exact (hy he).elim
  filter_upwards [(ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i))] with y hy
  exact fun i j he => hy i j he

lemma int_cost (ν : Measure (Space d)) [IsFiniteMeasure ν] {R : ℝ}
    (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (x : Space d) : Integrable (fun y => ‖y-x‖^2) ν := by
  apply Integrable.of_bound (by fun_prop) ((|R|+‖x‖)^2)
  filter_upwards [hR] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [le_abs_self R])) _

lemma int_score (ν : Measure (Space d)) [IsFiniteMeasure ν] {R : ℝ}
    (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (X : I n → Space d) (w : I n → ℝ) : Integrable (score X w) ν := by
  have hi (i : I n) : Integrable (fun y => |scores X w y i|) ν :=
    ((int_cost ν hR (X i)).sub (integrable_const (w i))).abs
  apply (integrable_finsetSum _ (fun i _ => hi i)).mono' (cont_score _ _).aestronglyMeasurable
  filter_upwards with y
  obtain ⟨i,he⟩ := low_attain (scores X w y)
  change |low (scores X w y)| ≤ _
  rw [he]
  exact Finset.single_le_sum (f := fun j => |scores X w y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma score_lip (X : I n → Space d) (v w : I n → ℝ) (y : Space d) :
    |score X v y-score X w y| ≤ ‖v-w‖ := by
  apply low_change
  intro i
  simp only [scores,sub_sub_sub_cancel_left,abs_sub_comm (w i) (v i)]
  exact norm_le_pi_norm (v-w) i

lemma cont_dual (ν : Measure (Space d)) [IsProbabilityMeasure ν] {R : ℝ}
    (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (p : I n → ℝ) (X : I n → Space d) : Continuous (dual ν p X) := by
  have hl : LipschitzWith 1 (fun w : I n → ℝ => ∫ y, score X w y ∂ν) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    rw [← integral_sub (int_score ν hR X v) (int_score ν hR X w)]
    apply (abs_integral_le_integral_abs).trans
    have hh := integral_mono_of_nonneg (μ := ν) (f := fun y => |score X v y-score X w y|)
      (g := fun _ => ‖v-w‖) (.of_forall fun _ => abs_nonneg _) (integrable_const _)
      (.of_forall fun y => score_lip X v w y)
    simpa using hh
  exact hl.continuous.add (by fun_prop)

end OMA.X_mo_302852

namespace OMA.X_mo_302852
variable {d n : ℕ}

lemma dual_shift (ν : Measure (Space d)) [IsProbabilityMeasure ν] {R : ℝ} (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (p : I n → ℝ) (hp : ∑ i, p i = 1) (X : I n → Space d) (w : I n → ℝ) (r : ℝ) :
    dual ν p X (fun i => w i-r) = dual ν p X w := by
  have he (y : Space d) : score X (fun i => w i-r) y = score X w y+r := by
    unfold score scores
    simp_rw [show ∀ i, ‖y-X i‖^2-(w i-r) = (‖y-X i‖^2-w i)+r by intro i; ring]
    exact low_shift _ _
  unfold dual
  simp_rw [he,mul_sub]
  rw [integral_add (int_score ν hR X w) (integrable_const _),Finset.sum_sub_distrib,← Finset.sum_mul,hp]
  simp
  <;> ring

lemma dual_max (ν : Measure (Space d)) [IsProbabilityMeasure ν] {R : ℝ} (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (p : I n → ℝ) (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) (X : I n → Space d) :
    ∃ w : I n → ℝ, ∀ v, dual ν p X v ≤ dual ν p X w := by
  let c (i : I n) := ∫ y, ‖y-X i‖^2 ∂ν
  let C := ∑ i, c i
  have hc (i : I n) : 0 ≤ c i := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hc i)
  let K := Icc (fun i => -C/p i) (0:I n → ℝ)
  have h₀ : (0 : I n → ℝ) ∈ K := ⟨fun i => div_nonpos_of_nonpos_of_nonneg (by linarith) (hp i).le,le_rfl⟩
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ (cont_dual ν hR p X).continuousOn
  refine ⟨w,fun v => ?_⟩
  rcases le_or_gt (dual ν p X v) (dual ν p X 0) with hv|hv
  · exact hv.trans ((isMaxOn_iff.mp hmax) 0 h₀)
  let M := Finset.univ.sup' Finset.univ_nonempty v
  let V (i : I n) := v i-M
  have hV (i : I n) : V i ≤ 0 := sub_nonpos.mpr (Finset.le_sup' v (Finset.mem_univ i))
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty v
  have hz : V j = 0 := sub_eq_zero.mpr hj.symm
  have hD₀ : 0 ≤ dual ν p X 0 := by
    unfold dual
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    apply integral_nonneg
    intro y
    obtain ⟨j,hj⟩ := low_attain (scores X 0 y)
    change 0 ≤ low (scores X 0 y)
    rw [hj]
    simp [scores]
  have hpos : 0 ≤ dual ν p X V := by rw [dual_shift ν hR p hp₁ X v M]; linarith
  have hI : (∫ y, score X V y ∂ν) ≤ C := by
    apply le_trans _ (Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_univ j))
    apply integral_mono (int_score ν hR X V) (int_cost ν hR (X j))
    intro y
    change low (scores X V y) ≤ _
    calc
      _ ≤ scores X V y j := low_le _ j
      _ = _ := by simp [scores,hz]
  have hK : V ∈ K := by
    refine ⟨fun i => ?_,hV⟩
    have hsum : (∑ l, p l*V l) ≤ p i*V i :=
      by
        have hh := Finset.single_le_sum (f := fun l => -(p l*V l))
          (fun l _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp _).le (hV _))) (Finset.mem_univ i)
        simpa [Finset.sum_neg_distrib] using hh
    apply (div_le_iff₀ (hp i)).mpr
    unfold dual at hpos
    nlinarith
  exact (dual_shift ν hR p hp₁ X v M).symm.le.trans ((isMaxOn_iff.mp hmax) V hK)

def line (w : I n → ℝ) (i : I n) (t : ℝ) (j : I n) := if j=i then w j+t else w j

lemma line_zero (w : I n → ℝ) (i : I n) : line w i 0 = w := by
  funext j
  simp [line]

lemma line_deriv (X : I n → Space d) (w : I n → ℝ) (i : I n) (y : Space d)
    (huniq : Function.Injective (scores X w y)) :
    HasDerivAt (fun t => score X (line w i t) y)
      ((cell X w i).indicator (fun _ => (-1:ℝ)) y) 0 := by
  obtain ⟨j,hj⟩ := low_attain (scores X w y)
  have he (l : I n) : Continuous (fun t => scores X (line w i t) y l) := by
    by_cases h : l=i <;> simp [scores,line,h] <;> fun_prop
  have ev (l : I n) : ∀ᶠ t in 𝓝 (0:ℝ), scores X (line w i t) y j ≤ scores X (line w i t) y l := by
    by_cases h : j=l
    · exact .of_forall fun _ => h ▸ le_rfl
    · apply Filter.Eventually.mono ((he j).continuousAt.eventually_lt (he l).continuousAt ?_) (fun _ => le_of_lt)
      rw [line_zero]
      exact lt_of_le_of_ne (hj ▸ low_le (scores X w y) l) (huniq.ne h)
  have heq : (fun t => score X (line w i t) y) =ᶠ[𝓝 0] (fun t => scores X (line w i t) y j) := by
    filter_upwards [Filter.eventually_all.mpr ev] with t ht
    exact ((low_eq_iff X _ j y).mp ht).symm
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  by_cases h : j=i
  · subst j
    have hc := (low_eq_iff X w i y).mpr hj.symm
    simp only [Set.indicator_of_mem hc,scores,line,if_pos rfl]
    simpa using (((hasDerivAt_id (0:ℝ)).const_add (w i)).const_sub (‖y-X i‖^2))
  · have hc : y ∉ cell X w i := fun hy => h (huniq (hj.symm.trans ((low_eq_iff X w i y).mp hy).symm))
    simp only [Set.indicator_of_notMem hc,scores,line,if_neg h]
    exact hasDerivAt_const _ _

lemma balanced (ν : Measure (Space d)) [IsProbabilityMeasure ν] (hν : ν ≪ volume) {R : ℝ}
    (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (p : I n → ℝ) (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (X : I n → Space d) (hX : Function.Injective X) :
    ∃ w : I n → ℝ, ∀ i, ν (cell X w i) = ENNReal.ofReal (p i) := by
  obtain ⟨w,hw⟩ := dual_max ν hR p hp hp₁ X
  refine ⟨w,fun i => ?_⟩
  let F (t : ℝ) (y : Space d) := score X (line w i t) y
  let D := cell X w i
  have hD : MeasurableSet D := measurable_cell _ _ _
  have hl (y : Space d) : LipschitzOnWith 1 (fun t => F t y) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    apply low_change
    intro j
    by_cases h : j=i <;> simp [scores,line,h,abs_sub_comm]
  have hd := hasDerivAt_integral_of_dominated_loc_of_lip (μ := ν) (F := F) (x₀ := (0:ℝ))
    (bound := fun _ => (1:ℝ)) (s := univ) Filter.univ_mem
    (.of_forall fun t => (cont_score X _).aestronglyMeasurable) (int_score ν hR X _)
    ((stronglyMeasurable_const.indicator hD).aestronglyMeasurable :
      AEStronglyMeasurable (D.indicator (fun _ => (-1:ℝ))) ν)
    (.of_forall fun y => by simpa using hl y) (integrable_const _)
    ((unique_ae ν hν X hX w).mono (fun y hy => line_deriv X w i y hy))
  have hsum (t : ℝ) : (∑ j, p j*line w i t j) = (∑ j, p j*w j)+p i*t := by
    have hh (j : I n) : p j*line w i t j = p j*w j + (if j=i then p j*t else 0) := by
      by_cases h : j=i <;> simp [line,h,mul_add]
    simp_rw [hh,Finset.sum_add_distrib]
    simp
  have htot : HasDerivAt (fun t => dual ν p X (line w i t))
      ((∫ y, D.indicator (fun _ => (-1:ℝ)) y ∂ν)+p i) 0 := by
    unfold dual
    simp_rw [hsum]
    simpa only [F,Pi.add_def,id_eq,mul_one] using hd.2.add (((hasDerivAt_id (0:ℝ)).const_mul (p i)).const_add (∑ j, p j*w j))
  have hm : IsLocalMax (fun t => dual ν p X (line w i t)) 0 := by
    exact .of_forall fun t => by dsimp only; rw [line_zero]; exact hw _
  have hzero := hm.hasDerivAt_eq_zero htot
  rw [integral_indicator_const _ hD] at hzero
  simp only [Measure.real,smul_eq_mul,mul_neg,mul_one] at hzero
  have hh : (ν D).toReal = p i := by linarith
  rw [← hh,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end OMA.X_mo_302852

namespace OMA.X_mo_302852
variable {d n : ℕ}

lemma restrictions_sum (ν : Measure (Space d)) (hν : ν ≪ volume) (X : I n → Space d)
    (hX : Function.Injective X) (w : I n → ℝ) : (∑ i, ν.restrict (cell X w i)) = ν := by
  have hdis : Pairwise (Function.onFun (AEDisjoint ν) (cell X w)) := by
    intro i j hij
    change ν (cell X w i ∩ cell X w j) = 0
    have ha : ∀ᵐ y ∂ν, y ∉ cell X w i ∩ cell X w j := by
      filter_upwards [unique_ae ν hν X hX w] with y hy
      intro hh
      exact hij (hy (((low_eq_iff X w i y).mp hh.1).trans ((low_eq_iff X w j y).mp hh.2).symm))
    simpa using ae_iff.mp ha
  have hu : (⋃ i, cell X w i) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨i,hi⟩ := low_attain (scores X w y)
    exact mem_iUnion.mpr ⟨i,(low_eq_iff X w i y).mpr hi.symm⟩
  have h := Measure.restrict_iUnion_ae hdis (fun i => (measurable_cell X w i).nullMeasurableSet)
  rw [hu,Measure.restrict_univ,Measure.sum_fintype] at h
  exact h.symm

lemma slice_le {ν : Measure (Space d)} {p : I n → ℝ} {P : I n → Measure (Space d)}
    (hf : feasible ν p P) (i : I n) : P i ≤ ν := by
  rw [← hf.1]
  exact Finset.single_le_sum (fun j _ s => by simp) (Finset.mem_univ i)

noncomputable def gap (X : I n → Space d) (w : I n → ℝ) (i : I n) (y : Space d) :=
  scores X w y i-score X w y

lemma gap_nonneg (X : I n → Space d) (w : I n → ℝ) (i : I n) (y : Space d) :
    0 ≤ gap X w i y := sub_nonneg.mpr (low_le _ _)

lemma int_gap (ν : Measure (Space d)) [IsFiniteMeasure ν] {R : ℝ} (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (p : I n → ℝ) (X : I n → Space d) (P : I n → Measure (Space d)) (hf : feasible ν p P)
    (w : I n → ℝ) (i : I n) : Integrable (gap X w i) (P i) := by
  have h := (((int_cost ν hR (X i)).sub (integrable_const (w i))).sub (int_score ν hR X w)).mono_measure (slice_le hf i)
  exact h

lemma gaps_sum (ν : Measure (Space d)) [IsFiniteMeasure ν] {R : ℝ} (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (p : I n → ℝ) (hp : ∀ i, 0 ≤ p i) (X : I n → Space d) (P : I n → Measure (Space d))
    (hf : feasible ν p P) (w : I n → ℝ) :
    (∑ i, ∫ y, gap X w i y ∂P i) = cost X P - dual ν p X w := by
  have hI (i : I n) : Integrable (score X w) (P i) := (int_score ν hR X w).mono_measure (slice_le hf i)
  have hone (i : I n) : (∫ y, gap X w i y ∂P i) =
      (∫ y, ‖y-X i‖^2 ∂P i) - p i*w i - (∫ y, score X w y ∂P i) := by
    letI := isFiniteMeasure_of_le ν (slice_le hf i)
    have hi := (int_cost ν hR (X i)).mono_measure (slice_le hf i)
    unfold gap scores
    have hi' : Integrable (fun y => ‖y-X i‖^2-w i) (P i) := hi.sub (integrable_const (w i))
    rw [integral_sub hi' (hI i),integral_sub hi (integrable_const _),
      integral_const,Measure.real,hf.2,ENNReal.toReal_ofReal (hp i),smul_eq_mul]
  simp_rw [hone,Finset.sum_sub_distrib]
  unfold cost dual
  rw [← integral_finsetSum_measure (fun i _ => hI i),hf.1]
  ring

lemma slices_eq (ν : Measure (Space d)) [IsProbabilityMeasure ν] (hν : ν ≪ volume) {R : ℝ}
    (hR : ∀ᵐ y ∂ν, ‖y‖ ≤ R) (p : I n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (X : I n → Space d) (hX : Function.Injective X) (P : I n → Measure (Space d)) (hf : feasible ν p P)
    (hopt : ∀ Q, feasible ν p Q → cost X P ≤ cost X Q) (w : I n → ℝ)
    (hw : ∀ i, ν (cell X w i) = ENNReal.ofReal (p i)) :
    ∀ i, P i = ν.restrict (cell X w i) := by
  let Q (i : I n) := ν.restrict (cell X w i)
  have hQ : feasible ν p Q := ⟨restrictions_sum ν hν X hX w,fun i => by simp [Q,hw]⟩
  have hQgap (i : I n) : (∫ y, gap X w i y ∂Q i) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := ν) (measurable_cell X w i)] with y hy
    exact sub_eq_zero.mpr ((low_eq_iff X w i y).mp hy)
  have hc := gaps_sum ν hR p hp X Q hQ w
  simp only [hQgap,Finset.sum_const_zero] at hc
  have hpG := gaps_sum ν hR p hp X P hf w
  have hPgap (i : I n) : (∫ y, gap X w i y ∂P i) = 0 := by
    have h := Finset.single_le_sum (f := fun j => ∫ y, gap X w j y ∂P j)
      (fun j _ => integral_nonneg (gap_nonneg X w j)) (Finset.mem_univ i)
    apply le_antisymm _ (integral_nonneg (gap_nonneg X w i))
    linarith [hopt Q hQ]
  intro i
  have h := (integral_eq_zero_iff_of_nonneg_ae (.of_forall (gap_nonneg X w i))
    (int_gap ν hR p X P hf w i)).mp (hPgap i)
  have hs : ∀ᵐ y ∂P i, y ∈ cell X w i := h.mono (fun y hy =>
    (low_eq_iff X w i y).mpr (sub_eq_zero.mp hy))
  letI := isFiniteMeasure_of_le ν (slice_le hf i)
  apply Measure.eq_of_le_of_measure_univ_eq
  · calc
      P i = (P i).restrict (cell X w i) := (Measure.restrict_eq_self_of_ae_mem hs).symm
      _ ≤ _ := Measure.restrict_mono_measure (slice_le hf i) _
  · simp [hf.2,hw]

end OMA.X_mo_302852

open OMA.X_mo_302852

theorem OMA.solution : type_of% @OMA.S_mo_302852.main := by
  intro d n ν _ hν hR p hp hp₁ X hX P hf hopt
  obtain ⟨R,hR⟩ := hR
  have hslice := slices_eq ν hν hR p (fun i => (hp i).le) X hX P hf hopt
  constructor
  · intro h
    obtain ⟨w,hw⟩ := balanced ν hν hR p hp hp₁ X hX
    exact ⟨w,fun i => ⟨hw i,by rw [← hslice w hw i]; exact h i⟩⟩
  · rintro ⟨w,hw⟩ i
    rw [hslice w (fun j => (hw j).1) i]
    exact (hw i).2
