import OMAStatements.S_mo_295261
import Mathlib

open MeasureTheory

namespace P295

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def g (t : ℝ) : ℝ := Real.sin (Real.pi * Real.exp (1 / t))

def Om : Set E :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1 ∧ (x 1 < 0 ∨ g (x 0) ≠ 0)}

lemma cont0 : Continuous (fun x : E => x 0) := by fun_prop
lemma cont1 : Continuous (fun x : E => x 1) := by fun_prop

lemma g_cont : ContinuousOn g (Set.Ioi 0) := by
  intro x hx
  unfold g
  have : x ≠ 0 := ne_of_gt hx
  fun_prop

lemma isOpen_Om : IsOpen Om := by
  have hC : IsOpen ({x : E | 0 < x 0} ∩ (fun x : E => g (x 0)) ⁻¹' {0}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (g_cont.comp cont0.continuousOn (fun x hx => hx))
      (isOpen_lt continuous_const cont0) isOpen_compl_singleton
  have hA := ((isOpen_Ioo (a := 0) (b := 1)).preimage cont0).inter
    ((isOpen_Ioo (a := -1) (b := 1)).preimage cont1)
  convert hA.inter ((isOpen_lt cont1 (continuous_const (y := 0))).union hC) using 1
  ext x
  simp only [Om, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage,
    Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioo]
  tauto

lemma bdd_Om : Bornology.IsBounded Om := by
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 2)).subset ?_
  intro x hx
  obtain ⟨h1, h2, h3, h4, -⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sqrt_le_iff]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · norm_num
  · nlinarith

lemma dist_eq2 (x y : E) (h : x 1 = y 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, h, dist_self, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma mk0 (a b : ℝ) : (!₂[a, b] : E) 0 = a := by simp
lemma mk1 (a b : ℝ) : (!₂[a, b] : E) 1 = b := by simp

lemma seg_apply (a b : E) (θ : ℝ) (i : Fin 2) :
    ((1 - θ) • a + θ • b) i = (1 - θ) * a i + θ * b i := by simp

lemma conn_Om : IsConnected Om := by
  have hb : (!₂[1/2, -1/2] : E) ∈ Om := by
    refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> simp <;> norm_num
  refine ⟨⟨_, hb⟩, isPreconnected_of_forall (!₂[1/2, -1/2] : E) ?_⟩
  intro y hy
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  set c : E := !₂[y 0, -1/2] with hc
  refine ⟨segment ℝ y c ∪ segment ℝ c (!₂[1/2, -1/2] : E), ?_, Or.inr (right_mem_segment _ _ _),
    Or.inl (left_mem_segment _ _ _), ?_⟩
  · rintro z (hz | hz)
    · rw [segment_eq_image] at hz
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
      simp only [Om, Set.mem_setOf_eq, seg_apply, hc, mk0, mk1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      have e0 : (1 - θ) * y 0 + θ * y 0 = y 0 := by ring
      rw [e0]
      refine ⟨h1, h2, by nlinarith, by nlinarith, ?_⟩
      rcases h5 with h5 | h5
      · left; nlinarith
      · right; exact h5
    · rw [segment_eq_image] at hz
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
      simp only [Om, Set.mem_setOf_eq, seg_apply, hc, mk0, mk1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, Or.inl (by nlinarith)⟩
  · exact (convex_segment _ _).isPreconnected.union c (right_mem_segment _ _ _)
      (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected


lemma near_zero (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ s, 0 < s ∧ s ≤ t ∧ g s = 0 ∧ t - s ≤ Real.exp (-(1 / t)) := by
  set u := Real.exp (1 / t) with hu
  have hl : 0 < 1 / t := by positivity
  have hu1 : 1 < u := Real.one_lt_exp_iff.mpr hl
  set k : ℤ := ⌈u⌉ with hk
  have hk1 : u ≤ (k : ℝ) := Int.le_ceil u
  have hk2 : (k : ℝ) < u + 1 := Int.ceil_lt_add_one u
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogu : Real.log u = 1 / t := by rw [hu, Real.log_exp]
  have hL : 1 / t ≤ Real.log k := by
    rw [← hlogu]; exact Real.log_le_log (by linarith) hk1
  have hLpos : 0 < Real.log k := lt_of_lt_of_le hl hL
  refine ⟨1 / Real.log k, by positivity, ?_, ?_, ?_⟩
  · calc 1 / Real.log k ≤ 1 / (1 / t) := one_div_le_one_div_of_le hl hL
      _ = t := by field_simp
  · unfold g
    rw [one_div_one_div, Real.exp_log hkpos, mul_comm]
    exact Real.sin_int_mul_pi k
  · have hdiff : Real.log k - 1 / t ≤ 1 / u := by
      have h1 : Real.log k - 1 / t = Real.log ((k : ℝ) / u) := by
        rw [Real.log_div hkpos.ne' (by linarith), hlogu]
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / u by positivity)
      have h3 : (k : ℝ) / u - 1 < 1 / u := by
        rw [div_sub_one (by linarith)]
        exact div_lt_div_of_pos_right (by linarith) (by linarith)
      linarith
    have hprod : 1 ≤ (1 / t) * Real.log k := by
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
      nlinarith
    have key : t - 1 / Real.log k = (Real.log k - 1 / t) / ((1 / t) * Real.log k) := by
      field_simp
    rw [key]
    have hnn : 0 ≤ Real.log k - 1 / t := by linarith
    calc (Real.log k - 1 / t) / ((1 / t) * Real.log k) ≤ Real.log k - 1 / t :=
          div_le_self hnn hprod
      _ ≤ 1 / u := hdiff
      _ = Real.exp (-(1 / t)) := by rw [hu, Real.exp_neg, one_div]

end P295

namespace P295

noncomputable def dd (x : E) : ℝ := Metric.infDist x (frontier Om)

lemma Om_ne_univ : Om ≠ Set.univ := by
  intro h
  have h0 : (0 : E) ∈ Om := h ▸ Set.mem_univ _
  have := h0.1
  simp at this

lemma d_le {x z : E} (hx : x ∈ Om) (hz : z ∉ Om) : dd x ≤ dist x z ∧ 0 < dd x := by
  obtain ⟨y, hyf, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx Om_ne_univ
  constructor
  · calc dd x ≤ dist x y := Metric.infDist_le_dist_of_mem hyf
      _ = Metric.infDist x Omᶜ := hyd.symm
      _ ≤ dist x z := Metric.infDist_le_dist_of_mem hz
  · refine (Metric.infDist_pos_iff_notMem_closure ⟨y, hyf⟩).1 ?_
    rw [isClosed_frontier.closure_eq]
    intro hxf
    have := isOpen_Om.inter_frontier_eq
    exact (Set.eq_empty_iff_forall_notMem.1 this x) ⟨hx, hxf⟩

def Z : Set ℝ := {t | g t = 0}

def R (a : ℝ) : Set E := {x | x 0 ∈ Set.Ioo 0 a \ Z ∧ x 1 ∈ Set.Ioo 0 1}

lemma g_meas : Measurable g := by
  unfold g; fun_prop

lemma Z_meas : MeasurableSet Z := measurableSet_eq_fun g_meas measurable_const

lemma Z_countable : Z.Countable := by
  refine (Set.countable_range (fun n : ℤ => (Real.log n)⁻¹)).mono ?_
  intro t ht
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ht
  refine ⟨n, ?_⟩
  have h1 : (n : ℝ) = Real.exp (1 / t) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [hn]; ring
  simp only [h1, Real.log_exp, one_div, inv_inv]

lemma R_meas (a : ℝ) : MeasurableSet (R a) :=
  MeasurableSet.inter (cont0.measurable (measurableSet_Ioo.diff Z_meas))
    (cont1.measurable measurableSet_Ioo)

lemma R_sub {a : ℝ} (ha : a ≤ 1) : R a ⊆ Om := by
  rintro x ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
  exact ⟨h1, by linarith, by linarith, h5, Or.inr h3⟩

lemma bound {ε a : ℝ} (hε : 0 < ε) (ha : a ≤ 1) {x : E} (hx : x ∈ R a) :
    Real.exp (ε / a) ≤ dd x ^ (-ε) := by
  have hxO := R_sub ha hx
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hx
  obtain ⟨s, hs0, hst, hgs, hdiff⟩ := near_zero (x 0) h1 (by linarith)
  set z : E := !₂[s, x 1] with hzdef
  have hz0 : z 0 = s := by simp [hzdef]
  have hz1 : z 1 = x 1 := by simp [hzdef]
  have hz : z ∉ Om := by
    intro h
    rcases h.2.2.2.2 with h' | h'
    · rw [hz1] at h'; linarith
    · rw [hz0] at h'; exact h' hgs
  obtain ⟨hle, hpos⟩ := d_le hxO hz
  rw [dist_eq2 x z hz1.symm, hz0, abs_of_nonneg (by linarith)] at hle
  have hle' : dd x ≤ Real.exp (-(1 / x 0)) := le_trans hle hdiff
  calc Real.exp (ε / a) ≤ Real.exp (ε / x 0) := by
        apply Real.exp_le_exp.2
        exact div_le_div_of_nonneg_left hε.le h1 h2.le
    _ = Real.exp (-(1 / x 0)) ^ (-ε) := by
        rw [← Real.exp_mul]; congr 1; field_simp
    _ ≤ dd x ^ (-ε) := Real.rpow_le_rpow_of_nonpos hpos hle' (by linarith)

lemma vol_R {a : ℝ} (_ha : 0 < a) : volume (R a) = ENNReal.ofReal a := by
  have hset : R a = (fun x : E => x.ofLp) ⁻¹'
      (Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Ioo 0 a \ Z else Set.Ioo 0 1)) := by
    ext x
    simp [R, Fin.forall_fin_two]
  have hmeas : MeasurableSet
      (Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Ioo 0 a \ Z else Set.Ioo 0 1)) := by
    apply MeasurableSet.univ_pi
    intro i
    split_ifs
    · exact measurableSet_Ioo.diff Z_meas
    · exact measurableSet_Ioo
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp [measure_sdiff_null (Z_countable.measure_zero _)]

end P295

open P295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295261.main) := by
  intro h
  obtain ⟨ε, hε, hfin⟩ := h 2 (by norm_num) Om isOpen_Om conn_Om bdd_Om
  set L := ∫⁻ x in Om, ENNReal.ofReal (OMA.S_mo_295261.d Om x ^ (-ε)) with hL
  have hlow : ∀ a : ℝ, 0 < a → a ≤ 1 → ENNReal.ofReal (a * Real.exp (ε / a)) ≤ L := by
    intro a ha ha1
    calc ENNReal.ofReal (a * Real.exp (ε / a))
        = ENNReal.ofReal (Real.exp (ε / a)) * volume (R a) := by
          rw [vol_R ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      _ = ∫⁻ _ in R a, ENNReal.ofReal (Real.exp (ε / a)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in R a, ENNReal.ofReal (OMA.S_mo_295261.d Om x ^ (-ε)) :=
          setLIntegral_mono' (R_meas a) (fun x hx => ENNReal.ofReal_le_ofReal (bound hε ha1 hx))
      _ ≤ L := lintegral_mono_set (R_sub ha1)
  set M := L.toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set s := 2 * (M + 1) / ε + ε + 1 with hs
  have hs1 : 2 * (M + 1) / ε ≥ 0 := by positivity
  have hspos : 0 < s := by linarith
  have ha : 0 < ε / s := div_pos hε hspos
  have ha1 : ε / s ≤ 1 := by rw [div_le_one hspos]; linarith
  have hεa : ε / (ε / s) = s := by field_simp
  have hq := Real.quadratic_le_exp_of_nonneg hspos.le
  have hbig : M + 1 ≤ ε / s * Real.exp (ε / (ε / s)) := by
    rw [hεa]
    have h1 : ε / s * (s ^ 2 / 2) = ε * s / 2 := by field_simp
    have h2 : ε / s * (s ^ 2 / 2) ≤ ε / s * Real.exp s := by
      apply mul_le_mul_of_nonneg_left _ ha.le; linarith
    have h3 : M + 1 ≤ ε * s / 2 := by
      have : ε * (2 * (M + 1) / ε) = 2 * (M + 1) := by field_simp
      nlinarith
    linarith
  have := hlow _ ha ha1
  rw [← ENNReal.ofReal_toReal hfin.ne, ← hM] at this
  have h4 := (ENNReal.ofReal_le_ofReal_iff hM0).1 (le_trans (ENNReal.ofReal_le_ofReal hbig) this)
  linarith
