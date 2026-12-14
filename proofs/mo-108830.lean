import OMAStatements.S_mo_108830
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

open scoped ContDiff Manifold
open Set

namespace OMA.SectorProof

private abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private abbrev Fixed :=
  {p : Circle × Sphere |
    (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
    (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1}

private noncomputable def meridian (t : ℝ) : Sphere :=
  ⟨WithLp.toLp 2 ![Real.sin t, 0, Real.cos t], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hs : ‖WithLp.toLp 2 ![Real.sin t, 0, Real.cos t]‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using Real.sin_sq_add_cos_sq t
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin t, (0 : ℝ), Real.cos t])]⟩

private lemma continuous_meridian : Continuous meridian := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi ?_)
  intro i
  fin_cases i
  · exact Real.continuous_sin
  · exact continuous_const
  · exact Real.continuous_cos

private noncomputable def circleArc (t : ℝ) : Fixed :=
  ⟨(Circle.exp t, meridian 0), by simp [meridian]⟩

private noncomputable def sphereArc (t : ℝ) : Fixed :=
  ⟨(1, meridian t), by simp⟩

private lemma continuous_circleArc : Continuous circleArc :=
  Continuous.subtype_mk (Circle.exp.continuous.prodMk continuous_const) _

private lemma continuous_sphereArc : Continuous sphereArc :=
  Continuous.subtype_mk (continuous_const.prodMk continuous_meridian) _

private def reCoord (p : Fixed) : ℝ := (p.1.1 : ℂ).re
private def imCoord (p : Fixed) : ℝ := (p.1.1 : ℂ).im
private def spCoord (i : Fin 3) (p : Fixed) : ℝ := p.1.2.1 i

private lemma continuous_reCoord : Continuous reCoord :=
  Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private lemma continuous_imCoord : Continuous imCoord :=
  Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private lemma continuous_spCoord (i : Fin 3) : Continuous (spCoord i) :=
  (EuclideanSpace.proj i).continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

private lemma re_circleArc (t : ℝ) : reCoord (circleArc t) = Real.cos t := by
  simp [reCoord, circleArc, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma im_circleArc (t : ℝ) : imCoord (circleArc t) = Real.sin t := by
  simp [imCoord, circleArc, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma circle_sq (p : Fixed) : reCoord p ^ 2 + imCoord p ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (p.1.1 : ℂ)
  rw [Complex.normSq_apply, Circle.norm_coe, one_pow] at h
  simpa [reCoord, imCoord, pow_two] using h

private lemma sphere_sq (p : Fixed) : spCoord 0 p ^ 2 + spCoord 1 p ^ 2 + spCoord 2 p ^ 2 = 1 := by
  have h : ‖p.1.2.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.1.2.2
  have h' : ‖p.1.2.1‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h'
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spCoord] using h'

private lemma axis_of_re_neg (p : Fixed) (h : reCoord p < 0) :
    spCoord 0 p = 0 ∧ spCoord 1 p = 0 := by
  have he : (reCoord p - 1) * (spCoord 0 p ^ 2 + spCoord 1 p ^ 2) = 0 := by
    change ((p.1.1 : ℂ).re - 1) * (p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2) = 0
    linear_combination p.1.2.1 0 * p.2.1 + p.1.2.1 1 * p.2.2
  rcases mul_eq_zero.mp he with he | he
  · linarith
  · exact ⟨by nlinarith [sq_nonneg (spCoord 1 p)], by nlinarith [sq_nonneg (spCoord 0 p)]⟩

private lemma regular_eq (p : Fixed) (hre : reCoord p < 0) (hz : 0 < spCoord 2 p)
    (him : imCoord p = 0) : p = circleArc Real.pi := by
  obtain ⟨hx, hy⟩ := axis_of_re_neg p hre
  have h₁ := circle_sq p
  have h₂ := sphere_sq p
  rw [him] at h₁
  rw [hx, hy] at h₂
  have hreal : reCoord p = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show reCoord p ^ 2 = (1 : ℝ) ^ 2 by nlinarith) with h | h
    · linarith
    · exact h
  have hthird : spCoord 2 p = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show spCoord 2 p ^ 2 = (1 : ℝ) ^ 2 by nlinarith) with h | h
    · exact h
    · linarith
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Complex.ext
    · change reCoord p = reCoord (circleArc Real.pi)
      rwa [re_circleArc, Real.cos_pi]
    · change imCoord p = imCoord (circleArc Real.pi)
      rwa [im_circleArc, Real.sin_pi]
  · apply Subtype.ext
    ext i
    fin_cases i
    · simpa [circleArc, meridian, spCoord] using hx
    · simpa [circleArc, meridian, spCoord] using hy
    · simpa [circleArc, meridian, spCoord] using hthird

private lemma small_interval {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (hf : Continuous f) {U : Set X} (hU : IsOpen U) (h0 : f 0 ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ MapsTo f (Icc (-r) r) U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0 h0
  let r := min (1 / 2 : ℝ) (ε / 2)
  have hr : r ≤ ε / 2 := min_le_right _ _
  refine ⟨r, lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma regular_signs {U : Set Fixed} (hU : IsOpen U) (hp : circleArc Real.pi ∈ U) :
    (∃ x ∈ U, imCoord x < 0) ∧ (∃ x ∈ U, 0 < imCoord x) := by
  obtain ⟨r, hr, hr₁, hm⟩ := small_interval
    (continuous_circleArc.comp (continuous_const.add continuous_id)) hU (by simpa using hp)
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr (by linarith [Real.two_le_pi])
  refine ⟨⟨circleArc (Real.pi + r), hm ⟨by linarith, le_rfl⟩, ?_⟩,
    ⟨circleArc (Real.pi + -r), hm ⟨le_rfl, by linarith⟩, ?_⟩⟩
  · rw [im_circleArc, add_comm Real.pi, Real.sin_add_pi]
    linarith
  · rw [im_circleArc, add_comm Real.pi, Real.sin_add_pi, Real.sin_neg, neg_neg]
    exact hs

private lemma punctured_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ {x}) := by
  let e : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall x r
  have hs (y : E) : y ∈ e.source := by simp [e, OpenPartialHomeomorph.univBall_source]
  have ht : e.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
  have h0 : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have heq : e '' ({0}ᶜ : Set E) = Metric.ball x r \ {x} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨ht ▸ e.map_source (hs z), ?_⟩
      intro he
      exact hz (e.injOn (hs z) (hs 0) (he.trans h0.symm))
    · intro hy
      have hy' : y ∈ e.target := ht.symm ▸ hy.1
      refine ⟨e.symm y, ?_, e.right_inv hy'⟩
      intro he
      exact hy.2 (show y = x by rw [← e.right_inv hy', show e.symm y = 0 from he, h0])
  rw [← heq]
  exact (isPathConnected_compl_singleton_of_one_lt_rank h 0).isConnected.isPreconnected.image e
    (e.continuousOn.mono fun y _ => hs y)


private lemma no_real_chart {X : Type*} [TopologicalSpace X]
    (x : X) (g : Fin 3 → ℝ → X) (hg : ∀ i, Continuous (g i))
    (h0 : ∀ i, g i 0 = x)
    (hne : ∀ i t, t ∈ Ioo (0 : ℝ) 1 → g i t ≠ x)
    (hdisj : ∀ i j, i ≠ j → ∀ t u, t ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
      g i t ≠ g j u) (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 1)))
    (hx : x ∈ e.source) : False := by
  let U : Set ℝ := ⋂ i, (g i) ⁻¹' e.source
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => e.open_source.preimage (hg i)
  have h0U : (0 : ℝ) ∈ U := by simp [U, h0, hx]
  obtain ⟨r, hr, hr₁, hm⟩ := small_interval continuous_id hU h0U
  have hmem (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (-r) r) : g i t ∈ e.source :=
    mem_iInter.mp (hm ht) i
  let v : X → ℝ := fun y => e y 0
  have hv : InjOn v e.source := by
    intro a ha b hb hab
    apply e.injOn ha hb
    ext j
    fin_cases j
    exact hab
  have hc (i : Fin 3) : ContinuousOn (v ∘ g i) (Icc 0 r) :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn e.continuousOn).comp
      (hg i).continuousOn (fun t ht => hmem i t ⟨by linarith [ht.1], ht.2⟩)
  have hrmem : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hvr (i : Fin 3) : v (g i r) ≠ v x :=
    fun h => hne i r ⟨hr, hr₁⟩ (hv (hmem i r hrmem) hx h)
  have clash (i j : Fin 3) (hij : i ≠ j)
      (h : (v x < v (g i r) ∧ v x < v (g j r)) ∨
           (v (g i r) < v x ∧ v (g j r) < v x)) : False := by
    obtain ⟨b, hb₁, hb₂, hb⟩ :
        ∃ b, ((v x < b ∧ b < v (g i r)) ∨ (v (g i r) < b ∧ b < v x)) ∧
          ((v x < b ∧ b < v (g j r)) ∨ (v (g j r) < b ∧ b < v x)) ∧
          b ∈ (v ∘ g i) '' Icc 0 r ∧ b ∈ (v ∘ g j) '' Icc 0 r := by
      have aux (k : Fin 3) {b : ℝ}
          (hb : (v x < b ∧ b < v (g k r)) ∨ (v (g k r) < b ∧ b < v x)) :
          b ∈ (v ∘ g k) '' Icc 0 r := by
        rcases hb with hk | hk
        · apply intermediate_value_Icc hr.le (hc k)
          exact ⟨by simpa [Function.comp_def, h0] using hk.1.le, hk.2.le⟩
        · apply intermediate_value_Icc' hr.le (hc k)
          exact ⟨hk.1.le, by simpa [Function.comp_def, h0] using hk.2.le⟩
      rcases h with h | h
      · obtain ⟨b, hb₁, hb₂⟩ := exists_between (lt_min h.1 h.2)
        refine ⟨b, Or.inl ⟨hb₁, hb₂.trans_le (min_le_left _ _)⟩,
          Or.inl ⟨hb₁, hb₂.trans_le (min_le_right _ _)⟩, ?_, ?_⟩
        · exact aux i (Or.inl ⟨hb₁, hb₂.trans_le (min_le_left _ _)⟩)
        · exact aux j (Or.inl ⟨hb₁, hb₂.trans_le (min_le_right _ _)⟩)
      · obtain ⟨b, hb₁, hb₂⟩ := exists_between (max_lt h.1 h.2)
        refine ⟨b, Or.inr ⟨(le_max_left _ _).trans_lt hb₁, hb₂⟩,
          Or.inr ⟨(le_max_right _ _).trans_lt hb₁, hb₂⟩, ?_, ?_⟩
        · exact aux i (Or.inr ⟨(le_max_left _ _).trans_lt hb₁, hb₂⟩)
        · exact aux j (Or.inr ⟨(le_max_right _ _).trans_lt hb₁, hb₂⟩)
    obtain ⟨t, ht, ht'⟩ := hb.1
    obtain ⟨u, hu, hu'⟩ := hb.2
    have pos (k : Fin 3) (a : ℝ) (ha : a ∈ Icc 0 r)
        (he : (v ∘ g k) a = b) (hb : v x ≠ b) : a ∈ Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne ha.1 ?_, ha.2.trans_lt hr₁⟩
      intro hh
      subst a
      exact hb (by simpa [Function.comp_def, h0] using he)
    have hbx : v x ≠ b := by rcases hb₁ with h | h <;> linarith [h.1, h.2]
    exact hdisj i j hij t u (pos i t ht ht' hbx) (pos j u hu hu' hbx)
      (hv (hmem i t ⟨by linarith [ht.1], ht.2⟩)
        (hmem j u ⟨by linarith [hu.1], hu.2⟩) (ht'.trans hu'.symm))
  rcases lt_or_gt_of_ne (hvr 0) with h₀ | h₀ <;>
    rcases lt_or_gt_of_ne (hvr 1) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hvr 2) with h₂ | h₂
  all_goals first
    | exact clash 0 1 (by decide) (Or.inl ⟨h₀, h₁⟩)
    | exact clash 0 1 (by decide) (Or.inr ⟨h₀, h₁⟩)
    | exact clash 0 2 (by decide) (Or.inl ⟨h₀, h₂⟩)
    | exact clash 0 2 (by decide) (Or.inr ⟨h₀, h₂⟩)
    | exact clash 1 2 (by decide) (Or.inl ⟨h₁, h₂⟩)
    | exact clash 1 2 (by decide) (Or.inr ⟨h₁, h₂⟩)

private lemma no_one_dimensional [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Fixed] : False := by
  let g : Fin 3 → ℝ → Fixed := ![circleArc, fun t => circleArc (-t), sphereArc]
  let x := circleArc 0
  have h0 : ∀ i, g i 0 = x := by
    intro i
    fin_cases i
    · rfl
    · simp [g, x]
    · apply Subtype.ext
      simp [g, x, circleArc, sphereArc]
  have sg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.two_le_pi])
  have him₀ (t : ℝ) : imCoord (g 0 t) = Real.sin t := im_circleArc t
  have him₁ (t : ℝ) : imCoord (g 1 t) = -Real.sin t := by
    change imCoord (circleArc (-t)) = _
    rw [im_circleArc, Real.sin_neg]
  have him₂ (t : ℝ) : imCoord (g 2 t) = 0 := by simp [g, imCoord, sphereArc]
  have hsp₂ (t : ℝ) : spCoord 0 (g 2 t) = Real.sin t := rfl
  have hxsp : spCoord 0 x = 0 := by simp [x, spCoord, circleArc, meridian]
  have hxim : imCoord x = 0 := by simp [x, im_circleArc]
  apply no_real_chart x g ?_ h0 ?_ ?_ (chartAt _ x) (mem_chart_source _ _)
  · intro i
    fin_cases i
    · exact continuous_circleArc
    · exact continuous_circleArc.comp continuous_neg
    · exact continuous_sphereArc
  · intro i t ht he
    have hs := sg t ht
    have hi := congrArg imCoord he
    have hj := congrArg (spCoord 0) he
    fin_cases i
    · change imCoord (g 0 t) = imCoord x at hi
      rw [him₀, hxim] at hi
      linarith
    · change imCoord (g 1 t) = imCoord x at hi
      rw [him₁, hxim] at hi
      linarith
    · change spCoord 0 (g 2 t) = spCoord 0 x at hj
      rw [hsp₂, hxsp] at hj
      linarith
  · intro i j hij t u ht hu he
    have hi := congrArg imCoord he
    have hs := sg t ht
    have hs' := sg u hu
    fin_cases i <;> fin_cases j <;> try exact hij rfl
    · change imCoord (g 0 t) = imCoord (g 1 u) at hi
      rw [him₀, him₁] at hi
      linarith
    · change imCoord (g 0 t) = imCoord (g 2 u) at hi
      rw [him₀, him₂] at hi
      linarith
    · change imCoord (g 1 t) = imCoord (g 0 u) at hi
      rw [him₁, him₀] at hi
      linarith
    · change imCoord (g 1 t) = imCoord (g 2 u) at hi
      rw [him₁, him₂] at hi
      linarith
    · change imCoord (g 2 t) = imCoord (g 0 u) at hi
      rw [him₂, him₀] at hi
      linarith
    · change imCoord (g 2 t) = imCoord (g 1 u) at hi
      rw [him₂, him₁] at hi
      linarith

private lemma no_chart (d : ℕ) : IsEmpty (ChartedSpace (EuclideanSpace ℝ (Fin d)) Fixed) := by
  refine ⟨fun h => ?_⟩
  letI := h
  rcases Nat.lt_trichotomy d 1 with hd | rfl | hd
  · have hd0 : d = 0 := by omega
    subst d
    let x := circleArc Real.pi
    let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
    have hx : x ∈ e.source := mem_chart_source _ _
    obtain ⟨⟨a, ha, hneg⟩, _⟩ := regular_signs e.open_source hx
    have he : a = x := e.injOn ha hx (Subsingleton.elim _ _)
    rw [he, show imCoord x = 0 by simp [x, im_circleArc]] at hneg
    exact (lt_irrefl _ hneg)
  · exact no_one_dimensional
  · let x := circleArc Real.pi
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x
    let U : Set Fixed := {y | reCoord y < 0 ∧ 0 < spCoord 2 y}
    have hU : IsOpen U :=
      (isOpen_lt continuous_reCoord continuous_const).inter
        (isOpen_lt continuous_const (continuous_spCoord 2))
    have hxU : x ∈ U := by
      change reCoord (circleArc Real.pi) < 0 ∧ 0 < spCoord 2 (circleArc Real.pi)
      rw [re_circleArc, Real.cos_pi]
      refine ⟨neg_one_lt_zero, ?_⟩
      norm_num [circleArc, spCoord, meridian, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    have hx : x ∈ e.source := mem_chart_source _ _
    have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
    have hxV : e x ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using hxU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (e x) hxV
    let W : Set Fixed := e.source ∩ e ⁻¹' Metric.ball (e x) r
    have hW : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
    have hxW : x ∈ W := ⟨hx, Metric.mem_ball_self hr⟩
    obtain ⟨⟨a, ha, hima⟩, b, hb, himb⟩ := regular_signs hW hxW
    have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hd
    let T : Set Fixed := e.symm '' (Metric.ball (e x) r \ {e x})
    have hT : IsPreconnected T := (punctured_ball hdim (e x) hr).image e.symm
      (e.symm.continuousOn.mono fun y hy => (hball hy.1).1)
    have hinc (y : Fixed) (hy : y ∈ W) (hne : y ≠ x) : y ∈ T := by
      exact ⟨e y, ⟨hy.2, fun he => hne (e.injOn hy.1 hx he)⟩, e.left_inv hy.1⟩
    have hxim : imCoord x = 0 := by simp [x, im_circleArc]
    have haT : a ∈ T := hinc a ha (by intro h; rw [h, hxim] at hima; linarith)
    have hbT : b ∈ T := hinc b hb (by intro h; rw [h, hxim] at himb; linarith)
    obtain ⟨y, hyT, hy⟩ := hT.intermediate_value haT hbT continuous_imCoord.continuousOn
      (show (0 : ℝ) ∈ Icc (imCoord a) (imCoord b) from ⟨hima.le, himb.le⟩)
    obtain ⟨z, hz, rfl⟩ := hyT
    have hzV := hball hz.1
    have hyU : e.symm z ∈ U := hzV.2
    have he := regular_eq (e.symm z) hyU.1 hyU.2 hy
    exact hz.2 ((e.right_inv hzV.1).symm.trans (congrArg e he))

private lemma sector_manifold
    {E A D F B M N : Type} {ι : Type} [Fintype ι] (i₀ : ι)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    [TopologicalSpace M] [ChartedSpace A M]
    [TopologicalSpace N] [ChartedSpace D N]
    (s : M → B) (hs : Continuous s) (f : M → N) (j : B → N)
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ j)
    (hsj : ∀ a b, f a = j b → s a = b)
    (hf : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, A) 𝓘(ℝ, D) ∞ f)
    (P : (ι → M) → Prop)
    (hP : ∀ g, P g ↔ ∀ i, f (g i) = j (s (g i₀))) :
    ∃ (_ : ChartedSpace (E × (ι → F)) {g // P g}),
      IsManifold 𝓘(ℝ, E × (ι → F)) ∞ {g // P g} := by
  classical
  let S := {g // P g}
  let H := E × (ι → F)
  let p (x : S) (i : ι) := hf (x.1 i)
  let b (x : S) := chartAt E (s (x.1 i₀))
  let d (x : S) (i : ι) := (p x i).domChart
  let c (x : S) (i : ι) := (p x i).codChart
  let q (x : S) (i : ι) := (p x i).equiv
  let e (x : S) (i : ι) := (d x i).trans (q x i).toHomeomorph.toOpenPartialHomeomorph
  have es (x : S) (i : ι) : (e x i).source = (d x i).source := by
    simp [e]
  have hcsource (x : S) (i : ι) {a : M} (ha : a ∈ (e x i).source) :
      f a ∈ (c x i).source :=
    (p x i).source_subset_preimage_source (es x i ▸ ha)
  have hecoord (x : S) (i : ι) {a : M} (ha : a ∈ (e x i).source) :
      (e x i a).1 = c x i (f a) := by
    have ha' : a ∈ (d x i).source := es x i ▸ ha
    have hx : d x i a ∈ ((d x i).extend 𝓘(ℝ, A)).target := by
      simpa using (d x i).map_source ha'
    have h := (p x i).writtenInCharts hx
    change c x i (f ((d x i).symm (d x i a))) = (q x i (d x i a)).1 at h
    rw [(d x i).left_inv ha'] at h
    exact h.symm
  let base (x : S) (z : H) := (b x).symm z.1
  let w (x : S) (i : ι) (z : H) := (c x i (j (base x z)), z.2 i)
  let a (x : S) (i : ι) (z : H) := (e x i).symm (w x i z)
  let src (x : S) : Set S := {y | s (y.1 i₀) ∈ (b x).source ∧ ∀ i, y.1 i ∈ (e x i).source}
  let U (x : S) : Set H := Prod.fst ⁻¹' (b x).target
  let V (x : S) : Set H := U x ∩ ⋂ i, (fun z => j (base x z)) ⁻¹' (c x i).source
  let tgt (x : S) : Set H := V x ∩ ⋂ i, w x i ⁻¹' (e x i).target
  have htgt (x : S) (z : H) :
      z ∈ tgt x ↔ z.1 ∈ (b x).target ∧
        (∀ i, j (base x z) ∈ (c x i).source) ∧ (∀ i, w x i z ∈ (e x i).target) := by
    simp [tgt, V, U, and_assoc]
  have hasrc (x : S) {z : H} (hz : z ∈ tgt x) (i : ι) : a x i z ∈ (e x i).source :=
    (e x i).map_target (((htgt x z).mp hz).2.2 i)
  have haf (x : S) {z : H} (hz : z ∈ tgt x) (i : ι) : f (a x i z) = j (base x z) := by
    have h := congrArg Prod.fst ((e x i).right_inv (((htgt x z).mp hz).2.2 i))
    change (e x i (a x i z)).1 = c x i (j (base x z)) at h
    rw [hecoord x i (hasrc x hz i)] at h
    exact (c x i).injOn (hcsource x i (hasrc x hz i)) (((htgt x z).mp hz).2.1 i) h
  have has (x : S) {z : H} (hz : z ∈ tgt x) : s (a x i₀ z) = base x z :=
    hsj _ _ (haf x hz i₀)
  let fw (x y : S) : H := (b x (s (y.1 i₀)), fun i => (e x i (y.1 i)).2)
  have hw (x y : S) (hy : y ∈ src x) (i : ι) : w x i (fw x y) = e x i (y.1 i) := by
    have hy' : s (y.1 i₀) ∈ (b x).source := hy.1
    change (c x i (j ((b x).symm (b x (s (y.1 i₀))))), (e x i (y.1 i)).2) = _
    rw [(b x).left_inv hy', ← (hP _).mp y.2 i, ← hecoord x i (hy.2 i)]
  have hwmem (x y : S) (hy : y ∈ src x) : fw x y ∈ tgt x := by
    refine (htgt _ _).mpr ⟨(b x).map_source hy.1, ?_, ?_⟩
    · intro i
      change j ((b x).symm (b x (s (y.1 i₀)))) ∈ (c x i).source
      rw [(b x).left_inv hy.1, ← (hP _).mp y.2 i]
      exact hcsource x i (hy.2 i)
    · intro i
      rw [hw x y hy i]
      exact (e x i).map_source (hy.2 i)
  have hbase (x : S) : ContinuousOn (base x) (U x) :=
    (b x).symm.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz)
  have hwcont (x : S) (i : ι) : ContinuousOn (w x i) (V x) := by
    exact ((c x i).continuousOn.comp
        ((hj.continuous.comp_continuousOn (hbase x)).mono inter_subset_left)
        (fun z hz => mem_iInter.mp hz.2 i)).prodMk
      (((continuous_apply i).comp continuous_snd).continuousOn)
  let back (x : S) (z : H) : S :=
    if hz : z ∈ tgt x then
      ⟨fun i => a x i z, (hP _).mpr (fun i => by rw [has x hz]; exact haf x hz i)⟩
    else x
  have hback (x : S) (z : H) (hz : z ∈ tgt x) (i : ι) : (back x z).1 i = a x i z := by
    simp [back, hz]
  let chart (x : S) : OpenPartialHomeomorph S H :=
    { toFun := fw x
      invFun := back x
      source := src x
      target := tgt x
      map_source' := hwmem x
      map_target' := by
        intro z hz
        change s ((back x z).1 i₀) ∈ (b x).source ∧ ∀ i, (back x z).1 i ∈ (e x i).source
        refine ⟨?_, fun i => ?_⟩
        · rw [hback x z hz, has x hz]
          exact (b x).map_target (((htgt x z).mp hz).1)
        · rw [hback x z hz]
          exact hasrc x hz i
      left_inv' := by
        intro y hy
        apply Subtype.ext
        funext i
        change (back x (fw x y)).1 i = y.1 i
        rw [hback x _ (hwmem x y hy)]
        change (e x i).symm (w x i (fw x y)) = y.1 i
        rw [hw x y hy i, (e x i).left_inv (hy.2 i)]
      right_inv' := by
        intro z hz
        apply Prod.ext
        · change b x (s ((back x z).1 i₀)) = z.1
          rw [hback x z hz, has x hz]
          exact (b x).right_inv (((htgt x z).mp hz).1)
        · funext i
          change (e x i ((back x z).1 i)).2 = z.2 i
          rw [hback x z hz]
          exact congrArg Prod.snd ((e x i).right_inv (((htgt x z).mp hz).2.2 i))
      open_source := by
        have heq : src x = (fun y : S => s (y.1 i₀)) ⁻¹' (b x).source ∩
            ⋂ i, (fun y : S => y.1 i) ⁻¹' (e x i).source := by
          ext y
          simp [src]
        rw [heq]
        exact ((b x).open_source.preimage (hs.comp ((continuous_apply i₀).comp continuous_subtype_val))).inter
          (isOpen_iInter_of_finite fun i => (e x i).open_source.preimage
            ((continuous_apply i).comp continuous_subtype_val))
      open_target := by
        have hU : IsOpen (U x) := (b x).open_target.preimage continuous_fst
        have hV : IsOpen (V x) := by
          simpa [V, preimage_iInter, Function.comp_def] using
            (hj.continuous.comp_continuousOn (hbase x)).isOpen_inter_preimage hU
              (isOpen_iInter_of_finite fun i => (c x i).open_source)
        have heq : tgt x = ⋂ i, V x ∩ w x i ⁻¹' (e x i).target := by
          ext z
          simp only [tgt, mem_inter_iff, mem_iInter]
          exact ⟨fun h i => ⟨h.1, h.2 i⟩, fun h => ⟨(h i₀).1, fun i => (h i).2⟩⟩
        rw [heq]
        exact isOpen_iInter_of_finite fun i =>
          (hwcont x i).isOpen_inter_preimage hV (e x i).open_target
      continuousOn_toFun := by
        apply ContinuousOn.prodMk
        · exact (b x).continuousOn.comp
            (hs.comp ((continuous_apply i₀).comp continuous_subtype_val)).continuousOn
            (fun _ hy => hy.1)
        · apply continuousOn_pi.mpr
          intro i
          exact continuous_snd.comp_continuousOn ((e x i).continuousOn.comp
            ((continuous_apply i).comp continuous_subtype_val).continuousOn (fun _ hy => hy.2 i))
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        apply continuousOn_pi.mpr
        intro i
        exact ((e x i).symm.continuousOn.comp ((hwcont x i).mono inter_subset_left)
          (fun z hz => ((htgt x z).mp hz).2.2 i)).congr (fun z hz => hback x z hz i) }
  let inst : ChartedSpace H S :=
    { atlas := Set.range chart
      chartAt := chart
      mem_chart_source := by
        intro x
        refine ⟨mem_chart_source _ _, fun i => ?_⟩
        change x.1 i ∈ (e x i).source
        rw [es]
        exact (p x i).mem_domChart_source
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  letI : ChartedSpace H S := inst
  refine ⟨inst, isManifold_of_contDiffOn _ _ _ ?_⟩
  intro e₁ e₂ h₁ h₂
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  let L := ((chart x).symm ≫ₕ chart y).source
  have hL (z : H) (hz : z ∈ L) : z ∈ tgt x ∧ back x z ∈ src y := hz
  have hb (g : S) : b g ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ B :=
    IsManifold.chart_mem_maximalAtlas _
  have hbmd : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ (base x) L :=
    (contMDiffOn_symm_of_mem_maximalAtlas (hb x)).comp contDiff_fst.contDiffOn.contMDiffOn
      (fun z hz => ((htgt x z).mp (hL z hz).1).1)
  have hfirst : ContDiffOn ℝ ∞ (fun z : H => b y (base x z)) L :=
    ((contMDiffOn_of_mem_maximalAtlas (hb y)).comp hbmd (fun z hz => by
      change base x z ∈ (b y).source
      rw [← has x (hL z hz).1, ← hback x z (hL z hz).1 i₀]
      exact (hL z hz).2.1)).contDiffOn
  have hsecond (i : ι) : ContDiffOn ℝ ∞ (fun z : H => (e y i (a x i z)).2) L := by
    have h1 : ContDiffOn ℝ ∞ (fun z : H => c x i (j (base x z))) L :=
      ((contMDiffOn_of_mem_maximalAtlas (p x i).codChart_mem_maximalAtlas).comp
        ((hj.contMDiffOn (s := Set.univ)).comp hbmd (fun _ _ => mem_univ _))
        (fun z hz => ((htgt x z).mp (hL z hz).1).2.1 i)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (w x i) L :=
      h1.prodMk (((contDiff_apply ℝ F i).comp contDiff_snd).contDiffOn)
    have h3 : ContDiffOn ℝ ∞ (fun z : H => (q x i).symm (w x i z)) L :=
      (q x i).symm.contDiff.comp_contDiffOn h2
    have h4 : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, A) ∞ (a x i) L :=
      (contMDiffOn_symm_of_mem_maximalAtlas (p x i).domChart_mem_maximalAtlas).comp
        h3.contMDiffOn (fun z hz => by
          have hmem := ((htgt x z).mp (hL z hz).1).2.2 i
          simpa [e, OpenPartialHomeomorph.trans_target] using hmem)
    have h5 : ContDiffOn ℝ ∞ (fun z : H => d y i (a x i z)) L :=
      ((contMDiffOn_of_mem_maximalAtlas (p y i).domChart_mem_maximalAtlas).comp h4
        (fun z hz => by
          change a x i z ∈ (d y i).source
          rw [← es, ← hback x z (hL z hz).1 i]
          exact (hL z hz).2.2 i)).contDiffOn
    exact contDiff_snd.comp_contDiffOn ((q y i).contDiff.comp_contDiffOn h5)
  have hchange : ContDiffOn ℝ ∞ (fun z : H => chart y ((chart x).symm z)) L := by
    refine (hfirst.prodMk (contDiffOn_pi.mpr hsecond)).congr ?_
    intro z hz
    symm
    change (b y (base x z), fun i => (e y i (a x i z)).2) = fw y (back x z)
    apply Prod.ext
    · change b y (base x z) = b y (s ((back x z).1 i₀))
      rw [hback x z (hL z hz).1, has x (hL z hz).1]
    · funext i
      change (e y i (a x i z)).2 = (e y i ((back x z).1 i)).2
      rw [hback x z (hL z hz).1]
  simpa [L, Function.comp_def] using hchange

end OMA.SectorProof

theorem OMA.solution : type_of% @OMA.S_mo_108830.main := by
  refine ⟨OMA.SectorProof.no_chart, ?_, ?_⟩
  · intro E₀ E₁ F G₀ G₁ _ _ _ _ _ _ _ _ _ _ _ _ s t h k
    letI : ChartedSpace (E₀ × E₀) (G₀ × G₀) := prodChartedSpace E₀ G₀ E₀ G₀
    rw [← modelWithCornersSelf_prod] at h
    have hs : Continuous s := continuous_fst.comp h.contMDiff.continuous
    have hid : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) ∞ (id : G₀ → G₀) := contMDiff_id
    have hj : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₀ × E₀) ∞ (fun x : G₀ => (x, x)) := by
      rw [modelWithCornersSelf_prod]
      exact hid.prodMk hid
    refine OMA.SectorProof.sector_manifold (0 : Fin (k + 1)) s hs
      (fun a => (s a, t a)) (fun b => (b, b)) hj
      (fun _ _ h => congrArg Prod.fst h) h _ ?_
    intro g
    constructor
    · intro hg i
      exact Prod.ext (hg i).2 ((hg i).1.symm.trans (hg i).2)
    · intro hg i
      have h₁ := congrArg Prod.fst (hg i)
      have h₂ := congrArg Prod.snd (hg i)
      exact ⟨h₁.trans h₂.symm, h₁⟩
  · intro E₀ E₁ F G₀ G₁ _ _ _ _ _ _ _ _ _ _ _ _ s t hst h k
    subst t
    refine OMA.SectorProof.sector_manifold (0 : Fin (k + 1)) s h.contMDiff.continuous
      s id contMDiff_id (fun _ _ h => h) h _ ?_
    simp
