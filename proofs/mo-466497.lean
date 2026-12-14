import OMAStatements.S_mo_466497

open Set
open OMA.S_mo_466497

namespace MutationProof

private theorem cylinder_eq (a b : ℝ) :
    cylinder a b = Icc (-a) a ×ˢ Metric.closedBall (0 : ℂ) b := by
  ext p
  simp [cylinder, abs_le, dist_zero_right]

private theorem cylinder_convex (a b : ℝ) : Convex ℝ (cylinder a b) := by
  rw [cylinder_eq]
  exact (convex_Icc _ _).prod (convex_closedBall _ _)

private theorem cylinder_closed (a b : ℝ) : IsClosed (cylinder a b) := by
  rw [cylinder_eq]
  exact isClosed_Icc.prod Metric.isClosed_closedBall

private theorem cylinder_inside {a b : ℝ} {p : Space}
    (hx : |p.1| < a) (hz : ‖p.2‖ < b) : p ∈ interior (cylinder a b) := by
  rw [cylinder_eq, interior_prod_eq, interior_Icc]
  exact ⟨abs_lt.mp hx, Metric.ball_subset_interior_closedBall (by
    simpa [Metric.mem_ball, dist_zero_right] using hz)⟩

private theorem cylinder_inside_fst {a b : ℝ} {p : Space}
    (hp : p ∈ interior (cylinder a b)) : |p.1| < a := by
  rw [cylinder_eq, interior_prod_eq, interior_Icc] at hp
  exact abs_lt.mpr hp.1

private noncomputable def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_pi : phase Real.pi = -1 := Complex.exp_pi_mul_I

private theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_coords (a : ℝ) :
    (⟨Real.cos a, Real.sin a⟩ : ℂ) = phase a := by
  apply Complex.ext
  · exact (Complex.exp_ofReal_mul_I_re a).symm
  · exact (Complex.exp_ofReal_mul_I_im a).symm

private def cutoff (r : ℝ) : ℝ := max 0 (min 1 (5 - r))

private theorem cutoff_one {r : ℝ} (hr : r ≤ 4) : cutoff r = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutoff_zero {r : ℝ} (hr : 5 ≤ r) : cutoff r = 0 := by
  unfold cutoff
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private noncomputable def turn (f : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  (p.1, phase (t * f p.1 * cutoff ‖p.2‖) * p.2)

private theorem turn_norm (f : ℝ → ℝ) (t : ℝ) (p : Space) :
    ‖(turn f t p).2‖ = ‖p.2‖ := by
  simp [turn, phase_norm]

private theorem turn_zero (f : ℝ → ℝ) (p : Space) : turn f 0 p = p := by
  simp [turn, phase_zero]

private theorem turn_add (f : ℝ → ℝ) (s t : ℝ) (p : Space) :
    turn f s (turn f t p) = turn f (s + t) p := by
  apply Prod.ext
  · rfl
  · change phase (s * f p.1 * cutoff ‖(turn f t p).2‖) *
      (phase (t * f p.1 * cutoff ‖p.2‖) * p.2) = _
    rw [turn_norm, ← mul_assoc, ← phase_add]
    simp [turn, add_mul]

private theorem continuous_turn {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun tp : ℝ × Space => turn f tp.1 tp.2) := by
  unfold turn phase cutoff
  fun_prop

private noncomputable def turnHomeo (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) : Space ≃ₜ Space where
  toFun := turn f t
  invFun := turn f (-t)
  left_inv p := by rw [turn_add, neg_add_cancel, turn_zero]
  right_inv p := by rw [turn_add, add_neg_cancel, turn_zero]
  continuous_toFun := (continuous_turn hf).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_turn hf).comp (continuous_const.prodMk continuous_id)

private theorem isotopy_turn {f : ℝ → ℝ} (hf : Continuous f)
    (hfix : ∀ x : ℝ, 8 ≤ |x| → f x = 0) (A : Set Space) :
    AmbientIsotopic A (turn f 1 '' A) := by
  refine ⟨fun t => turnHomeo f hf t, ?_, ?_, turn_zero f, rfl⟩
  · exact (continuous_turn hf).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro t p hp
    change turn f (t : ℝ) p = p
    by_cases hx : 8 ≤ |p.1|
    · simp [turn, hfix _ hx, phase_zero]
    · have hz : 5 ≤ ‖p.2‖ :=
        le_of_not_gt fun hz => hp (cylinder_inside (lt_of_not_ge hx) hz)
      simp [turn, cutoff_zero hz, phase_zero]

private theorem turn_one {f : ℝ → ℝ} {p : Space} (hp : ‖p.2‖ ≤ 4) :
    turn f 1 p = (p.1, phase (f p.1) * p.2) := by
  simp [turn, cutoff_one hp]

private theorem collar_mem {a b : ℝ} {g : ℝ → ℝ} {p : Space} :
    p ∈ collar a b g ↔ p.1 ∈ Icc a b ∧
      (p.2 = phase (g p.1) ∨ p.2 = -phase (g p.1)) := by
  simp [collar, phase_coords]

private theorem collar_zero {a b : ℝ} {p : Space} :
    p ∈ collar a b (fun _ => 0) ↔ p.1 ∈ Icc a b ∧ (p.2 = 1 ∨ p.2 = -1) := by
  simp [collar_mem, phase_zero]

private theorem turn_collar {a b : ℝ} {f g k : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, f x + g x = k x) :
    turn f 1 '' collar a b g = collar a b k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hx, hz⟩ := collar_mem.mp hq
    have hn : ‖q.2‖ = 1 := by rcases hz with hz | hz <;> simp [hz, phase_norm]
    rw [turn_one (by rw [hn]; norm_num), collar_mem]
    refine ⟨hx, ?_⟩
    rcases hz with hz | hz <;> simp [hz, ← phase_add, h _ hx]
  · intro hp
    obtain ⟨hx, hz⟩ := collar_mem.mp hp
    rcases hz with hz | hz
    · refine ⟨(p.1, phase (g p.1)), collar_mem.mpr ⟨hx, Or.inl rfl⟩, ?_⟩
      rw [turn_one (by simp [phase_norm]), Prod.ext_iff]
      exact ⟨rfl, by simpa [← phase_add, h _ hx] using hz.symm⟩
    · refine ⟨(p.1, -phase (g p.1)), collar_mem.mpr ⟨hx, Or.inr rfl⟩, ?_⟩
      rw [turn_one (by simp [phase_norm]), Prod.ext_iff]
      exact ⟨rfl, by simpa [mul_neg, ← phase_add, h _ hx] using hz.symm⟩

private theorem point_real (x y : ℝ) : point x y 0 = (x, (y : ℂ)) := rfl

private theorem wire_segment {a b : ℝ} (hab : a < b) (z : ℂ) :
    segment ℝ (a, z) (b, z) = Icc a b ×ˢ {z} := by
  apply Subset.antisymm
  · exact ((convex_Icc a b).prod (convex_singleton z)).segment_subset
      ⟨left_mem_Icc.mpr hab.le, rfl⟩ ⟨right_mem_Icc.mpr hab.le, rfl⟩
  · rintro ⟨x, w⟩ ⟨hx, hw⟩
    change w = z at hw
    subst w
    let t := (x - a) / (b - a)
    have hd : 0 < b - a := sub_pos.mpr hab
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,
        (div_le_one hd).2 (sub_le_sub_right hx.2 _)⟩
    have he := lineMap_mem_segment ℝ (a, z) (b, z) ht
    have htx : t * (b - a) = x - a := div_mul_cancel₀ _ hd.ne'
    have hpt : AffineMap.lineMap (a, z) (b, z) t = (x, z) := by
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext
      · change t * (b - a) + a = x
        linarith
      · change t • (z - z) + z = z
        simp
    rwa [hpt] at he

private theorem segment_union_endpoint (p q : Space) :
    segment ℝ p q ∪ {q} = segment ℝ p q :=
  union_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ p q))

private theorem polyline_subset {S : Set Space} (hS : Convex ℝ S) :
    ∀ l : List Space, (∀ p ∈ l, p ∈ S) → polyline l ⊆ S
  | [], _ => empty_subset _
  | [p], h => singleton_subset_iff.mpr (h p (by simp))
  | p :: q :: l, h => union_subset
      (hS.segment_subset (h p (by simp)) (h q (by simp)))
      (polyline_subset hS (q :: l) (fun r hr => h r (List.mem_cons_of_mem _ hr)))

private def center (T : Set Space) : Set Space :=
  T ∪
    polyline [point (-1) 1 0, point (-4) 1 0, point (-4) 0 0,
      point (-3) 0 0, point (-2) (-1 / 2) (-1), point (-1) (-1) 0] ∪
    polyline [point (-3) (-1) 0, point (-2) (-1 / 2) 1, point (-1) 0 0] ∪
    polyline [point 1 1 0, point 2 (1 / 2) 1, point 3 0 0, point 4 0 0,
      point 5 1 0] ∪
    polyline [point 1 0 0, point 2 (1 / 2) (-1), point 3 1 0,
      point 4 1 0, point 4 3 0, point (-5) 3 0, point (-5) 1 0]

private theorem center_bound {T : Set Space} (hT : T ⊆ sixBox) :
    center T ⊆ cylinder 5 3 := by
  unfold center
  refine union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_
  · intro p hp
    obtain ⟨hx, hy, hz⟩ := hT hp
    refine ⟨hx.trans (by norm_num), ?_⟩
    calc
      ‖p.2‖ = ‖(p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I‖ :=
        congrArg norm (Complex.re_add_im p.2).symm
      _ ≤ ‖(p.2.re : ℂ)‖ + ‖(p.2.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ 3 := by
        simp [Complex.norm_real, Real.norm_eq_abs]
        linarith
  all_goals
    apply polyline_subset (cylinder_convex _ _)
    norm_num [List.forall_mem_cons, cylinder, point, Complex.norm_def, Complex.normSq,
      Real.sqrt_le_iff]

set_option maxHeartbeats 1500000 in
private theorem core_mem {T : Set Space} {p : Space} :
    p ∈ cappedCore T ↔ p ∈ center T ∨
      (p.1 ∈ Icc (-6) (-5) ∧ p.2 = 1) ∨
      (p.1 ∈ Icc (-6) (-3) ∧ p.2 = -1) ∨
      (p.1 ∈ Icc 5 6 ∧ p.2 = 1) ∨
      (p.1 ∈ Icc 1 6 ∧ p.2 = -1) := by
  have hL : segment ℝ (point (-5) 1 0) (point (-6) 1 0) =
      Icc (-6 : ℝ) (-5) ×ˢ {(1 : ℂ)} := by
    rw [segment_symm ℝ]
    simpa [point_real] using wire_segment (by norm_num : (-6 : ℝ) < -5) (1 : ℂ)
  have hl : segment ℝ (point (-6) (-1) 0) (point (-3) (-1) 0) =
      Icc (-6 : ℝ) (-3) ×ˢ {(-1 : ℂ)} := by
    simpa [point_real] using wire_segment (by norm_num : (-6 : ℝ) < -3) (-1 : ℂ)
  have hR : segment ℝ (point 5 1 0) (point 6 1 0) =
      Icc (5 : ℝ) 6 ×ˢ {(1 : ℂ)} := by
    simpa [point_real] using wire_segment (by norm_num : (5 : ℝ) < 6) (1 : ℂ)
  have hr : segment ℝ (point 1 (-1) 0) (point 6 (-1) 0) =
      Icc (1 : ℝ) 6 ×ˢ {(-1 : ℂ)} := by
    simpa [point_real] using wire_segment (by norm_num : (1 : ℝ) < 6) (-1 : ℂ)
  simp only [cappedCore, center, polyline, segment_union_endpoint]
  rw [hL, hl, hR, hr]
  simp only [mem_union, mem_prod, mem_singleton_iff]
  tauto

private def straight (T : Set Space) : Set Space :=
  cappedCore T ∪ collar (-8) (-6) (fun _ => 0) ∪ collar 6 8 (fun _ => 0)

private theorem straight_mem {T : Set Space} {p : Space} :
    p ∈ straight T ↔ p ∈ center T ∨
      (p.1 ∈ Icc (-8) (-5) ∧ p.2 = 1) ∨
      (p.1 ∈ Icc (-8) (-3) ∧ p.2 = -1) ∨
      (p.1 ∈ Icc 5 8 ∧ p.2 = 1) ∨
      (p.1 ∈ Icc 1 8 ∧ p.2 = -1) := by
  simp only [straight, mem_union, core_mem, collar_zero, mem_Icc]
  grind

private theorem fourEnds_mem {p : Space} :
    p ∈ fourEnds 6 ↔ (p.1 = -6 ∨ p.1 = 6) ∧ (p.2 = 1 ∨ p.2 = -1) := by
  simp only [fourEnds, point_real, Complex.ofReal_one, Complex.ofReal_neg,
    mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
  tauto

private theorem core_bound {T : Set Space} (hT : T ⊆ sixBox) :
    cappedCore T ⊆ mutationBall := by
  intro p hp
  rcases core_mem.mp hp with hc | h | h | h | h
  · obtain ⟨hx, hz⟩ := center_bound hT hc
    exact ⟨hx.trans (by norm_num), hz.trans (by norm_num)⟩
  all_goals
    obtain ⟨⟨hl, hr⟩, hz⟩ := h
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num [hz]⟩

private theorem straight_cut {T : Set Space} (hT : T ⊆ sixBox) :
    straight T ∩ mutationBall = cappedCore T := by
  ext p
  constructor
  · rintro ⟨hp, hball⟩
    have hx : -6 ≤ p.1 ∧ p.1 ≤ 6 := abs_le.mp hball.1
    simp only [straight_mem, mem_Icc] at hp
    simp only [core_mem, mem_Icc]
    grind
  · exact fun hp => ⟨Or.inl (Or.inl hp), core_bound hT hp⟩

private theorem straight_frontier {T : Set Space} (hT : T ⊆ sixBox) :
    straight T ∩ frontier mutationBall = fourEnds 6 := by
  ext p
  rw [fourEnds_mem]
  constructor
  · rintro ⟨hp, hf⟩
    rw [frontier, (show IsClosed mutationBall from cylinder_closed 6 4).closure_eq] at hf
    have hx : -6 ≤ p.1 ∧ p.1 ≤ 6 := abs_le.mp hf.1.1
    have hcore := core_mem.mp (show p ∈ cappedCore T by
      rw [← straight_cut hT]; exact ⟨hp, hf.1⟩)
    rcases hcore with hc | h | h | h | h
    · obtain ⟨hb, hz⟩ := center_bound hT hc
      have hh : ‖p.2‖ < 4 := lt_of_le_of_lt hz (by norm_num)
      exact (hf.2 (cylinder_inside (lt_of_le_of_lt hb (by norm_num)) hh)).elim
    all_goals
      have hz : ‖p.2‖ < 4 := by norm_num [h.2]
      have hxb : ¬ |p.1| < (6 : ℝ) := fun hlt => hf.2 (cylinder_inside hlt hz)
      rw [abs_lt] at hxb
      grind
  · rintro ⟨hx, hz⟩
    constructor
    · simp only [straight_mem, mem_Icc]
      grind
    · rw [frontier, (show IsClosed mutationBall from cylinder_closed 6 4).closure_eq]
      refine ⟨⟨abs_le.mpr (by grind), ?_⟩, ?_⟩
      · rcases hz with hz | hz <;> norm_num [hz]
      · intro hi
        have hh := abs_lt.mp (cylinder_inside_fst hi)
        grind

private theorem straight_local {T : Set Space} (hT : T ⊆ sixBox) :
    StraightAtEnds (straight T) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro p hp
  obtain ⟨hx, hz⟩ := fourEnds_mem.mp hp
  ext q
  simp only [mem_inter_iff, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq,
    mem_ofPred_eq, straight_mem, mem_Icc]
  have hsep : ¬ dist (1 : ℂ) (-1) < 1 / 2 := by
    rw [dist_eq_norm, show (1 : ℂ) - -1 = 2 by ring]
    norm_num
  have hsep' : ¬ dist (-1 : ℂ) 1 < 1 / 2 := by simpa [dist_comm] using hsep
  constructor
  · rintro ⟨hq, hqx, hqz⟩
    refine ⟨?_, hqx, hqz⟩
    rw [abs_lt] at hqx
    rcases hq with hc | h | h | h | h
    · have hxc := abs_le.mp (center_bound hT hc).1
      grind
    all_goals grind
  · rintro ⟨hqz, hqx, hqd⟩
    refine ⟨?_, hqx, hqd⟩
    rw [abs_lt] at hqx
    grind

private noncomputable def untwist (x : ℝ) : ℝ := Real.pi * max 0 (1 - |x + 7|)

private theorem untwist_zero {x : ℝ} (hx : x ≤ -8 ∨ -6 ≤ x) : untwist x = 0 := by
  have h : 1 ≤ |x + 7| := by
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  simp [untwist, max_eq_left (sub_nonpos.mpr h)]

private theorem untwist_left {x : ℝ} (hx : x ∈ Icc (-8) (-6)) :
    untwist x + Real.pi * (|x + 7| - 1) = 0 := by
  have hab : |x + 7| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [untwist, max_eq_right (sub_nonneg.mpr hab)]
  ring

private theorem turn_image_eq {f : ℝ → ℝ} {A B : Set Space}
    (hf : Continuous f) (hfix : ∀ x : ℝ, 8 ≤ |x| → f x = 0)
    (h : turn f 1 '' A = B) : AmbientIsotopic A B := h ▸ isotopy_turn hf hfix A

private theorem untwist_isotopy {T : Set Space} (hT : T ⊆ sixBox) :
    AmbientIsotopic (upperTangle T) (straight T) := by
  apply turn_image_eq (f := untwist)
  · unfold untwist
    fun_prop
  · intro x hx
    apply untwist_zero
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h] at hx
      exact Or.inr (by linarith)
    · rw [abs_of_nonpos (le_of_not_ge h)] at hx
      exact Or.inl (by linarith)
  · have hc : turn untwist 1 '' cappedCore T = cappedCore T := by
      calc
        _ = id '' cappedCore T := by
          apply image_congr
          intro p hp
          obtain ⟨hx, hz⟩ := core_bound hT hp
          rw [turn_one hz, untwist_zero (Or.inr (abs_le.mp hx).1), phase_zero, one_mul]
          rfl
        _ = _ := image_id _
    unfold upperTangle straight
    rw [image_union, image_union, hc, turn_collar (fun _ hx => untwist_left hx)]
    rw [turn_collar (k := fun _ => 0) (fun x hx =>
      by simp [untwist_zero (Or.inr (by linarith [hx.1]))])]

private def mutated (T : Set Space) : Set Space :=
  halfTurn Axis.longitudinal '' cappedCore T ∪
    collar (-8) (-6) (fun _ => 0) ∪ collar 6 8 (fun _ => 0)

private theorem collar_flip_end {T : Set Space} {p : Space}
    (hp : p ∈ collar (-8) (-6) (fun _ => 0) ∨ p ∈ collar 6 8 (fun _ => 0))
    (hb : p ∈ mutationBall) : p ∈ halfTurn Axis.longitudinal '' cappedCore T := by
  refine ⟨halfTurn Axis.longitudinal p, ?_, ?_⟩
  · have hx := abs_le.mp hb.1
    simp only [collar_zero, mem_Icc] at hp
    simp only [core_mem, halfTurn, mem_Icc]
    grind
  · simp [halfTurn]

private theorem mutation_step {T : Set Space} (hT : T ⊆ sixBox) :
    ConwayMutation (straight T) (mutated T) := by
  refine ⟨Homeomorph.refl Space, Axis.longitudinal, ?_, ?_, straight_local hT, ?_⟩
  · change id '' mutationBall ⊆ interior outerBall
    rw [image_id]
    intro p hp
    exact cylinder_inside (lt_of_le_of_lt hp.1 (by norm_num))
      (lt_of_le_of_lt hp.2 (by norm_num))
  · change straight T ∩ id '' frontier mutationBall = id '' fourEnds 6
    simpa only [image_id] using straight_frontier hT
  · change mutated T = (straight T \ id '' mutationBall) ∪
      id '' (halfTurn Axis.longitudinal '' (id ⁻¹' straight T ∩ mutationBall))
    rw [image_id, image_id, preimage_id, straight_cut hT]
    ext p
    simp only [mutated, straight, mem_union, mem_sdiff]
    have hc : p ∈ cappedCore T → p ∈ mutationBall := fun hp => core_bound hT hp
    have he := @collar_flip_end T p
    tauto

private noncomputable def retwist (x : ℝ) : ℝ := Real.pi * max 0 (min 1 ((8 - |x|) / 2))

private theorem retwist_zero {x : ℝ} (hx : 8 ≤ |x|) : retwist x = 0 := by
  have hh : (8 - |x|) / 2 ≤ 0 := by linarith
  simp [retwist, min_eq_right (show (8 - |x|) / 2 ≤ 1 by linarith), max_eq_left hh]

private theorem retwist_core {x : ℝ} (hx : |x| ≤ 6) : retwist x = Real.pi := by
  simp [retwist, min_eq_left (show 1 ≤ (8 - |x|) / 2 by linarith)]

private theorem retwist_on_collar {x : ℝ} (hx : 6 ≤ |x|) (hX : |x| ≤ 8) :
    retwist x = Real.pi * (8 - |x|) / 2 := by
  unfold retwist
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private theorem retwist_isotopy {T : Set Space} (hT : T ⊆ sixBox) :
    AmbientIsotopic (mutated T) (lowerTangle T) := by
  apply turn_image_eq (f := retwist)
  · unfold retwist
    fun_prop
  · exact fun _ => retwist_zero
  · have hc : turn retwist 1 '' (halfTurn Axis.longitudinal '' cappedCore T) =
          cappedCore T := by
      rw [image_image]
      calc
        _ = id '' cappedCore T := by
          apply image_congr
          intro p hp
          obtain ⟨hx, hz⟩ := core_bound hT hp
          have hh : ‖(halfTurn Axis.longitudinal p).2‖ ≤ 4 := by
            simpa [halfTurn] using hz
          rw [turn_one hh]
          simp [halfTurn, retwist_core hx, phase_pi]
        _ = _ := image_id _
    have hl : ∀ x ∈ Icc (-8 : ℝ) (-6),
        retwist x + 0 = Real.pi * (x + 8) / 2 := by
      intro x hx
      have ha : |x| = -x := abs_of_nonpos (by linarith [hx.2])
      rw [add_zero, retwist_on_collar (by rw [ha]; linarith [hx.2])
        (by rw [ha]; linarith [hx.1]), ha]
      ring
    have hr : ∀ x ∈ Icc (6 : ℝ) 8, retwist x + 0 = Real.pi * (8 - x) / 2 := by
      intro x hx
      have ha : |x| = x := abs_of_nonneg (by linarith [hx.1])
      rw [add_zero, retwist_on_collar (by rw [ha]; exact hx.1)
        (by rw [ha]; exact hx.2), ha]
    unfold mutated lowerTangle
    rw [image_union, image_union, hc, turn_collar hl, turn_collar hr]

theorem solve (T : Set Space) (hT : T ⊆ sixBox) :
    ConwayMutants (upperTangle T) (lowerTangle T) :=
  ⟨straight T, mutated T, untwist_isotopy hT, mutation_step hT, retwist_isotopy hT⟩

end MutationProof

theorem OMA.solution : type_of% @OMA.S_mo_466497.main := by
  rintro T ⟨n, arcs, loops, hca, hcl, hinj, hrange, hbox, hrest⟩
  exact MutationProof.solve T hbox
