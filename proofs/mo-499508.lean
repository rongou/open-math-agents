import OMAStatements.S_mo_499508

open OMA.S_mo_499508

namespace OMA.P_mo_499508
open MeasureTheory Set ProbabilityTheory
open scoped Classical

lemma C_eq : C = Metric.closedBall (0 : E) 2 := rfl

lemma volC : volume C ≠ ⊤ := by rw [C_eq]; exact measure_closedBall_lt_top.ne

lemma mem_feas (l : List E) (x : E) : x ∈ feasible l ↔ ‖x‖ ≤ 2 ∧ ∀ c ∈ l, 2 ≤ dist x c := by
  simp [feasible, C_eq, Metric.mem_ball, not_lt]

lemma feas_sub (l : List E) : feasible l ⊆ C := sdiff_subset

lemma feas_meas (l : List E) : MeasurableSet (feasible l) :=
  (Metric.isClosed_closedBall.sdiff
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball)).measurableSet

lemma pos_aux {S T : Set E} (hS : MeasurableSet S) (hSC : S ⊆ C) (hTS : T ⊆ S)
    (hT : volume T ≠ 0) : 0 < cond volume S T := by
  rw [cond_apply hS, inter_eq_right.2 hTS]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top volC (measure_mono hSC))) hT

lemma int_le_one {S : Set E} {f : E → ℝ} (hf : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂(cond volume S) ≤ 1 := by
  by_cases hi : Integrable f (cond volume S)
  · calc ∫ x, f x ∂(cond volume S) ≤ ∫ _, (1 : ℝ) ∂(cond volume S) :=
          integral_mono hi (integrable_const 1) hf
      _ = (cond volume S).real univ := by simp
      _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · rw [integral_undef hi]; norm_num

lemma int_lt_one {S T : Set E} (hS : MeasurableSet S) (hSC : S ⊆ C) (hTS : T ⊆ S)
    (hT : volume T ≠ 0) {f : E → ℝ} (hf : ∀ x, f x ≤ 1) (hfT : ∀ x ∈ T, f x < 1) :
    ∫ x, f x ∂(cond volume S) < 1 := by
  by_cases hi : Integrable f (cond volume S)
  · have hS0 : volume S ≠ 0 := fun h => hT (measure_mono_null hTS h)
    have : IsProbabilityMeasure (cond volume S) :=
      cond_isProbabilityMeasure_of_finite hS0 (ne_top_of_le_ne_top volC (measure_mono hSC))
    have h1 : 0 < ∫ x, (1 - f x) ∂(cond volume S) := by
      rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.2 (hf x))
        ((integrable_const 1).sub hi)]
      refine lt_of_lt_of_le (pos_aux hS hSC hTS hT) (measure_mono fun x hx => ?_)
      simp only [Function.mem_support]
      linarith [hfT x hx]
    rw [integral_sub (integrable_const 1) hi] at h1
    simp at h1
    linarith
  · rw [integral_undef hi]; norm_num

lemma int_pos {S T : Set E} (hS : MeasurableSet S) (hSC : S ⊆ C) (hTS : T ⊆ S)
    (hT : volume T ≠ 0) {f : E → ℝ} (hm : StronglyMeasurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (hfT : ∀ x ∈ T, 0 < f x) : 0 < ∫ x, f x ∂(cond volume S) := by
  have hi : Integrable f (cond volume S) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 x, h1 x])
  rw [integral_pos_iff_support_of_nonneg h0 hi]
  exact lt_of_lt_of_le (pos_aux hS hSC hTS hT) (measure_mono fun x hx => (hfT x hx).ne')

lemma meas_int {α : Type*} [MeasurableSpace α] (f : α → E → ℝ)
    (hf : StronglyMeasurable (fun p : α × E => f p.1 p.2)) (S : α → Set E)
    (hS : MeasurableSet {p : α × E | p.2 ∈ S p.1}) :
    StronglyMeasurable (fun a => ∫ x, f a x ∂(cond volume (S a))) := by
  have hSa : ∀ a, MeasurableSet (S a) := fun a => measurable_prodMk_left hS
  have e : (fun a => ∫ x, f a x ∂(cond volume (S a))) =
      fun a => ((volume (S a))⁻¹).toReal * ∫ x, (S a).indicator (f a) x := by
    funext a
    rw [ProbabilityTheory.cond, integral_smul_measure, integral_indicator (hSa a)]
    rfl
  rw [e]
  refine StronglyMeasurable.mul ?_ ?_
  · exact ((measurable_measure_prodMk_left hS).inv.ennreal_toReal).stronglyMeasurable
  · have := (hf.indicator hS).integral_prod_right' (ν := (volume : Measure E))
    convert this using 3 with a x
    rfl

noncomputable def F3 (a : E × E × E) : ℝ :=
  ∫ c₄ : E, (if fits5 ![a.1, a.2.1, a.2.2, c₄] then (1 : ℝ) else 0)
    ∂(cond volume (feasible [a.1, a.2.1, a.2.2]))

noncomputable def F2 (a : E × E) : ℝ :=
  ∫ c₃ : E, F3 (a.1, a.2, c₃) ∂(cond volume (feasible [a.1, a.2]))

noncomputable def F1 (c₁ : E) : ℝ :=
  ∫ c₂ : E, F2 (c₁, c₂) ∂(cond volume (feasible [c₁]))

lemma p_eq : p = ∫ c₁, F1 c₁ ∂(cond volume C) := rfl

lemma fits5_closed :
    IsClosed {p : (E × E × E) × E | fits5 ![p.1.1, p.1.2.1, p.1.2.2, p.2]} := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp (by rw [C_eq]; exact isCompact_closedBall 0 2)
  have hc : IsClosed {q : ((E × E × E) × E) × C | 2 ≤ dist q.1.1.1 (q.2 : E) ∧
      2 ≤ dist q.1.1.2.1 (q.2 : E) ∧ 2 ≤ dist q.1.1.2.2 (q.2 : E) ∧ 2 ≤ dist q.1.2 (q.2 : E)} := by
    simp only [ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;>
      (refine isClosed_le continuous_const ?_; fun_prop)
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext p
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨(p, ⟨c, hc⟩), ⟨h 0, h 1, h 2, h 3⟩, rfl⟩
  · rintro ⟨⟨q, c, hc⟩, ⟨h0, h1, h2, h3⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]

lemma feas3 : MeasurableSet {p : (E × E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2.1, p.1.2.2]} := by
  have : {p : (E × E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2.1, p.1.2.2]} =
      {p | ‖p.2‖ ≤ 2 ∧ 2 ≤ dist p.2 p.1.1 ∧ 2 ≤ dist p.2 p.1.2.1 ∧ 2 ≤ dist p.2 p.1.2.2} := by
    ext p; simp [mem_feas]
  rw [this]
  simp only [ofPred_and]
  refine IsClosed.measurableSet (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))) <;>
    first
    | (refine isClosed_le ?_ continuous_const; fun_prop)
    | (refine isClosed_le continuous_const ?_; fun_prop)

lemma feas2 : MeasurableSet {p : (E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2]} := by
  have : {p : (E × E) × E | p.2 ∈ feasible [p.1.1, p.1.2]} =
      {p | ‖p.2‖ ≤ 2 ∧ 2 ≤ dist p.2 p.1.1 ∧ 2 ≤ dist p.2 p.1.2} := by
    ext p; simp [mem_feas]
  rw [this]
  simp only [ofPred_and]
  refine IsClosed.measurableSet (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;>
    first
    | (refine isClosed_le ?_ continuous_const; fun_prop)
    | (refine isClosed_le continuous_const ?_; fun_prop)

lemma feas1 : MeasurableSet {p : E × E | p.2 ∈ feasible [p.1]} := by
  have : {p : E × E | p.2 ∈ feasible [p.1]} = {p | ‖p.2‖ ≤ 2 ∧ 2 ≤ dist p.2 p.1} := by
    ext p; simp [mem_feas]
  rw [this]
  simp only [ofPred_and]
  refine IsClosed.measurableSet (IsClosed.inter ?_ ?_) <;>
    first
    | (refine isClosed_le ?_ continuous_const; fun_prop)
    | (refine isClosed_le continuous_const ?_; fun_prop)

lemma ind_meas : StronglyMeasurable
    (fun p : (E × E × E) × E => if fits5 ![p.1.1, p.1.2.1, p.1.2.2, p.2] then (1 : ℝ) else 0) :=
  (Measurable.ite fits5_closed.measurableSet measurable_const measurable_const).stronglyMeasurable

lemma hm3 : StronglyMeasurable F3 := by
  have h := meas_int (α := E × E × E)
    (fun a c₄ => if fits5 ![a.1, a.2.1, a.2.2, c₄] then (1 : ℝ) else 0) ind_meas
    (fun a => feasible [a.1, a.2.1, a.2.2]) feas3
  exact h

lemma hm2 : StronglyMeasurable F2 := by
  have hf : StronglyMeasurable (fun p : (E × E) × E => F3 (p.1.1, p.1.2, p.2)) :=
    hm3.comp_measurable (by fun_prop)
  have h := meas_int (α := E × E) (fun a c₃ => F3 (a.1, a.2, c₃)) hf
    (fun a => feasible [a.1, a.2]) feas2
  exact h

lemma hm1 : StronglyMeasurable F1 := by
  have h := meas_int (α := E) (fun a c₂ => F2 (a, c₂)) hm2 (fun a => feasible [a]) feas1
  exact h

lemma F3_nn (a) : 0 ≤ F3 a := integral_nonneg fun _ => by dsimp only; split_ifs <;> norm_num
lemma F3_le (a) : F3 a ≤ 1 := int_le_one fun _ => by split_ifs <;> norm_num
lemma F2_nn (a) : 0 ≤ F2 a := integral_nonneg fun _ => F3_nn _
lemma F2_le (a) : F2 a ≤ 1 := int_le_one fun _ => F3_le _
lemma F1_nn (a) : 0 ≤ F1 a := integral_nonneg fun _ => F2_nn _
lemma F1_le (a) : F1 a ≤ 1 := int_le_one fun _ => F2_le _

noncomputable def pt (u v : ℝ) : E := !₂[u, v]

lemma dist_pt (x : E) (s t : ℝ) : dist x (pt s t) = √((x 0 - s) ^ 2 + (x 1 - t) ^ 2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma norm_x (x : E) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma pt0 (u v : ℝ) : (pt u v) 0 = u := by simp [pt]
lemma pt1 (u v : ℝ) : (pt u v) 1 = v := by simp [pt]

lemma ge_of (u v s t r : ℝ) (hr : 0 ≤ r) (h : r ^ 2 ≤ (u - s) ^ 2 + (v - t) ^ 2) :
    r ≤ dist (pt u v) (pt s t) := by
  rw [dist_pt, pt0, pt1]; exact (Real.le_sqrt hr (by positivity)).2 h

lemma norm_le_of (u v r : ℝ) (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 ≤ r ^ 2) : ‖pt u v‖ ≤ r := by
  rw [norm_x, pt0, pt1, ← Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt h

lemma far {x y b b' : E} (hx : dist x b < 0.05) (hy : dist y b' < 0.05) (h : 2.1 ≤ dist b b') :
    2 ≤ dist x y := by
  have := dist_triangle b x b'
  have := dist_triangle x y b'
  rw [dist_comm b x] at *
  linarith

lemma inC {x b : E} (hx : dist x b < 0.05) (h : ‖b‖ ≤ 1.95) : ‖x‖ ≤ 2 := by
  have := norm_sub_norm_le x b
  rw [← dist_eq_norm] at this
  linarith

lemma vol_ball (b : E) : volume (Metric.ball b 0.05) ≠ 0 :=
  (Metric.measure_ball_pos volume b (by norm_num)).ne'

-- pentagon
noncomputable def b1 : E := pt 0 1.9
noncomputable def b2 : E := pt 1.81 0.59
noncomputable def b3 : E := pt 1.12 (-1.54)
noncomputable def b4 : E := pt (-1.12) (-1.54)
noncomputable def b5 : E := pt (-1.81) 0.59

lemma F3_pos (c₁ c₂ c₃ : E) (h1 : dist c₁ b1 < 0.05) (h2 : dist c₂ b2 < 0.05)
    (h3 : dist c₃ b3 < 0.05) : 0 < F3 (c₁, c₂, c₃) := by
  have hm : StronglyMeasurable (fun x : E => (fun p : (E × E × E) × E =>
      if fits5 ![p.1.1, p.1.2.1, p.1.2.2, p.2] then (1 : ℝ) else 0) ((c₁, c₂, c₃), x)) :=
    ind_meas.comp_measurable (by fun_prop : Measurable fun x : E => ((c₁, c₂, c₃), x))
  dsimp only at hm
  suffices key : 0 < ∫ x, (if fits5 ![c₁, c₂, c₃, x] then (1 : ℝ) else 0)
      ∂(cond volume (feasible [c₁, c₂, c₃])) by exact key
  refine int_pos (T := Metric.ball b4 0.05) (feas_meas _) (feas_sub _) ?_ (vol_ball _) hm
    (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) ?_
  · intro x hx
    rw [Metric.mem_ball] at hx
    rw [mem_feas]
    refine ⟨inC hx (norm_le_of _ _ _ (by norm_num) (by norm_num)), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨far hx h1 (ge_of _ _ _ _ _ (by norm_num) (by norm_num)),
      far hx h2 (ge_of _ _ _ _ _ (by norm_num) (by norm_num)),
      far hx h3 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))⟩
  · intro x hx
    rw [Metric.mem_ball] at hx
    have h5 : dist b5 b5 < 0.05 := by rw [dist_self]; norm_num
    have : fits5 ![c₁, c₂, c₃, x] := by
      refine ⟨b5, ?_, ?_⟩
      · rw [C_eq, mem_closedBall_zero_iff]; exact norm_le_of _ _ _ (by norm_num) (by norm_num)
      · intro i
        fin_cases i
        · exact far h1 h5 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))
        · exact far h2 h5 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))
        · exact far h3 h5 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))
        · exact far hx h5 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))
    simp [this]

lemma F2_pos (c₁ c₂ : E) (h1 : dist c₁ b1 < 0.05) (h2 : dist c₂ b2 < 0.05) :
    0 < F2 (c₁, c₂) := by
  have hm : StronglyMeasurable (fun x : E => F3 (c₁, c₂, x)) :=
    hm3.comp_measurable (by fun_prop : Measurable fun x : E => (c₁, c₂, x))
  suffices key : 0 < ∫ x, F3 (c₁, c₂, x) ∂(cond volume (feasible [c₁, c₂])) by exact key
  refine int_pos (T := Metric.ball b3 0.05) (feas_meas _) (feas_sub _) ?_ (vol_ball _)
    hm
    (fun _ => F3_nn _) (fun _ => F3_le _) (fun x hx => F3_pos _ _ _ h1 h2 hx)
  intro x hx
  rw [Metric.mem_ball] at hx
  rw [mem_feas]
  refine ⟨inC hx (norm_le_of _ _ _ (by norm_num) (by norm_num)), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨far hx h1 (ge_of _ _ _ _ _ (by norm_num) (by norm_num)),
    far hx h2 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))⟩

lemma F1_pos (c₁ : E) (h1 : dist c₁ b1 < 0.05) : 0 < F1 c₁ := by
  have hm : StronglyMeasurable (fun x : E => F2 (c₁, x)) :=
    hm2.comp_measurable (by fun_prop : Measurable fun x : E => (c₁, x))
  suffices key : 0 < ∫ x, F2 (c₁, x) ∂(cond volume (feasible [c₁])) by exact key
  refine int_pos (T := Metric.ball b2 0.05) (feas_meas _) (feas_sub _) ?_ (vol_ball _)
    hm
    (fun _ => F2_nn _) (fun _ => F2_le _) (fun x hx => F2_pos _ _ h1 hx)
  intro x hx
  rw [Metric.mem_ball] at hx
  rw [mem_feas]
  refine ⟨inC hx (norm_le_of _ _ _ (by norm_num) (by norm_num)), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact far hx h1 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))

-- triangle cover
noncomputable def a1 : E := pt 1.6 0
noncomputable def a2 : E := pt (-0.8) 1.4
noncomputable def a3 : E := pt (-0.8) (-1.4)

lemma cover (x : E) (hx : ‖x‖ ≤ 2) :
    dist x a1 < 1.9 ∨ dist x a2 < 1.9 ∨ dist x a3 < 1.9 := by
  have hq : x 0 ^ 2 + x 1 ^ 2 ≤ 4 := by
    rw [norm_x] at hx
    have := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)
    nlinarith [Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  simp only [a1, a2, a3, dist_pt, Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.9)]
  generalize x 0 = x0 at *
  generalize x 1 = x1 at *
  rcases le_total (1.4*x1) (2.4*x0) with h1 | h1 <;>
    rcases le_total (-1.4*x1) (2.4*x0) with h2 | h2
  · left; nlinarith
  · right; right; nlinarith
  · right; left; nlinarith
  · rcases le_total x1 0 with h3 | h3
    · right; right; nlinarith
    · right; left; nlinarith

lemma near {x c a : E} (h : dist x a < 1.9) (hc : dist c a < 0.05) : dist x c < 2 := by
  have := dist_triangle x a c
  rw [dist_comm a c] at this
  linarith

lemma F3_zero (c₁ c₂ c₃ : E) (h1 : dist c₁ a1 < 0.05) (h2 : dist c₂ a2 < 0.05)
    (h3 : dist c₃ a3 < 0.05) : F3 (c₁, c₂, c₃) = 0 := by
  have : feasible [c₁, c₂, c₃] = ∅ := by
    ext x
    simp only [mem_feas, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx hd1 hd2
    rcases cover x hx with h | h | h
    · linarith [near h h1]
    · linarith [near h h2]
    · exact near h h3
  simp [F3, this]

lemma F2_lt (c₁ c₂ : E) (h1 : dist c₁ a1 < 0.05) (h2 : dist c₂ a2 < 0.05) :
    F2 (c₁, c₂) < 1 := by
  suffices key : ∫ x, F3 (c₁, c₂, x) ∂(cond volume (feasible [c₁, c₂])) < 1 by exact key
  refine int_lt_one (T := Metric.ball a3 0.05) (feas_meas _) (feas_sub _) ?_ (vol_ball _)
    (fun _ => F3_le _) (fun x hx => by rw [F3_zero _ _ _ h1 h2 hx]; norm_num)
  intro x hx
  rw [Metric.mem_ball] at hx
  rw [mem_feas]
  refine ⟨inC hx (norm_le_of _ _ _ (by norm_num) (by norm_num)), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨far hx h1 (ge_of _ _ _ _ _ (by norm_num) (by norm_num)),
    far hx h2 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))⟩

lemma F1_lt (c₁ : E) (h1 : dist c₁ a1 < 0.05) : F1 c₁ < 1 := by
  suffices key : ∫ x, F2 (c₁, x) ∂(cond volume (feasible [c₁])) < 1 by exact key
  refine int_lt_one (T := Metric.ball a2 0.05) (feas_meas _) (feas_sub _) ?_ (vol_ball _)
    (fun _ => F2_le _) (fun x hx => F2_lt _ _ h1 hx)
  intro x hx
  rw [Metric.mem_ball] at hx
  rw [mem_feas]
  refine ⟨inC hx (norm_le_of _ _ _ (by norm_num) (by norm_num)), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact far hx h1 (ge_of _ _ _ _ _ (by norm_num) (by norm_num))

lemma ballC {b : E} (h : ‖b‖ ≤ 1.95) : Metric.ball b 0.05 ⊆ C := by
  intro x hx
  rw [C_eq, mem_closedBall_zero_iff]
  exact inC (Metric.mem_ball.1 hx) h

lemma C_meas : MeasurableSet C := by rw [C_eq]; exact measurableSet_closedBall

end OMA.P_mo_499508

open OMA.P_mo_499508 in
theorem OMA.solution : type_of% @OMA.S_mo_499508.main := by
  rw [p_eq]
  constructor
  · exact int_pos (T := Metric.ball b1 0.05) C_meas subset_rfl
      (ballC (norm_le_of _ _ _ (by norm_num) (by norm_num))) (vol_ball _) hm1
      (fun _ => F1_nn _) (fun _ => F1_le _) (fun x hx => F1_pos _ hx)
  · exact int_lt_one (T := Metric.ball a1 0.05) C_meas subset_rfl
      (ballC (norm_le_of _ _ _ (by norm_num) (by norm_num))) (vol_ball _)
      (fun _ => F1_le _) (fun x hx => F1_lt _ hx)
