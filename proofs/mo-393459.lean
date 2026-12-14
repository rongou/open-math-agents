import OMAStatements.S_mo_393459
import Mathlib

-- Problem: mo-393459
-- Upstream: https://mathoverflow.net/questions/393459
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_393459

open OMA.S_mo_393459 Set

variable {X : Type} [MetricSpace X]

def seg (x y : X) : Set X := {p | dist x p + dist p y = dist x y}

theorem mem_seg_comm {x y p : X} : p ∈ seg x y ↔ p ∈ seg y x := by
  simp [seg, dist_comm y, dist_comm p x, add_comm]

theorem geodesic_dist_left {x y : X} {g : ℝ → X} (h : IsGeodesicSegment x y g)
    {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : dist x (g t) = t := by
  simpa [h.1, abs_of_nonpos (neg_nonpos.mpr ht.1)] using
    h.2.2 0 (left_mem_Icc.mpr dist_nonneg) t ht

theorem geodesic_dist_right {x y : X} {g : ℝ → X} (h : IsGeodesicSegment x y g)
    {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : dist (g t) y = dist x y - t := by
  simpa [h.2.1, abs_of_nonpos (sub_nonpos.mpr ht.2)] using
    h.2.2 t ht (dist x y) (right_mem_Icc.mpr dist_nonneg)

theorem geodesic_mem_seg {x y : X} {g : ℝ → X} (h : IsGeodesicSegment x y g)
    {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) : g t ∈ seg x y := by
  show dist x (g t) + dist (g t) y = _
  rw [geodesic_dist_left h ht, geodesic_dist_right h ht]
  ring

theorem geodesic_continuousOn {x y : X} {g : ℝ → X} (h : IsGeodesicSegment x y g) :
    ContinuousOn g (Icc 0 (dist x y)) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (Isometry.of_dist_eq (fun (s t : Icc 0 (dist x y)) => by
      change dist (g s) (g t) = dist (s : ℝ) (t : ℝ)
      rw [Real.dist_eq]
      exact h.2.2 s s.2 t t.2)).continuous

theorem hyp_shared_point {x y z p q : X} (h : IsZeroHyperbolic X)
    (hp : p ∈ seg x y) (hq : q ∈ seg x z)
    (he : dist x p = dist x q)
    (hle : 2 * dist x p ≤ dist x y + dist x z - dist y z) : p = q := by
  change dist x p + dist p y = dist x y at hp
  change dist x q + dist q z = dist x z at hq
  have hb : dist p z ≤ dist x z - dist x p := by
    have hh := h p z x y
    rw [dist_comm z y, dist_comm z x, dist_comm p x] at hh
    rcases le_max_iff.mp hh with hh | hh <;> linarith
  have hh := h p q x z
  rw [dist_comm p x, dist_comm q x] at hh
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  rcases le_max_iff.mp hh with hh | hh <;> linarith

theorem hyp_seg {x y p : X} {g : ℝ → X} (h : IsZeroHyperbolic X)
    (hg : IsGeodesicSegment x y g) (hp : p ∈ seg x y) :
    ∃ t ∈ Icc 0 (dist x y), g t = p := by
  have he : dist x p + dist p y = dist x y := hp
  have ht : dist x p ∈ Icc 0 (dist x y) := ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := y)]⟩
  refine ⟨_, ht, hyp_shared_point h (geodesic_mem_seg hg ht) hp (geodesic_dist_left hg ht) ?_⟩
  rw [geodesic_dist_left hg ht, dist_self]
  linarith [dist_nonneg (x := p) (y := y)]

theorem hyp_center (hg : IsGeodesicSpace X) (h : IsZeroHyperbolic X) :
    HasTripodCenters X := by
  intro x y z
  obtain ⟨f, hf⟩ := hg x y
  obtain ⟨g, hg'⟩ := hg x z
  let t := (dist x y + dist x z - dist y z) / 2
  have ht : t ∈ Icc 0 (dist x y) := by
    constructor <;> dsimp [t]
    · linarith [dist_triangle y x z, dist_comm y x]
    · linarith [dist_triangle x y z]
  have ht' : t ∈ Icc 0 (dist x z) := by
    refine ⟨ht.1, ?_⟩
    dsimp [t]
    linarith [dist_triangle x z y, dist_comm z y]
  have he : f t = g t := hyp_shared_point h (geodesic_mem_seg hf ht) (geodesic_mem_seg hg' ht')
    ((geodesic_dist_left hf ht).trans (geodesic_dist_left hg' ht').symm) (by rw [geodesic_dist_left hf ht]; dsimp [t]; linarith)
  refine ⟨f t, geodesic_mem_seg hf ht, ?_, mem_seg_comm.mp (he ▸ geodesic_mem_seg hg' ht')⟩
  rw [dist_comm y (f t), geodesic_dist_right hf ht, he, geodesic_dist_right hg' ht']
  dsimp [t]
  ring

theorem hyp_slim (hg : IsGeodesicSpace X) (h : IsZeroHyperbolic X) :
    ZeroSlimTriangles X := by
  intro x y z f g k hf hg' hk t ht
  obtain ⟨c, hxy, hyz, hzx⟩ := hyp_center hg h x y z
  obtain ⟨s, hs, he⟩ := hyp_seg h hf hxy
  have hxs : dist x c = s := by rw [← he, geodesic_dist_left hf hs]
  have hsy : dist c y = dist x y - s := by rw [← he, geodesic_dist_right hf hs]
  by_cases hts : t ≤ s
  · right
    suffices hm : f t ∈ seg z x by
      obtain ⟨u, hu, heq⟩ := hyp_seg h hk hm
      exact ⟨u, hu, heq.symm⟩
    have hu := hf.2.2 t ht s hs
    rw [he, abs_of_nonpos (sub_nonpos.mpr hts)] at hu
    change dist z (f t) + dist (f t) x = _
    rw [dist_comm (f t) x, geodesic_dist_left hf ht]
    apply le_antisymm
    · linarith [dist_triangle z c (f t), dist_comm c (f t), dist_comm c x]
    · linarith [dist_triangle z (f t) x, dist_comm (f t) x, geodesic_dist_left hf ht]
  · left
    suffices hm : f t ∈ seg y z by
      obtain ⟨u, hu, heq⟩ := hyp_seg h hg' hm
      exact ⟨u, hu, heq.symm⟩
    have hu := hf.2.2 t ht s hs
    rw [he, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hts))] at hu
    change dist y (f t) + dist (f t) z = _
    rw [dist_comm y (f t), geodesic_dist_right hf ht]
    apply le_antisymm
    · linarith [dist_triangle (f t) c z, dist_comm y c]
    · linarith [dist_triangle y (f t) z, dist_comm y (f t), geodesic_dist_right hf ht]

theorem slim_seg {x y : X} {g : ℝ → X} (hg : IsGeodesicSpace X)
    (hl : ZeroSlimTriangles X) (hf : IsGeodesicSegment x y g) {p : X}
    (hp : p ∈ seg x y) : ∃ t ∈ Icc 0 (dist x y), g t = p := by
  obtain ⟨f, hf'⟩ := hg y p
  obtain ⟨k, hk⟩ := hg p x
  have he : dist x p + dist p y = dist x y := hp
  have ht : dist x p ∈ Icc 0 (dist x y) := ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := y)]⟩
  refine ⟨_, ht, ?_⟩
  rcases hl x y p g f k hf hf' hk _ ht with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
  · have hy := geodesic_dist_right hf ht
    rw [hs', dist_comm (f s) y, geodesic_dist_left hf' hs] at hy
    rw [hs', show s = dist y p by linarith [dist_comm p y], hf'.2.1]
  · have hx := geodesic_dist_left hf ht
    rw [hs', dist_comm x (k s), geodesic_dist_right hk hs, dist_comm p x] at hx
    rw [hs', show s = 0 by linarith, hk.1]

theorem slim_subset (hg : IsGeodesicSpace X) (hl : ZeroSlimTriangles X)
    (x y z : X) : seg x y ⊆ seg y z ∪ seg z x := by
  obtain ⟨f, hf⟩ := hg x y
  obtain ⟨g, hg'⟩ := hg y z
  obtain ⟨k, hk⟩ := hg z x
  intro p hp
  obtain ⟨t, ht, rfl⟩ := slim_seg hg hl hf hp
  rcases hl x y z f g k hf hg' hk t ht with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · exact Or.inl (he ▸ geodesic_mem_seg hg' hs)
  · exact Or.inr (he ▸ geodesic_mem_seg hk hs)

theorem slim_meet (hg : IsGeodesicSpace X) (hl : ZeroSlimTriangles X)
    (x y z : X) :
    ∃ c ∈ seg x y, c ∈ seg x z ∧ c ∈ seg y z := by
  obtain ⟨f, hf⟩ := hg x y
  let t := (dist x y + dist x z - dist y z) / 2
  have ht : t ∈ Icc 0 (dist x y) := by
    constructor <;> dsimp [t]
    · linarith [dist_triangle y x z, dist_comm y x]
    · linarith [dist_triangle x y z]
  have hx := geodesic_dist_left hf ht
  have hy := geodesic_dist_right hf ht
  have hm := geodesic_mem_seg hf ht
  refine ⟨f t, hm, ?_⟩
  rcases slim_subset hg hl x y z hm with hp | hp
  · have hz : dist y (f t) + dist (f t) z = dist y z := hp
    refine ⟨?_, hp⟩
    change dist x (f t) + dist (f t) z = _
    dsimp [t] at hx hy
    linarith [dist_comm y (f t)]
  · have hp' := mem_seg_comm.mp hp
    have hz : dist x (f t) + dist (f t) z = dist x z := hp'
    refine ⟨hp', ?_⟩
    change dist y (f t) + dist (f t) z = _
    dsimp [t] at hx hy
    linarith [dist_comm y (f t)]

theorem seg_trans {a b c p : X} (hb : b ∈ seg a c) (hp : p ∈ seg a b) :
    p ∈ seg a c := by
  change dist a b + dist b c = dist a c at hb
  change dist a p + dist p b = dist a b at hp
  change dist a p + dist p c = dist a c
  apply le_antisymm _ (dist_triangle a p c)
  linarith [dist_triangle p b c]

theorem slim_hyp (hg : IsGeodesicSpace X) (hl : ZeroSlimTriangles X) :
    IsZeroHyperbolic X := by
  intro a b c x
  obtain ⟨p, hp, hpc, hpbc⟩ := slim_meet hg hl x a c
  obtain ⟨q, hq, hqc, hqbc⟩ := slim_meet hg hl x b c
  obtain ⟨f, hf⟩ := hg x c
  obtain ⟨s, hs, rfl⟩ := slim_seg hg hl hf hpc
  obtain ⟨t, ht, rfl⟩ := slim_seg hg hl hf hqc
  have hfs := geodesic_dist_left hf hs
  have hft := geodesic_dist_left hf ht
  have hfst := hf.2.2 s hs t ht
  have hmin : ∃ r ∈ seg x a, r ∈ seg x b ∧ dist x r = min s t := by
    rcases le_total s t with hst | hts
    · refine ⟨f s, hp, seg_trans hq ?_, by rwa [min_eq_left hst]⟩
      change dist x (f s) + dist (f s) (f t) = dist x (f t)
      rw [hfs, hft, hfst, abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    · refine ⟨f t, seg_trans hp ?_, hq, by rwa [min_eq_right hts]⟩
      change dist x (f t) + dist (f t) (f s) = dist x (f s)
      rw [hfs, hft, dist_comm (f t) (f s), hfst, abs_of_nonneg (sub_nonneg.mpr hts)]
      ring
  obtain ⟨r, hra, hrb, hr⟩ := hmin
  change dist x r + dist r a = dist x a at hra
  change dist x r + dist r b = dist x b at hrb
  change dist x (f s) + dist (f s) a = dist x a at hp
  change dist x (f t) + dist (f t) b = dist x b at hq
  change dist a (f s) + dist (f s) c = dist a c at hpbc
  change dist b (f t) + dist (f t) c = dist b c at hqbc
  have hg1 := geodesic_dist_right hf hs
  have hg2 := geodesic_dist_right hf ht
  have hb := dist_triangle a r b
  rw [dist_comm a r] at hb
  rw [dist_comm c x, dist_comm b x, dist_comm a x]
  rw [dist_comm a (f s)] at hpbc
  rw [dist_comm b (f t)] at hqbc
  apply le_max_iff.mpr
  rcases le_total s t with hst | hts
  · left
    rw [min_eq_left hst] at hr
    linarith
  · right
    rw [min_eq_right hts] at hr
    linarith

theorem hyp_ball (hg : IsGeodesicSpace X) (h : IsZeroHyperbolic X) :
    ClosedBallInterIsBall X := by
  intro x y a b ha hb hn
  by_cases hab : a + dist x y ≤ b
  · refine ⟨x, a, ha, inter_eq_left.mpr ?_⟩
    intro p hp
    simp only [Metric.mem_closedBall] at *
    linarith [dist_triangle p x y]
  by_cases hba : b + dist x y ≤ a
  · refine ⟨y, b, hb, inter_eq_right.mpr ?_⟩
    intro p hp
    simp only [Metric.mem_closedBall] at *
    linarith [dist_triangle p y x, dist_comm y x]
  obtain ⟨p, hp, hq⟩ := hn
  have hsum : dist x y ≤ a + b := by
    simp only [Metric.mem_closedBall] at hp hq
    linarith [dist_triangle x p y, dist_comm x p]
  let R := (a + b - dist x y) / 2
  let t := a - R
  have ht : t ∈ Icc 0 (dist x y) := by
    constructor <;> dsimp [t, R] <;> linarith
  obtain ⟨g, hg'⟩ := hg x y
  have hx := geodesic_dist_left hg' ht
  have hy := geodesic_dist_right hg' ht
  refine ⟨g t, R, by dsimp [R]; linarith, ?_⟩
  ext q
  simp only [mem_inter_iff, Metric.mem_closedBall]
  constructor
  · rintro ⟨hqa, hqb⟩
    have hh := h q (g t) x y
    rw [dist_comm (g t) x, hx, hy] at hh
    rcases le_max_iff.mp hh with hh | hh <;> dsimp [t, R] at * <;> linarith
  · intro hqr
    constructor
    · have htri := dist_triangle q (g t) x
      rw [dist_comm (g t) x, hx] at htri
      dsimp [t, R] at *
      linarith
    · have htri := dist_triangle q (g t) y
      rw [hy] at htri
      dsimp [t, R] at *
      linarith

open unitInterval

def asPath {x y : X} {f : I → X} (hf : IsArc x y f) : Path x y :=
  ⟨⟨f, hf.1⟩, hf.2.2.1, hf.2.2.2⟩

theorem path_arc {x y : X} (f : Path x y) (hf : Function.Injective f) :
    IsArc x y f := ⟨f.continuous, hf, f.source, f.target⟩

theorem circle_bounds (p : UnitCircle) : -1 ≤ p.1.1 ∧ p.1.1 ≤ 1 := by
  have hp := p.2
  constructor <;> nlinarith [sq_nonneg p.1.2]

noncomputable def circleParam (p : UnitCircle) : I :=
  ⟨(p.1.1 + 1) / 2, by
    obtain ⟨ha, hb⟩ := circle_bounds p
    exact ⟨by linarith, by linarith⟩⟩

theorem circleParam_cont : Continuous circleParam := by
  apply Continuous.subtype_mk
  fun_prop

theorem circleParam_coord {p q : UnitCircle} (h : circleParam p = circleParam q) :
    p.1.1 = q.1.1 := by
  have he := congrArg Subtype.val h
  change (p.1.1 + 1) / 2 = (q.1.1 + 1) / 2 at he
  linarith

theorem circle_boundary (p : UnitCircle) (hp : p.1.2 = 0) :
    circleParam p = 0 ∨ circleParam p = 1 := by
  have he := p.2
  rw [hp] at he
  have hf : (p.1.1 - 1) * (p.1.1 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h | h
  · right
    apply Subtype.ext
    change (p.1.1 + 1) / 2 = 1
    linarith
  · left
    apply Subtype.ext
    change (p.1.1 + 1) / 2 = 0
    linarith

theorem circle_same_side {p q : UnitCircle} (h : circleParam p = circleParam q)
    (hs : 0 ≤ p.1.2 ∧ 0 ≤ q.1.2 ∨ p.1.2 ≤ 0 ∧ q.1.2 ≤ 0) : p = q := by
  have hx := circleParam_coord h
  have hp := p.2
  have hq := q.2
  rw [hx] at hp
  have he : (p.1.2 - q.1.2) * (p.1.2 + q.1.2) = 0 := by nlinarith
  apply Subtype.ext
  apply Prod.ext hx
  rcases mul_eq_zero.mp he with he | he
  · linarith
  · rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith

theorem circle_of_paths {x y : X} (f g : Path x y)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hi : ∀ s t : I, f s = g t → s = t ∧ (s = 0 ∨ s = 1)) :
    ∃ k : UnitCircle → X, Continuous k ∧ Function.Injective k := by
  let k := fun p : UnitCircle =>
    if 0 ≤ p.1.2 then f (circleParam p) else g (circleParam p)
  have hend (p : UnitCircle) (hp : p.1.2 = 0) : f (circleParam p) = g (circleParam p) := by
    rcases circle_boundary p hp with h | h <;> simp [h]
  have hcross (p q : UnitCircle) (hp : 0 ≤ p.1.2) (hq : q.1.2 < 0)
      (he : f (circleParam p) = g (circleParam q)) : p = q := by
    obtain ⟨he, hn⟩ := hi _ _ he
    have hq' : q.1.2 = 0 := by
      have hh := p.2
      have hh' := q.2
      have hx : p.1.1 = -1 ∨ p.1.1 = 1 := by
        rcases hn with h | h
        · left
          have hh := congrArg Subtype.val h
          change (p.1.1 + 1) / 2 = 0 at hh
          linarith
        · right
          have hh := congrArg Subtype.val h
          change (p.1.1 + 1) / 2 = 1 at hh
          linarith
      rcases (circleParam_coord he ▸ hx) with hx | hx <;>
        rw [hx] at hh' <;> nlinarith
    exact (not_lt_of_ge hq'.ge hq).elim
  refine ⟨k, ?_, ?_⟩
  · apply (f.continuous.comp circleParam_cont).if _ (g.continuous.comp circleParam_cont)
    intro p hp
    exact hend p ((frontier_le_subset_eq continuous_const
      (continuous_snd.comp continuous_subtype_val) hp).symm)
  · intro p q hh
    by_cases hp : 0 ≤ p.1.2 <;> by_cases hq : 0 ≤ q.1.2
    · exact circle_same_side (hf (by simpa [k, hp, hq] using hh)) (Or.inl ⟨hp, hq⟩)
    · exact hcross p q hp (lt_of_not_ge hq) (by simpa [k, hp, hq] using hh)
    · exact (hcross q p hq (lt_of_not_ge hp) (by simpa [k, hp, hq] using hh.symm)).symm
    · exact circle_same_side (hg (by simpa [k, hp, hq] using hh))
        (Or.inr ⟨le_of_not_ge hp, le_of_not_ge hq⟩)

noncomputable def semicircle (sign : ℝ) (hs : sign ^ 2 = 1) (t : I) : UnitCircle :=
  ⟨(2 * t - 1, sign * Real.sqrt (1 - (2 * t - 1) ^ 2)), by
    have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by
      nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)]
    simp only [mul_pow, hs, one_mul, Real.sq_sqrt ht]
    ring⟩

theorem semicircle_cont (sign : ℝ) (hs : sign ^ 2 = 1) :
    Continuous (semicircle sign hs) := by
  apply Continuous.subtype_mk
  fun_prop

theorem semicircle_inj (sign : ℝ) (hs : sign ^ 2 = 1) :
    Function.Injective (semicircle sign hs) := by
  intro s t h
  have hh := congrArg (fun p : UnitCircle => p.1.1) h
  change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hh
  exact Subtype.ext (by linarith)

theorem unique_no_circle (hu : UniqueArc X) : NoEmbeddedCircle X := by
  rintro ⟨f, hf, hi⟩
  let a := semicircle 1 (by norm_num)
  let b := semicircle (-1) (by norm_num)
  have hz : a 0 = b 0 := by
    apply Subtype.ext
    norm_num [a, b, semicircle]
  have ho : a 1 = b 1 := by
    apply Subtype.ext
    norm_num [a, b, semicircle]
  have hne : f (a 0) ≠ f (a 1) := fun he =>
    zero_ne_one (semicircle_inj _ _ (hi he))
  have he := hu _ _ hne (f ∘ a) (f ∘ b)
    ⟨hf.comp (semicircle_cont _ _), hi.comp (semicircle_inj _ _), rfl, rfl⟩
    ⟨hf.comp (semicircle_cont _ _), hi.comp (semicircle_inj _ _),
      congrArg f hz.symm, congrArg f ho.symm⟩
  let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm : f (a m) ∈ range (f ∘ a) := mem_range_self m
  rw [he] at hm
  obtain ⟨t, ht⟩ := hm
  have hh := congrArg (fun p : UnitCircle => p.1.2) (hi ht)
  change (-1 : ℝ) * Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2) =
    1 * Real.sqrt (1 - (2 * (m : ℝ) - 1) ^ 2) at hh
  norm_num [m] at hh
  linarith [Real.sqrt_nonneg (1 - (2 * (t : ℝ) - 1) ^ 2)]

theorem subpath_inj {x y : X} {f : Path x y} (hf : Function.Injective f)
    {a b : I} (hab : a ≠ b) : Function.Injective (f.subpath a b) := by
  intro s t h
  have he := congrArg Subtype.val (hf h)
  simp only [Icc.coe_convexComb] at he
  have hm : ((a : ℝ) - b) * ((s : ℝ) - t) = 0 := by nlinarith
  rcases mul_eq_zero.mp hm with hm | hm
  · exact (hab (Subtype.ext (sub_eq_zero.mp hm))).elim
  · exact Subtype.ext (sub_eq_zero.mp hm)

/- If the first arc leaves the second, take the last meeting before the missing
point and the first meeting after it. The two subpaths form a circle. -/
theorem no_circle_subset {x y : X} (hn : NoEmbeddedCircle X) (f g : Path x y)
    (hf : Function.Injective f) (hg : Function.Injective g) : range f ⊆ range g := by
  rintro p ⟨m, rfl⟩
  by_contra hm
  let S := f ⁻¹' range g
  have hS : IsClosed S := (isCompact_range g.continuous).isClosed.preimage f.continuous
  have h0 : (0 : I) ∈ S := ⟨0, g.source.trans f.source.symm⟩
  have h1 : (1 : I) ∈ S := ⟨1, g.target.trans f.target.symm⟩
  obtain ⟨a, ha, ham⟩ := (hS.inter isClosed_Iic).isCompact.exists_isGreatest
    (show (S ∩ Iic m).Nonempty from ⟨0, h0, show (0 : I) ≤ m from m.2.1⟩)
  obtain ⟨b, hb, hbm⟩ := (hS.inter isClosed_Ici).isCompact.exists_isLeast
    (show (S ∩ Ici m).Nonempty from ⟨1, h1, show m ≤ (1 : I) from m.2.2⟩)
  have ha' : a < m := lt_of_le_of_ne ha.2 (fun he => hm (he ▸ ha.1))
  have hb' : m < b := lt_of_le_of_ne hb.2 (fun he => hm (he.symm ▸ hb.1))
  have hab := ha'.trans hb'
  obtain ⟨a', hea⟩ := ha.1
  obtain ⟨b', heb⟩ := hb.1
  have hab' : a' ≠ b' := by
    intro he
    apply hab.ne
    apply hf
    exact hea.symm.trans (he ▸ heb)
  let F := f.subpath a b
  let G := (g.subpath a' b').cast hea.symm heb.symm
  have hFi : Function.Injective F := subpath_inj hf hab.ne
  have hGi : Function.Injective G := subpath_inj hg hab'
  apply hn (circle_of_paths F G hFi hGi ?_)
  intro s t he
  have hs : F s ∈ f '' Icc a b := by
    rw [← Path.range_subpath_of_le f a b hab.le]
    exact mem_range_self s
  obtain ⟨u, hu, hue⟩ := hs
  have hum : u ∈ S := by
    change f u ∈ range g
    rw [hue, he]
    exact mem_range_self _
  have hus : u = a ∨ u = b := by
    rcases le_total u m with hul | hur
    · exact Or.inl (le_antisymm (ham ⟨hum, hul⟩) hu.1)
    · exact Or.inr (le_antisymm hu.2 (hbm ⟨hum, hur⟩))
  rcases hus with rfl | rfl
  · have hs0 : s = 0 := hFi (hue.symm.trans F.source.symm)
    have ht0 : t = 0 := hGi (he.symm.trans ((congrArg F hs0).trans (F.source.trans G.source.symm)))
    exact ⟨hs0.trans ht0.symm, Or.inl hs0⟩
  · have hs1 : s = 1 := hFi (hue.symm.trans F.target.symm)
    have ht1 : t = 1 := hGi (he.symm.trans ((congrArg F hs1).trans (F.target.trans G.target.symm)))
    exact ⟨hs1.trans ht1.symm, Or.inr hs1⟩

theorem no_circle_unique (hn : NoEmbeddedCircle X) : UniqueArc X := by
  intro x y _ f g hf hg
  exact le_antisymm (no_circle_subset hn (asPath hf) (asPath hg) hf.2.1 hg.2.1)
    (no_circle_subset hn (asPath hg) (asPath hf) hg.2.1 hf.2.1)

theorem trans_inj {x y z : X} (f : Path x y) (g : Path y z)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hi : ∀ s t : I, f s = g t → t = 0) : Function.Injective (f.trans g) := by
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  split_ifs at he with hs ht ht
  · have hh := congrArg Subtype.val (hf he)
    exact Subtype.ext (by linarith)
  · have hh := congrArg Subtype.val (hi _ _ he)
    change 2 * (t : ℝ) - 1 = 0 at hh
    linarith
  · have hh := congrArg Subtype.val (hi _ _ he.symm)
    change 2 * (s : ℝ) - 1 = 0 at hh
    linarith
  · have hh := congrArg Subtype.val (hg he)
    exact Subtype.ext (by linarith)

theorem subpath_subset {x y : X} (f : Path x y) (a b : I) :
    range (f.subpath a b) ⊆ range f := by
  rw [Path.range_subpath]
  exact image_subset_range _ _

/- Trim the first path at its first meeting with the second path. -/
theorem join_arcs {x y z : X} (f : Path x z) (g : Path z y)
    (hf : Function.Injective f) (hg : Function.Injective g) (hxy : x ≠ y) :
    ∃ k : Path x y, Function.Injective k ∧ range k ⊆ range f ∪ range g := by
  let S := f ⁻¹' range g
  have hS : IsClosed S := (isCompact_range g.continuous).isClosed.preimage f.continuous
  obtain ⟨a, ha, hamin⟩ := hS.isCompact.exists_isLeast
    (show S.Nonempty from ⟨1, 0, g.source.trans f.target.symm⟩)
  obtain ⟨b, hb⟩ := ha
  by_cases ha0 : a = 0
  · subst a
    have hex : x = g b := f.source.symm.trans hb.symm
    have hne : b ≠ 1 := fun h => hxy (hex.trans (h ▸ g.target))
    exact ⟨(g.subpath b 1).cast hex g.target.symm, subpath_inj hg hne,
      (subpath_subset g b 1).trans subset_union_right⟩
  by_cases hb1 : b = 1
  · subst b
    have hey : y = f a := g.target.symm.trans hb
    exact ⟨(f.subpath 0 a).cast f.source.symm hey, subpath_inj hf (Ne.symm ha0),
      (subpath_subset f 0 a).trans subset_union_left⟩
  let F := (f.subpath 0 a).cast f.source.symm rfl
  let G := (g.subpath b 1).cast hb.symm g.target.symm
  have hGi : Function.Injective G := subpath_inj hg hb1
  refine ⟨F.trans G, trans_inj F G (subpath_inj hf (Ne.symm ha0)) hGi ?_, ?_⟩
  · intro s t he
    have hs : F s ∈ f '' Icc 0 a := by
      rw [← Path.range_subpath_of_le f 0 a (show (0 : I) ≤ a from a.2.1)]
      exact mem_range_self s
    obtain ⟨u, hu, hue⟩ := hs
    have hus : u ∈ S := by
      change f u ∈ range g
      rw [hue, he]
      exact mem_range_self _
    have hua := le_antisymm hu.2 (hamin hus)
    apply hGi
    exact he.symm.trans (hue.symm.trans ((congrArg f hua).trans G.source.symm))
  · rw [Path.trans_range]
    exact union_subset_union (subpath_subset f 0 a) (subpath_subset g b 1)

noncomputable def gePath {x y : X} {g : ℝ → X} (hg : IsGeodesicSegment x y g) :
    Path x y where
  toFun t := g ((t : ℝ) * dist x y)
  continuous_toFun := by
    refine (geodesic_continuousOn hg).comp_continuous (by fun_prop) ?_
    intro t
    exact ⟨mul_nonneg t.2.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg t.2.2⟩
  source' := by simpa using hg.1
  target' := by simpa using hg.2.1

theorem gePath_inj {x y : X} {g : ℝ → X} (hg : IsGeodesicSegment x y g) (hne : x ≠ y) :
    Function.Injective (gePath hg) := by
  intro s t he
  have hm (r : I) : (r : ℝ) * dist x y ∈ Icc 0 (dist x y) :=
    ⟨mul_nonneg r.2.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg r.2.2⟩
  have hs := geodesic_dist_left hg (hm s)
  have ht := geodesic_dist_left hg (hm t)
  change g ((s : ℝ) * dist x y) = g ((t : ℝ) * dist x y) at he
  rw [he, ht] at hs
  exact Subtype.ext (mul_right_cancel₀ (dist_ne_zero.mpr hne) hs.symm)

theorem gePath_range {x y : X} {g : ℝ → X} (hg : IsGeodesicSegment x y g) :
    range (gePath hg) = g '' Icc 0 (dist x y) := by
  apply le_antisymm
  · rintro p ⟨t, rfl⟩
    exact ⟨_, ⟨mul_nonneg t.2.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg t.2.2⟩, rfl⟩
  · rintro p ⟨t, ht, rfl⟩
    by_cases h : x = y
    · subst y
      simp only [dist_self, Icc_self, mem_singleton_iff] at ht
      subst t
      exact ⟨0, by simp [gePath, hg.1]⟩
    · have hp := dist_pos.mpr h
      refine ⟨⟨t / dist x y, ⟨div_nonneg ht.1 hp.le, (div_le_one hp).mpr ht.2⟩⟩, ?_⟩
      change g (t / dist x y * dist x y) = g t
      rw [div_mul_cancel₀ _ hp.ne']

theorem unique_slim (hu : UniqueArc X) : ZeroSlimTriangles X := by
  intro x y z f g k hf hg hk t ht
  by_cases hxy : x = y
  · subst y
    simp only [dist_self, Icc_self, mem_singleton_iff] at ht
    subst t
    exact Or.inl ⟨0, left_mem_Icc.mpr dist_nonneg, hf.1.trans hg.1.symm⟩
  let F := gePath hf
  let G := (gePath hk).symm
  let K := (gePath hg).symm
  have hFi := gePath_inj hf hxy
  have hGi : x ≠ z → Function.Injective G := fun h =>
    (gePath_inj hk h.symm).comp symm_involutive.injective
  have hKi : z ≠ y → Function.Injective K := fun h =>
    (gePath_inj hg h.symm).comp symm_involutive.injective
  have hsub : range F ⊆ range G ∪ range K := by
    by_cases hxz : x = z
    · subst z
      exact (le_of_eq (hu _ _ hxy F K (path_arc F hFi) (path_arc K (hKi hxy)))).trans
        subset_union_right
    by_cases hzy : z = y
    · subst z
      exact (le_of_eq (hu _ _ hxy F G (path_arc F hFi) (path_arc G (hGi hxy)))).trans
        subset_union_left
    obtain ⟨J, hJi, hJs⟩ := join_arcs G K (hGi hxz) (hKi hzy) hxy
    exact (le_of_eq (hu _ _ hxy F J (path_arc F hFi) (path_arc J hJi))).trans hJs
  have hm : f t ∈ range F := by
    change f t ∈ range (gePath hf)
    rw [gePath_range]
    exact mem_image_of_mem f ht
  have he := hsub hm
  change f t ∈ range (gePath hk).symm ∪ range (gePath hg).symm at he
  rw [Path.symm_range, Path.symm_range, gePath_range, gePath_range] at he
  rcases he with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · exact Or.inr ⟨s, hs, he.symm⟩
  · exact Or.inl ⟨s, hs, he.symm⟩

/- Within the complement of p, the points joined to x by a segment through p
and the points joined to x by a segment avoiding p are both open. -/
theorem slim_cont_contains (hg : IsGeodesicSpace X) (hl : ZeroSlimTriangles X)
    {x y : X} (f : Path x y) : seg x y ⊆ range f := by
  intro p hp
  by_contra hn
  have hne (t : I) : f t ≠ p := fun he => hn ⟨t, he⟩
  let A : Set X := {q | p ∉ seg x q}
  have hA : IsOpen A := by
    exact (isClosed_eq (f := fun q : X => dist x p + dist p q)
      (g := fun q => dist x q) (by fun_prop) (by fun_prop)).isOpen_compl
  have hB : IsOpen ({q | p ∈ seg x q ∧ q ≠ p} : Set X) := by
    apply Metric.isOpen_iff.mpr
    rintro q ⟨hq, hqp⟩
    refine ⟨dist q p, dist_pos.mpr hqp, ?_⟩
    intro w hw
    have hw' : dist w q < dist q p := hw
    have hnp : p ∉ seg q w := by
      intro he
      change dist q p + dist p w = dist q w at he
      linarith [dist_comm w q, dist_nonneg (x := p) (y := w)]
    have hn' : w ≠ p := by
      intro he
      subst w
      exact (lt_irrefl _) ((dist_comm p q) ▸ hw')
    exact ⟨mem_seg_comm.mp ((slim_subset hg hl x q w hq).resolve_left hnp), hn'⟩
  have heq : (f ⁻¹' A)ᶜ = f ⁻¹' ({q | p ∈ seg x q ∧ q ≠ p} : Set X) := by
    ext t
    simp [A, hne t]
  have hc : IsClopen (f ⁻¹' A) := ⟨isOpen_compl_iff.mp
    (heq.symm ▸ hB.preimage f.continuous), hA.preimage f.continuous⟩
  have hx : (0 : I) ∈ f ⁻¹' A := by
    change p ∉ seg x (f 0)
    rw [f.source]
    intro he
    change dist x p + dist p x = dist x x at he
    have hh : dist x p = 0 := by linarith [dist_self x, dist_comm x p]
    exact hne 0 (f.source.trans (dist_eq_zero.mp hh))
  have hy : (1 : I) ∈ f ⁻¹' A := hc.eq_univ ⟨0, hx⟩ ▸ mem_univ 1
  change p ∉ seg x (f 1) at hy
  rw [f.target] at hy
  exact hy hp

theorem slim_arc_range (hg : IsGeodesicSpace X) (hl : ZeroSlimTriangles X)
    {x y : X} {f : I → X} (hf : IsArc x y f) : range f = seg x y := by
  have hsub : seg x y ⊆ range f := slim_cont_contains hg hl (asPath hf)
  obtain ⟨g, hge⟩ := hg x y
  have hseg : seg x y = g '' Icc 0 (dist x y) := by
    apply le_antisymm (fun p hp => slim_seg hg hl hge hp)
    rintro p ⟨t, ht, rfl⟩
    exact geodesic_mem_seg hge ht
  have hcon : IsPreconnected (seg x y) := by
    rw [hseg]
    exact isPreconnected_Icc.image _ (geodesic_continuousOn hge)
  have hi := (hf.1.isClosedEmbedding hf.2.1).isEmbedding.isInducing
  have hpre : IsPreconnected (f ⁻¹' seg x y) := by
    apply hi.isPreconnected_image.mp
    rwa [image_preimage_eq_of_subset hsub]
  have hzero : (0 : I) ∈ f ⁻¹' seg x y := by
    change f 0 ∈ seg x y
    rw [show f 0 = x from hf.2.2.1]
    simp [seg]
  have hone : (1 : I) ∈ f ⁻¹' seg x y := by
    change f 1 ∈ seg x y
    rw [show f 1 = y from hf.2.2.2]
    simp [seg]
  apply le_antisymm _ hsub
  rintro p ⟨t, rfl⟩
  exact hpre.Icc_subset hzero hone ⟨t.2.1, t.2.2⟩

theorem slim_unique (hg : IsGeodesicSpace X) (hl : ZeroSlimTriangles X) :
    UniqueArc X := by
  intro x y _ f g hf hgf
  rw [slim_arc_range hg hl hf, slim_arc_range hg hl hgf]

end OMA.Aux_mo_393459

open OMA.Aux_mo_393459 in
theorem OMA.solution : type_of% @OMA.S_mo_393459.main := by
  intro X _ hg
  exact ⟨⟨unique_no_circle, no_circle_unique⟩,
    ⟨fun h => unique_slim (no_circle_unique h), fun h => unique_no_circle (slim_unique hg h)⟩,
    ⟨slim_hyp hg, hyp_slim hg⟩, hyp_center hg, hyp_ball hg⟩
