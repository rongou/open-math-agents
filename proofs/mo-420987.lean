import OMAStatements.S_mo_420987

/-
Crux. At speed 847 / 200 each of the two orders of the long roads
admits a schedule with the following simultaneous bounds on all survivors.

∀ r s : Road, (r = .upper ∧ s = .lower ∨ r = .lower ∧ s = .upper) →
  ∃ T : ℝ, ∃ hT : 0 < T, ∃ m : Time T → Point,
    speedAtMost (847 / 200) m ∧ m ⟨T, hT.le, le_rfl⟩ = .left ∧
    ∀ w : Time T → Point, speedAtMost 1 w → (∀ t, w t ≠ m t) →
      (∀ x : Set.Ioo 0 (roadLength r),
        w ⟨T, hT.le, le_rfl⟩ = .interior r x → 21620 / 10000 ≤ x.val) ∧
      (∀ y : Set.Ioo 0 (roadLength s),
        w ⟨T, hT.le, le_rfl⟩ = .interior s y → 11679 / 10000 ≤ y.val)

The two gaps sum to more than 3 + 200 / 847. A middle crossing
then separates these survivors from those of the reflected schedule.
-/

namespace OMA.S_mo_420987

private theorem roadLength_pos (r : Road) : 0 < roadLength r := by
  cases r <;> norm_num [roadLength]

private theorem coordinate_bounds (p : Point) :
    0 ≤ alongRoadToLeft p ∧ 0 ≤ alongRoadToRight p ∧
      1 ≤ alongRoadToLeft p + alongRoadToRight p := by
  cases p with
  | left => norm_num [alongRoadToLeft, alongRoadToRight]
  | right => norm_num [alongRoadToLeft, alongRoadToRight]
  | interior r x =>
    refine ⟨x.property.1.le, sub_nonneg.mpr x.property.2.le, ?_⟩
    change 1 ≤ x.val + (roadLength r - x.val)
    rw [add_sub_cancel]
    cases r <;> norm_num [roadLength]

private theorem via_le_ll (p q : Point) :
    distanceViaJunctions p q ≤ alongRoadToLeft p + alongRoadToLeft q :=
  min_le_left _ _

private theorem via_le_rr (p q : Point) :
    distanceViaJunctions p q ≤ alongRoadToRight p + alongRoadToRight q :=
  (min_le_right _ _).trans (min_le_left _ _)

private theorem via_le_lr (p q : Point) :
    distanceViaJunctions p q ≤ alongRoadToLeft p + 1 + alongRoadToRight q :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

private theorem via_le_rl (p q : Point) :
    distanceViaJunctions p q ≤ alongRoadToRight p + 1 + alongRoadToLeft q :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

private theorem via_symm (p q : Point) :
    distanceViaJunctions p q = distanceViaJunctions q p := by
  unfold distanceViaJunctions
  congr 1
  · ring
  · congr 1
    · ring
    · rw [min_comm]
      congr 1 <;> ring

private theorem via_triangle (p q z : Point) :
    distanceViaJunctions p z ≤ distanceViaJunctions p q + distanceViaJunctions q z := by
  obtain ⟨hl, hr, hsum⟩ := coordinate_bounds q
  conv_rhs => unfold distanceViaJunctions
  simp only [← min_add_add_right, ← min_add_add_left, le_min_iff]
  repeat' apply And.intro
  all_goals
    first
    | exact (via_le_ll p z).trans (by linarith only [hl, hr, hsum])
    | exact (via_le_rr p z).trans (by linarith only [hl, hr, hsum])
    | exact (via_le_lr p z).trans (by linarith only [hl, hr, hsum])
    | exact (via_le_rl p z).trans (by linarith only [hl, hr, hsum])

private theorem roadDistance_le_via (p q : Point) :
    roadDistance p q ≤ distanceViaJunctions p q := by
  cases p <;> cases q <;> simp only [roadDistance] <;> try rfl
  split <;> first | exact min_le_right _ _ | exact le_rfl

private theorem roadDistance_symm (p q : Point) :
    roadDistance p q = roadDistance q p := by
  cases p <;> cases q <;> simp only [roadDistance] <;> try exact via_symm _ _
  rename_i r x s y
  by_cases h : r = s
  · subst s
    rw [if_pos rfl, if_pos rfl, abs_sub_comm, via_symm]
  · rw [if_neg h, if_neg (Ne.symm h), via_symm]

private theorem via_step (r : Road) (x y : Set.Ioo (0 : ℝ) (roadLength r))
    (z : Point) :
    distanceViaJunctions (.interior r x) z ≤
      |x.val - y.val| + distanceViaJunctions (.interior r y) z := by
  have hl := le_abs_self (x.val - y.val)
  have hr := neg_le_abs (x.val - y.val)
  conv_rhs => unfold distanceViaJunctions
  simp only [← min_add_add_left, le_min_iff]
  exact ⟨(via_le_ll _ _).trans (by simp only [alongRoadToLeft, alongRoadToRight]; linarith),
    (via_le_rr _ _).trans (by simp only [alongRoadToLeft, alongRoadToRight]; linarith),
    (via_le_lr _ _).trans (by simp only [alongRoadToLeft, alongRoadToRight]; linarith),
    (via_le_rl _ _).trans (by simp only [alongRoadToLeft, alongRoadToRight]; linarith)⟩

private theorem via_step_right (r : Road) (x y : Set.Ioo (0 : ℝ) (roadLength r))
    (p : Point) :
    distanceViaJunctions p (.interior r y) ≤
      distanceViaJunctions p (.interior r x) + |x.val - y.val| := by
  rw [via_symm p, via_symm p, add_comm, abs_sub_comm]
  exact via_step r y x p

private theorem roadDistance_triangle (p q z : Point) :
    roadDistance p z ≤ roadDistance p q + roadDistance q z := by
  have hv := (roadDistance_le_via p z).trans (via_triangle p q z)
  cases p <;> cases q <;> cases z <;>
    try { exact hv }
  all_goals
    simp only [roadDistance] at *
    split_ifs <;> subst_vars
  all_goals try contradiction
  all_goals try simp only [← min_add_add_right, ← min_add_add_left, le_min_iff]
  all_goals repeat' apply And.intro
  all_goals
    first
    | exact hv
    | exact (min_le_right _ _).trans (via_triangle _ _ _)
    | exact via_triangle _ _ _
    | exact (roadDistance_le_via _ _).trans (via_step _ _ _ _)
    | exact (min_le_right _ _).trans (via_step _ _ _ _)
    | exact (roadDistance_le_via _ _).trans (via_step_right _ _ _ _)
    | exact (min_le_right _ _).trans (via_step_right _ _ _ _)
    | exact (min_le_left _ _).trans (abs_sub_le _ _ _)
    | exact via_step _ _ _ _
    | exact via_step_right _ _ _ _

private theorem via_nonneg (p q : Point) : 0 ≤ distanceViaJunctions p q := by
  obtain ⟨hp₁, hp₂, _⟩ := coordinate_bounds p
  obtain ⟨hq₁, hq₂, _⟩ := coordinate_bounds q
  unfold distanceViaJunctions
  positivity

private theorem via_pos_interior (p : Point) (r : Road)
    (x : Set.Ioo (0 : ℝ) (roadLength r)) :
    0 < distanceViaJunctions p (.interior r x) := by
  obtain ⟨hp₁, hp₂, _⟩ := coordinate_bounds p
  have hx₁ : 0 < x.val := x.property.1
  have hx₂ : 0 < roadLength r - x.val := sub_pos.mpr x.property.2
  simp only [distanceViaJunctions, lt_min_iff]
  exact ⟨add_pos_of_nonneg_of_pos hp₁ hx₁, add_pos_of_nonneg_of_pos hp₂ hx₂,
    add_pos_of_nonneg_of_pos (by linarith) hx₂,
    add_pos_of_nonneg_of_pos (by linarith) hx₁⟩

private theorem roadDistance_self (p : Point) : roadDistance p p = 0 := by
  cases p with
  | left => norm_num [roadDistance, distanceViaJunctions, alongRoadToLeft, alongRoadToRight]
  | right => norm_num [roadDistance, distanceViaJunctions, alongRoadToLeft, alongRoadToRight]
  | interior r x =>
    simp only [roadDistance, if_pos rfl, sub_self, abs_zero]
    exact min_eq_left (via_nonneg _ _)

private theorem eq_of_roadDistance_eq_zero (p q : Point) (h : roadDistance p q = 0) :
    p = q := by
  cases p with
  | left =>
    cases q with
    | left => rfl
    | right => norm_num [roadDistance, distanceViaJunctions, alongRoadToLeft, alongRoadToRight] at h
    | interior s y => exact ((via_pos_interior .left s y).ne' h).elim
  | right =>
    cases q with
    | left => norm_num [roadDistance, distanceViaJunctions, alongRoadToLeft, alongRoadToRight] at h
    | right => rfl
    | interior s y => exact ((via_pos_interior .right s y).ne' h).elim
  | interior r x =>
    cases q with
    | left =>
      exact ((via_pos_interior .left r x).ne' ((roadDistance_symm _ _).symm.trans h)).elim
    | right =>
      exact ((via_pos_interior .right r x).ne' ((roadDistance_symm _ _).symm.trans h)).elim
    | interior s y =>
      have hp := via_pos_interior (.interior r x) s y
      simp only [roadDistance] at h
      split_ifs at h with hrs
      · subst s
        have he : |x.val - y.val| = 0 := by
          rw [min_def] at h
          split_ifs at h
          · exact h
          · exact (hp.ne' h).elim
        rw [abs_eq_zero, sub_eq_zero] at he
        cases Subtype.ext he
        rfl
      · exact (hp.ne' h).elim

local instance : MetricSpace Point where
  dist := roadDistance
  dist_self := roadDistance_self
  dist_comm := roadDistance_symm
  dist_triangle := roadDistance_triangle
  eq_of_dist_eq_zero := eq_of_roadDistance_eq_zero _ _

private theorem continuous_of_speedAtMost {T v : ℝ} {path : Time T → Point}
    (hv : 0 ≤ v) (h : speedAtMost v path) : Continuous path := by
  have hl : LipschitzWith ⟨v, hv⟩ path := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change roadDistance (path s) (path t) ≤ v * dist s.val t.val
    rw [Real.dist_eq]
    exact h s t
  exact hl.continuous

private theorem roadLength_one_le (r : Road) : 1 ≤ roadLength r := by
  cases r <;> norm_num [roadLength]

private noncomputable def onRoad (r : Road) (x : ℝ) : Point :=
  if h₀ : x ≤ 0 then .left
  else if hL : roadLength r ≤ x then .right
  else .interior r ⟨x, lt_of_not_ge h₀, lt_of_not_ge hL⟩

private theorem onRoad_of_nonpos (r : Road) {x : ℝ} (h : x ≤ 0) :
    onRoad r x = .left := by
  simp [onRoad, h]

private theorem onRoad_of_length_le (r : Road) {x : ℝ} (h : roadLength r ≤ x) :
    onRoad r x = .right := by
  simp [onRoad, not_le_of_gt ((roadLength_pos r).trans_le h), h]

private theorem onRoad_interior (r : Road) (x : Set.Ioo (0 : ℝ) (roadLength r)) :
    onRoad r x.val = .interior r x := by
  simp [onRoad, x.property.1.not_ge, x.property.2.not_ge]

private theorem roadDistance_left_right : roadDistance .left .right = 1 := by
  norm_num [roadDistance, distanceViaJunctions, alongRoadToLeft, alongRoadToRight]

private theorem onRoad_dist_le_ordered (r : Road) {x y : ℝ} (hxy : x ≤ y) :
    roadDistance (onRoad r x) (onRoad r y) ≤ y - x := by
  unfold onRoad
  split_ifs with hx hX hy hY
  all_goals try { rw [roadDistance_self]; linarith }
  all_goals
    first
    | rw [roadDistance_left_right]
      linarith [roadLength_one_le r]
    | exact (roadDistance_le_via _ _).trans ((via_le_ll _ _).trans
        (by simp only [alongRoadToLeft]; linarith))
    | exact (roadDistance_le_via _ _).trans ((via_le_rr _ _).trans
        (by simp only [alongRoadToRight]; linarith))
    | simp only [roadDistance, if_pos rfl]
      exact (min_le_left _ _).trans (by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith)
    | exfalso
      linarith [roadLength_pos r]

private theorem onRoad_dist_le (r : Road) (x y : ℝ) :
    roadDistance (onRoad r x) (onRoad r y) ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [onRoad_dist_le_ordered r h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), roadDistance_symm]
    exact onRoad_dist_le_ordered r h

private theorem onRoad_dist_ge_min (r : Road) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (roadLength r)) (hy : y ∈ Set.Icc 0 (roadLength r)) :
    min |x - y| 1 ≤ roadDistance (onRoad r x) (onRoad r y) := by
  obtain ⟨hx₀, hxL⟩ := hx
  obtain ⟨hy₀, hyL⟩ := hy
  have hL := roadLength_pos r
  have hm : min |x - y| 1 ≤ 1 := min_le_right _ _
  have ha : min |x - y| 1 ≤ |x - y| := min_le_left _ _
  unfold onRoad
  split_ifs
  all_goals
    simp only [roadDistance, if_pos rfl, if_pos trivial, distanceViaJunctions,
      alongRoadToLeft, alongRoadToRight, le_min_iff]
  all_goals repeat' apply And.intro
  all_goals
    first
    | exact ha
    | linarith
    | apply ha.trans
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

private def roadCoord (r : Road) : Point → ℝ
  | .left => 0
  | .right => roadLength r
  | .interior _ x => x.val

private theorem roadCoord_onRoad (r : Road) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (roadLength r)) : roadCoord r (onRoad r x) = x := by
  obtain ⟨hx₀, hxL⟩ := hx
  unfold onRoad
  split_ifs <;> change _ = x <;> simp only [roadCoord] <;> linarith

private theorem intrinsic_roadSpeed {T v : ℝ} {m : Time T → Point}
    (hm : speedAtMost v m) (hv : 0 ≤ v) (r : Road) (a b : Time T)
    (hab : a.val ≤ b.val)
    (hroad : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      ∃ x ∈ Set.Icc 0 (roadLength r), m t = onRoad r x) :
    |roadCoord r (m b) - roadCoord r (m a)| ≤ v * (b.val - a.val) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (v * (b.val - a.val))
  have hn₀ : (0 : ℝ) < n := (mul_nonneg hv (sub_nonneg.mpr hab)).trans_lt hn
  let Δ := (b.val - a.val) / n
  have hΔ : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab) hn₀.le
  have hΔn : (n : ℝ) * Δ = b.val - a.val := by
    dsimp [Δ]
    field_simp
  have hΔv : v * Δ < 1 := by
    dsimp [Δ]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hn₀).mpr (by simpa using hn)
  have ht (k : ℕ) (hk : k ≤ n) :
      a.val ≤ a.val + (k : ℝ) * Δ ∧ a.val + (k : ℝ) * Δ ≤ b.val := by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ],
      by linarith [mul_le_mul_of_nonneg_right hk' hΔ]⟩
  let t (k : ℕ) (hk : k ≤ n) : Time T :=
    ⟨a.val + (k : ℝ) * Δ, a.property.1.trans (ht k hk).1, (ht k hk).2.trans b.property.2⟩
  have ht₀ : t 0 (Nat.zero_le n) = a := by
    apply Subtype.ext
    change a.val + (0 : ℕ) * Δ = a.val
    simp
  have htn : t n le_rfl = b := by
    apply Subtype.ext
    change a.val + (n : ℝ) * Δ = b.val
    linarith
  have hseq (k : ℕ) (hk : k ≤ n) :
      |roadCoord r (m (t k hk)) - roadCoord r (m a)| ≤ (k : ℝ) * (v * Δ) := by
    induction k with
    | zero => simp [ht₀]
    | succ k ih =>
      have hk' : k ≤ n := (Nat.le_succ k).trans hk
      have he : (t (k + 1) hk).val - (t k hk').val = Δ := by
        change a.val + ((k + 1 : ℕ) : ℝ) * Δ - (a.val + (k : ℝ) * Δ) = Δ
        push_cast
        ring
      obtain ⟨x, hx, hmx⟩ := hroad (t (k + 1) hk) (ht (k + 1) hk).1 (ht (k + 1) hk).2
      obtain ⟨y, hy, hmy⟩ := hroad (t k hk') (ht k hk').1 (ht k hk').2
      have hd := hm (t (k + 1) hk) (t k hk')
      rw [he, abs_of_nonneg hΔ, hmx, hmy] at hd
      have hmin := (onRoad_dist_ge_min r hx hy).trans hd
      have habs : |x - y| ≤ v * Δ := by
        by_contra! h
        exact (not_lt_of_ge hmin) (lt_min h hΔv)
      calc
        |roadCoord r (m (t (k + 1) hk)) - roadCoord r (m a)|
            ≤ |roadCoord r (m (t (k + 1) hk)) - roadCoord r (m (t k hk'))| +
                |roadCoord r (m (t k hk')) - roadCoord r (m a)| := abs_sub_le _ _ _
        _ ≤ v * Δ + (k : ℝ) * (v * Δ) := by
          rw [hmx, roadCoord_onRoad r hx]
          exact add_le_add (by rw [hmy, roadCoord_onRoad r hy]; exact habs) (ih hk')
        _ = ((k + 1 : ℕ) : ℝ) * (v * Δ) := by push_cast; ring
  have h := hseq n le_rfl
  rw [htn] at h
  calc
    _ ≤ (n : ℝ) * (v * Δ) := h
    _ = v * (b.val - a.val) := by rw [← hΔn]; ring

private def clampTime (T : ℝ) (hT : 0 ≤ T) (s : ℝ) : Time T :=
  ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem clampTime_eq {T : ℝ} (hT : 0 ≤ T) (s : Time T) :
    clampTime T hT s.val = s := by
  apply Subtype.ext
  exact (congrArg (max 0) (min_eq_right s.property.2)).trans (max_eq_right s.property.1)

private theorem clampTime_dist_le {T : ℝ} (hT : 0 ≤ T) (x y : ℝ) :
    |(clampTime T hT x).val - (clampTime T hT y).val| ≤ |x - y| := by
  change |max 0 (min T x) - max 0 (min T y)| ≤ |x - y|
  by_cases hxy : x ≤ y
  · have h := max_le_max_left 0 (min_le_min_left T hxy)
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hxy)]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · have hyx := le_of_not_ge hxy
    have h := max_le_max_left 0 (min_le_min_left T hyx)
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hyx)]
    simp only [max_def, min_def]
    split_ifs <;> linarith

private theorem speedAtMost_linear_road {T : ℝ} (r : Road) (b c : ℝ) :
    speedAtMost |c| (fun t : Time T => onRoad r (b + c * t.val)) := by
  intro s t
  refine (onRoad_dist_le _ _ _).trans_eq ?_
  rw [show b + c * s.val - (b + c * t.val) = c * (s.val - t.val) by ring, abs_mul]

private theorem speedAtMost_mono {T v w : ℝ} {p : Time T → Point}
    (hv : speedAtMost v p) (hvw : v ≤ w) : speedAtMost w p := by
  intro s t
  exact (hv s t).trans (mul_le_mul_of_nonneg_right hvw (abs_nonneg _))

private theorem speedAtMost_roundTrip {T v : ℝ} (hv : 0 ≤ v)
    (r : Road) (c d : ℝ) :
    speedAtMost v (fun t : Time T => onRoad r (v * min (t.val - c) (d - t.val))) := by
  have hl : LipschitzWith 1 (fun t : Time T => t.val - c) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show s.val - c - (t.val - c) = s.val - t.val by ring]
  have hr : LipschitzWith 1 (fun t : Time T => d - t.val) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show d - s.val - (d - t.val) = t.val - s.val by ring, abs_sub_comm]
  have hmin : LipschitzWith 1 (fun t : Time T => min (t.val - c) (d - t.val)) := by
    simpa only [max_self] using hl.min hr
  intro s t
  refine (onRoad_dist_le _ _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hv]
  apply mul_le_mul_of_nonneg_left _ hv
  simpa only [Real.dist_eq, Subtype.dist_eq, NNReal.coe_one, one_mul] using hmin.dist_le_mul s t

private theorem exists_roundTrip_schedule {T v : ℝ} (hv : 0 ≤ v) (r : ℕ → Road)
    (a b : ℕ → ℝ) (hab : ∀ n, a n < b n) (horder : ∀ i j, i < j → b i ≤ a j)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, b n ≤ T) :
    ∃ m : Time T → Point, speedAtMost v m ∧
      (∀ n (t : Time T), a n ≤ t.val → t.val ≤ b n →
        m t = onRoad (r n) (v * min (t.val - a n) (b n - t.val))) ∧
      ∀ t : Time T, (∀ n, ¬ (a n < t.val ∧ t.val < b n)) → m t = .left := by
  classical
  let p (n : ℕ) (t : Time T) := onRoad (r n) (v * min (t.val - a n) (b n - t.val))
  have hp (n : ℕ) : speedAtMost v (p n) := speedAtMost_roundTrip hv (r n) (a n) (b n)
  let I (t : Time T) (n : ℕ) := a n < t.val ∧ t.val < b n
  have huniq (t : Time T) {i j : ℕ} (hi : I t i) (hj : I t j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact ((not_lt_of_ge (horder i j h)) (hj.1.trans hi.2)).elim
    · exact h
    · exact ((not_lt_of_ge (horder j i h)) (hi.1.trans hj.2)).elim
  let m (t : Time T) := if h : ∃ n, I t n then p (Classical.choose h) t else .left
  have hm (t : Time T) (n : ℕ) (h : I t n) : m t = p n t := by
    have he : ∃ j, I t j := ⟨n, h⟩
    dsimp [m]
    rw [dif_pos he, huniq t (Classical.choose_spec he) h]
  have hnone (t : Time T) (h : ∀ n, ¬ I t n) : m t = .left := by
    have he : ¬ ∃ n, I t n := fun ⟨n, hn⟩ => h n hn
    simp [m, he]
  have hbound (n : ℕ) (t : Time T) (h : ¬ I t n) : p n t = .left := by
    apply onRoad_of_nonpos
    apply mul_nonpos_of_nonneg_of_nonpos hv
    by_contra! hh
    exact h ⟨sub_pos.mp (lt_min_iff.mp hh).1, sub_pos.mp (lt_min_iff.mp hh).2⟩
  have hleft (n : ℕ) (t : Time T) (ht : I t n) :
      roadDistance .left (p n t) ≤ v * (t.val - a n) := by
    let u : Time T := ⟨a n, ha n, (hab n).le.trans (hb n)⟩
    have hu : ¬ I u n := fun h => (lt_irrefl _ h.1)
    have h := hp n u t
    rw [hbound n u hu] at h
    change roadDistance .left (p n t) ≤ v * |a n - t.val| at h
    rwa [abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub] at h
  have hright (n : ℕ) (t : Time T) (ht : I t n) :
      roadDistance (p n t) .left ≤ v * (b n - t.val) := by
    let u : Time T := ⟨b n, (ha n).trans (hab n).le, hb n⟩
    have hu : ¬ I u n := fun h => (lt_irrefl _ h.2)
    have h := hp n t u
    rw [hbound n u hu] at h
    change roadDistance (p n t) .left ≤ v * |t.val - b n| at h
    rwa [abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub] at h
  refine ⟨m, ?_, ?_, hnone⟩
  · have ordered (u t : Time T) (hut : u.val ≤ t.val) :
        roadDistance (m u) (m t) ≤ v * |u.val - t.val| := by
      by_cases hu : ∃ i, I u i
      · obtain ⟨i, hi⟩ := hu
        rw [hm u i hi]
        by_cases ht : ∃ j, I t j
        · obtain ⟨j, hj⟩ := ht
          rw [hm t j hj]
          rcases lt_trichotomy i j with hij | hij | hji
          · have h := (roadDistance_triangle (p i u) .left (p j t)).trans
              (add_le_add (hright i u hi) (hleft j t hj))
            rw [abs_of_nonpos (sub_nonpos.mpr hut), neg_sub]
            exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (horder i j hij) hv])
          · subst j
            exact hp i u t
          · exact ((not_lt_of_ge hut) ((hj.2.trans_le (horder j i hji)).trans hi.1)).elim
        · have htn (j : ℕ) : ¬ I t j := fun hj => ht ⟨j, hj⟩
          rw [hnone t htn, ← hbound i t (htn i)]
          exact hp i u t
      · have hun (i : ℕ) : ¬ I u i := fun hi => hu ⟨i, hi⟩
        rw [hnone u hun]
        by_cases ht : ∃ j, I t j
        · obtain ⟨j, hj⟩ := ht
          rw [hm t j hj, ← hbound j u (hun j)]
          exact hp j u t
        · rw [hnone t (fun j hj => ht ⟨j, hj⟩), roadDistance_self]
          positivity
    intro u t
    rcases le_total u.val t.val with h | h
    · exact ordered u t h
    · rw [roadDistance_symm, abs_sub_comm]
      exact ordered t u h
  · intro n t ha' hb'
    change m t = p n t
    by_cases hh : I t n
    · exact hm t n hh
    · rw [hbound n t hh]
      apply hnone
      intro i hi
      rcases lt_trichotomy i n with h | h | h
      · exact (not_lt_of_ge ((horder i n h).trans ha')) hi.2
      · exact hh (h ▸ hi)
      · exact (not_lt_of_ge (hb'.trans (horder n i h))) hi.1

private theorem speedAtMost_glue {T v : ℝ} (τ : Time T) {p q : Time T → Point}
    (hp : speedAtMost v p) (hq : speedAtMost v q) (he : p τ = q τ) :
    speedAtMost v (fun t => if t.val ≤ τ.val then p t else q t) := by
  let f (t : Time T) := if t.val ≤ τ.val then p t else q t
  have ordered (s t : Time T) (h : s.val ≤ t.val) :
      roadDistance (f s) (f t) ≤ v * |s.val - t.val| := by
    dsimp [f]
    split_ifs with hs ht ht
    · exact hp s t
    · have h₁ := hp s τ
      have h₂ := hq τ t
      rw [← he] at h₂
      rw [abs_of_nonpos (sub_nonpos.mpr hs)] at h₁
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ht))] at h₂
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact (roadDistance_triangle _ (p τ) _).trans (by linarith)
    · exact (hs (h.trans ht)).elim
    · exact hq s t
  intro s t
  rcases le_total s.val t.val with h | h
  · exact ordered s t h
  · change roadDistance (f s) (f t) ≤ v * |s.val - t.val|
    rw [roadDistance_symm (f s), abs_sub_comm]
    exact ordered t s h

private theorem exists_concatenated_schedule {T U v : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hv : 0 ≤ v) {p : Time T → Point} {q : Time U → Point}
    (hp : speedAtMost v p) (hq : speedAtMost v q)
    (he : p ⟨T, hT, le_rfl⟩ = q ⟨0, le_rfl, hU⟩) :
    ∃ m : Time (T + U) → Point, speedAtMost v m ∧
      (∀ t : Time T, m ⟨t.val, t.property.1, by linarith [t.property.2]⟩ = p t) ∧
      (∀ t : Time U, m ⟨T + t.val, add_nonneg hT t.property.1,
        add_le_add_right t.property.2 T⟩ = q t) := by
  let a : Time (T + U) := ⟨T, hT, le_add_of_nonneg_right hU⟩
  let f (t : Time (T + U)) := p (clampTime T hT t.val)
  let g (t : Time (T + U)) := q (clampTime U hU (t.val - T))
  have hf : speedAtMost v f := by
    intro s t
    exact (hp (clampTime T hT s.val) (clampTime T hT t.val)).trans
      (mul_le_mul_of_nonneg_left (clampTime_dist_le hT s.val t.val) hv)
  have hg : speedAtMost v g := by
    intro s t
    have h := clampTime_dist_le hU (s.val - T) (t.val - T)
    rw [sub_sub_sub_cancel_right] at h
    exact (hq (clampTime U hU (s.val - T)) (clampTime U hU (t.val - T))).trans
      (mul_le_mul_of_nonneg_left h hv)
  have hfa : f a = p ⟨T, hT, le_rfl⟩ :=
    congrArg p (clampTime_eq hT ⟨T, hT, le_rfl⟩)
  have hga : g a = q ⟨0, le_rfl, hU⟩ := by
    change q (clampTime U hU (T - T)) = _
    rw [sub_self]
    exact congrArg q (clampTime_eq hU ⟨0, le_rfl, hU⟩)
  have hfg : f a = g a := hfa.trans (he.trans hga.symm)
  refine ⟨fun t => if t.val ≤ a.val then f t else g t, speedAtMost_glue a hf hg hfg, ?_, ?_⟩
  · intro t
    exact (if_pos t.property.2).trans (congrArg p (clampTime_eq hT t))
  · intro t
    have hgt : g ⟨T + t.val, add_nonneg hT t.property.1, add_le_add_right t.property.2 T⟩ =
        q t := by
      change q (clampTime U hU (T + t.val - T)) = _
      rw [add_sub_cancel_left]
      exact congrArg q (clampTime_eq hU t)
    rcases t.property.1.lt_or_eq with ht | ht
    · have h : ¬T + t.val ≤ a.val := by change ¬T + t.val ≤ T; linarith
      exact (if_neg h).trans hgt
    · have hb : (⟨T + t.val, add_nonneg hT t.property.1, add_le_add_right t.property.2 T⟩ :
          Time (T + U)) = a := by
        apply Subtype.ext
        change T + t.val = T
        linarith
      rw [hb] at hgt ⊢
      exact (if_pos (le_refl a.val)).trans (hfg.trans hgt)

private def weedReaches {T : ℝ} (m : Time T → Point) (u : Time T) (p : Point) : Prop :=
  ∃ w : Time T → Point, speedAtMost 1 w ∧ w u = p ∧
    ∀ t : Time T, t.val ≤ u.val → w t ≠ m t

private theorem canClear_mono {v w : ℝ} (hc : canClear v) (hvw : v ≤ w) : canClear w := by
  obtain ⟨hv, T, hT, m, hm, hclear⟩ := hc
  exact ⟨hv.trans hvw, T, hT, m, speedAtMost_mono hm hvw, hclear⟩

private def reverseTime {T : ℝ} (t : Time T) : Time T :=
  ⟨T - t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩

private theorem reverseTime_reverseTime {T : ℝ} (t : Time T) :
    reverseTime (reverseTime t) = t := by
  apply Subtype.ext
  change T - (T - t.val) = t.val
  ring

private theorem speedAtMost_reverseTime {T v : ℝ} {p : Time T → Point}
    (hp : speedAtMost v p) : speedAtMost v (fun t => p (reverseTime t)) := by
  intro s t
  have h := hp (reverseTime s) (reverseTime t)
  change roadDistance (p (reverseTime s)) (p (reverseTime t)) ≤
    v * |T - s.val - (T - t.val)| at h
  rwa [show T - s.val - (T - t.val) = t.val - s.val by ring, abs_sub_comm] at h

private def reversePoint : Point → Point
  | .left => .right
  | .right => .left
  | .interior r x =>
    .interior r ⟨roadLength r - x.val, sub_pos.mpr x.property.2,
      sub_lt_self _ x.property.1⟩

private theorem reversePoint_reversePoint (p : Point) : reversePoint (reversePoint p) = p := by
  cases p with
  | left => rfl
  | right => rfl
  | interior r x =>
    have h : (⟨roadLength r - (roadLength r - x.val),
        sub_pos.mpr (sub_lt_self _ x.property.1),
        sub_lt_self _ (sub_pos.mpr x.property.2)⟩ : Set.Ioo 0 (roadLength r)) = x := by
      apply Subtype.ext
      simp only
      ring
    simpa only [reversePoint, h]

private theorem alongLeft_reversePoint (p : Point) :
    alongRoadToLeft (reversePoint p) = alongRoadToRight p := by
  cases p <;> rfl

private theorem alongRight_reversePoint (p : Point) :
    alongRoadToRight (reversePoint p) = alongRoadToLeft p := by
  cases p <;> simp [reversePoint, alongRoadToRight, alongRoadToLeft]

private theorem via_reversePoint (p q : Point) :
    distanceViaJunctions (reversePoint p) (reversePoint q) = distanceViaJunctions p q := by
  unfold distanceViaJunctions
  simp only [alongLeft_reversePoint, alongRight_reversePoint]
  rw [min_left_comm, min_comm (alongRoadToRight p + 1 + alongRoadToLeft q)]

private theorem roadDistance_reversePoint (p q : Point) :
    roadDistance (reversePoint p) (reversePoint q) = roadDistance p q := by
  have h := via_reversePoint p q
  cases p <;> cases q <;> try exact h
  rename_i r x s y
  simp only [reversePoint, roadDistance]
  split_ifs with hrs
  · subst s
    change min |roadLength r - x.val - (roadLength r - y.val)|
      (distanceViaJunctions (reversePoint (.interior r x)) (reversePoint (.interior r y))) = _
    rw [h, show roadLength r - x.val - (roadLength r - y.val) = y.val - x.val by ring,
      abs_sub_comm y.val]
  · exact h

private theorem speedAtMost_reversePoint {T v : ℝ} {p : Time T → Point}
    (hp : speedAtMost v p) : speedAtMost v (fun t => reversePoint (p t)) := by
  intro s t
  rw [roadDistance_reversePoint]
  exact hp s t

private theorem weedReaches_reversePoint {T : ℝ} {m : Time T → Point}
    {t : Time T} {p : Point} (h : weedReaches m t p) :
    weedReaches (fun u => reversePoint (m u)) t (reversePoint p) := by
  obtain ⟨w, hw, he, hs⟩ := h
  refine ⟨fun u => reversePoint (w u), speedAtMost_reversePoint hw, congrArg reversePoint he, ?_⟩
  intro u hut hu
  apply hs u hut
  simpa only [reversePoint_reversePoint] using congrArg reversePoint hu

private def roadInterior (r : Road) : Set Point := Set.range (Point.interior r)

private theorem via_ge_min_coordinate (p q : Point) :
    min (alongRoadToLeft p) (alongRoadToRight p) ≤ distanceViaJunctions p q := by
  obtain ⟨hl, hr, _⟩ := coordinate_bounds q
  have h₁ : min (alongRoadToLeft p) (alongRoadToRight p) ≤ alongRoadToLeft p := min_le_left _ _
  have h₂ : min (alongRoadToLeft p) (alongRoadToRight p) ≤ alongRoadToRight p := min_le_right _ _
  simp only [distanceViaJunctions, le_min_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem isOpen_roadInterior (r : Road) : IsOpen (roadInterior r) := by
  apply Metric.isOpen_iff.mpr
  rintro p ⟨x, rfl⟩
  refine ⟨min x.val (roadLength r - x.val), lt_min x.property.1 (sub_pos.mpr x.property.2), ?_⟩
  intro q hq
  have hdist : roadDistance (.interior r x) q < min x.val (roadLength r - x.val) := by
    rw [roadDistance_symm]
    exact hq
  have hsep : min x.val (roadLength r - x.val) ≤ distanceViaJunctions (.interior r x) q :=
    via_ge_min_coordinate (.interior r x) q
  cases q with
  | left => exact (not_lt_of_ge hsep hdist).elim
  | right => exact (not_lt_of_ge hsep hdist).elim
  | interior s y =>
    by_cases h : r = s
    · subst s
      exact ⟨y, rfl⟩
    · rw [roadDistance, if_neg h] at hdist
      exact (not_lt_of_ge hsep hdist).elim

private theorem roadInterior_disjoint {r s : Road} (hrs : r ≠ s) :
    Disjoint (roadInterior r) (roadInterior s) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, rfl⟩ ⟨y, h⟩
  exact hrs ((Point.interior.inj h).1.symm)

private theorem preconnected_subset_roadInterior {S : Set Point}
    (hS : IsPreconnected S) (hn : ∀ p ∈ S, p ≠ .left ∧ p ≠ .right)
    (r : Road) (h : (S ∩ roadInterior r).Nonempty) : S ⊆ roadInterior r := by
  let others : Set Point := ⋃ s : {s : Road // s ≠ r}, roadInterior s.val
  have hothers : IsOpen others := isOpen_iUnion (fun s => isOpen_roadInterior s.val)
  have hcover : S ⊆ roadInterior r ∪ others := by
    intro p hp
    obtain ⟨hl, hr⟩ := hn p hp
    cases p with
    | left => exact (hl rfl).elim
    | right => exact (hr rfl).elim
    | interior s x =>
      by_cases he : s = r
      · subst s
        exact Or.inl ⟨x, rfl⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨s, he⟩, x, rfl⟩)
  have hdisj : Disjoint (roadInterior r) others := by
    rw [Set.disjoint_left]
    intro p hp hothers'
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hothers'
    exact Set.disjoint_left.mp (roadInterior_disjoint (Ne.symm s.property)) hp hs
  have hd : S ∩ (roadInterior r ∩ others) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint.mp hS) _ _
      (isOpen_roadInterior r) hothers hcover hd with hl | hr
  · exact hl
  · obtain ⟨p, hp, hpr⟩ := h
    exact (Set.disjoint_left.mp hdisj hpr (hr hp)).elim

private theorem continuous_clampTime {T : ℝ} (hT : 0 ≤ T) :
    Continuous (clampTime T hT) := by
  have h : LipschitzWith 1 (clampTime T hT) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      clampTime_dist_le hT s t
  exact h.continuous

private theorem path_on_one_road_of_interval {T : ℝ} {m : Time T → Point}
    (hm : Continuous m) (S : Set ℝ) (hS : IsPreconnected S)
    (hT : 0 ≤ T) (hST : S ⊆ Set.Icc 0 T)
    (hn : ∀ t : Time T, t.val ∈ S → m t ≠ .left ∧ m t ≠ .right)
    (t : Time T) (ht : t.val ∈ S) (r : Road) (hr : m t ∈ roadInterior r) :
    ∀ u : Time T, u.val ∈ S → m u ∈ roadInterior r := by
  let f (s : ℝ) := m (clampTime T hT s)
  have hf : Continuous f := hm.comp (continuous_clampTime hT)
  have he (u : Time T) : f u.val = m u := congrArg m (clampTime_eq hT u)
  have hp : ∀ p ∈ f '' S, p ≠ .left ∧ p ≠ .right := by
    rintro p ⟨s, hs, rfl⟩
    let u : Time T := ⟨s, hST hs⟩
    change f u.val ≠ .left ∧ f u.val ≠ .right
    rw [he]
    exact hn u hs
  have hsub := preconnected_subset_roadInterior (hS.image f hf.continuousOn) hp r
    ⟨m t, ⟨t.val, ht, he t⟩, hr⟩
  intro u hu
  exact hsub ⟨u.val, hu, he u⟩

private theorem last_visit_to {T : ℝ} {m : Time T → Point}
    (hm : Continuous m) (a b : Time T) (p : Point)
    (h : ∃ u : Time T, a.val ≤ u.val ∧ u.val ≤ b.val ∧ m u = p) :
    ∃ c : Time T, a.val ≤ c.val ∧ c.val ≤ b.val ∧ m c = p ∧
      ∀ t : Time T, c.val < t.val → t.val ≤ b.val → m t ≠ p := by
  let hT := a.property.1.trans a.property.2
  let f (s : ℝ) := m (clampTime T hT s)
  have hf : Continuous f := hm.comp (continuous_clampTime hT)
  have he (u : Time T) : f u.val = m u := congrArg m (clampTime_eq hT u)
  let S := Set.Icc a.val b.val ∩ f ⁻¹' ({p} : Set Point)
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨u, hau, hub, hu⟩ := h
  obtain ⟨c, hc, hmax⟩ := hS.exists_isGreatest ⟨u.val, ⟨hau, hub⟩, (he u).trans hu⟩
  let c' : Time T := ⟨c, a.property.1.trans hc.1.1, hc.1.2.trans b.property.2⟩
  refine ⟨c', hc.1.1, hc.1.2, (he c').symm.trans hc.2, ?_⟩
  intro t hct htb ht
  exact (not_le_of_gt hct) (hmax ⟨⟨hc.1.1.trans hct.le, htb⟩, (he t).trans ht⟩)

private theorem roadDistance_right_interior (r : Road)
    (x : Set.Ioo (0 : ℝ) (roadLength r)) :
    roadDistance .right (.interior r x) = min (roadLength r - x.val) (1 + x.val) := by
  simp only [roadDistance, distanceViaJunctions, alongRoadToLeft, alongRoadToRight, zero_add, add_zero]
  refine le_antisymm (le_min ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)) ?_
  refine le_min (min_le_right _ _) (le_min (min_le_left _ _) (le_min ?_ (min_le_right _ _)))
  exact (min_le_left _ _).trans (by linarith)

private theorem return_sweep_gap {T v : ℝ} {m w : Time T → Point}
    (hw : speedAtMost 1 w) (r : Road) (a b : Time T)
    (hab : a.val ≤ b.val) (hv : 0 ≤ v) (hshort : b.val - a.val < 1)
    (hpeak : v * (b.val - a.val) ≤ roadLength r)
    (hm : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      m t = onRoad r (v * (b.val - t.val)))
    (hsafe : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val → w t ≠ m t)
    (x : Set.Ioo (0 : ℝ) (roadLength r)) (hx : w b = .interior r x) :
    v * (b.val - a.val) - (b.val - a.val) ≤ x.val := by
  by_contra! hgap
  have hT : 0 ≤ T := a.property.1.trans a.property.2
  have hcont := continuous_of_speedAtMost (by norm_num : (0 : ℝ) ≤ 1) hw
  have hnR (t : Time T) (hat : a.val ≤ t.val) (htb : t.val ≤ b.val) : w t ≠ .right := by
    intro he
    have h := hw t b
    rw [he, hx, roadDistance_right_interior, abs_of_nonpos (sub_nonpos.mpr htb), one_mul] at h
    exact (not_lt_of_ge h) (lt_min (by linarith) (by linarith [x.property.1]))
  have hclass : ∃ c : Time T, a.val ≤ c.val ∧ c.val ≤ b.val ∧
      (c = a ∨ w c = .left) ∧
      (∀ t : Time T, c.val < t.val → t.val ≤ b.val → w t ≠ .left) := by
    by_cases h : ∃ u : Time T, a.val ≤ u.val ∧ u.val ≤ b.val ∧ w u = .left
    · obtain ⟨c, hac, hcb, hc, hl⟩ := last_visit_to hcont a b .left h
      exact ⟨c, hac, hcb, Or.inr hc, hl⟩
    · exact ⟨a, le_rfl, hab, Or.inl rfl, fun t hat htb ht => h ⟨t, hat.le, htb, ht⟩⟩
  obtain ⟨c, hac, hcb, hc, hL⟩ := hclass
  have hroad (t : Time T) (hct : c.val ≤ t.val) (htb : t.val ≤ b.val) :
      ∃ y ∈ Set.Icc 0 (roadLength r), w t = onRoad r y := by
    by_cases hleft : w t = .left
    · exact ⟨0, ⟨le_rfl, (roadLength_pos r).le⟩, hleft.trans (onRoad_of_nonpos r le_rfl).symm⟩
    have hS : ∀ u : Time T, u.val ∈ Set.Icc t.val b.val → w u ≠ .left ∧ w u ≠ .right := by
      intro u hu
      refine ⟨?_, hnR u (hac.trans (hct.trans hu.1)) hu.2⟩
      rcases hu.1.lt_or_eq with h | h
      · exact hL u (hct.trans_lt h) hu.2
      · have he : t = u := Subtype.ext h
        exact he ▸ hleft
    obtain ⟨y, hy⟩ := path_on_one_road_of_interval hcont (Set.Icc t.val b.val)
      isPreconnected_Icc hT (fun s hs => ⟨t.property.1.trans hs.1, hs.2.trans b.property.2⟩)
      hS b ⟨htb, le_rfl⟩ r ⟨x, hx.symm⟩ t ⟨le_rfl, htb⟩
    exact ⟨y.val, ⟨y.property.1.le, y.property.2.le⟩, hy.symm.trans (onRoad_interior r y).symm⟩
  have hlam (t : Time T) (hct : c.val ≤ t.val) (htb : t.val ≤ b.val) :
      w t = onRoad r (roadCoord r (w t)) := by
    obtain ⟨y, hy, he⟩ := hroad t hct htb
    rw [he, roadCoord_onRoad r hy]
  have hzero : roadCoord r (w c) - v * (b.val - c.val) ≤ 0 := by
    rcases hc with h | h
    · have hdist := intrinsic_roadSpeed hw (by norm_num) r c b hcb hroad
      rw [hx, roadCoord, one_mul] at hdist
      have hx' := (neg_le_abs (x.val - roadCoord r (w c))).trans hdist
      rw [h] at hx' ⊢
      linarith
    · rw [h, roadCoord]
      linarith [mul_nonneg hv (sub_nonneg.mpr hcb)]
  let F (s : ℝ) := roadCoord r (w (clampTime T hT s)) - v * (b.val - s)
  have hFe (t : Time T) : F t.val = roadCoord r (w t) - v * (b.val - t.val) := by
    dsimp [F]
    rw [clampTime_eq]
  have hLip : LipschitzOnWith 1 (fun s : ℝ => roadCoord r (w (clampTime T hT s)))
      (Set.Icc c.val b.val) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    let s' : Time T := ⟨s, c.property.1.trans hs.1, hs.2.trans b.property.2⟩
    let t' : Time T := ⟨t, c.property.1.trans ht.1, ht.2.trans b.property.2⟩
    change dist (roadCoord r (w (clampTime T hT s'.val)))
      (roadCoord r (w (clampTime T hT t'.val))) ≤ 1 * dist s'.val t'.val
    rw [clampTime_eq, clampTime_eq, Real.dist_eq, Real.dist_eq, one_mul]
    rcases le_total s'.val t'.val with h | h
    · rw [abs_sub_comm s'.val, abs_of_nonneg (sub_nonneg.mpr h),
        abs_sub_comm (roadCoord r (w s'))]
      exact (intrinsic_roadSpeed hw (by norm_num) r s' t' h
        (fun u hu h'u => hroad u (hs.1.trans hu) (h'u.trans ht.2))).trans_eq (one_mul _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (intrinsic_roadSpeed hw (by norm_num) r t' s' h
        (fun u hu h'u => hroad u (ht.1.trans hu) (h'u.trans hs.2))).trans_eq (one_mul _)
  have hF : ContinuousOn F (Set.Icc c.val b.val) := hLip.continuousOn.sub (by fun_prop)
  have hends : (0 : ℝ) ∈ Set.Icc (F c.val) (F b.val) := by
    rw [hFe c, hFe b, hx, roadCoord]
    simpa using And.intro hzero x.property.1.le
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc hcb hF hends
  let t : Time T := ⟨s, c.property.1.trans hs.1, hs.2.trans b.property.2⟩
  have he : roadCoord r (w t) = v * (b.val - t.val) := by
    change F t.val = 0 at hFs
    rw [hFe] at hFs
    linarith
  apply hsafe t (hac.trans hs.1) hs.2
  exact (hlam t hs.1 hs.2).trans (by rw [he, hm t (hac.trans hs.1) hs.2])

private theorem first_visit_to {T : ℝ} {m : Time T → Point}
    (hm : Continuous m) (a b : Time T) (p : Point)
    (h : ∃ u : Time T, a.val ≤ u.val ∧ u.val ≤ b.val ∧ m u = p) :
    ∃ c : Time T, a.val ≤ c.val ∧ c.val ≤ b.val ∧ m c = p ∧
      ∀ t : Time T, a.val ≤ t.val → t.val < c.val → m t ≠ p := by
  let hT := a.property.1.trans a.property.2
  let f (s : ℝ) : Point := m (clampTime T hT s)
  have hf : Continuous f := hm.comp (continuous_clampTime hT)
  have he (u : Time T) : f u.val = m u := congrArg m (clampTime_eq hT u)
  let S := Set.Icc a.val b.val ∩ f ⁻¹' ({p} : Set Point)
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨u, hau, hub, hu⟩ := h
  obtain ⟨c, hc, hmin⟩ := hS.exists_isLeast ⟨u.val, ⟨hau, hub⟩, (he u).trans hu⟩
  let c' : Time T := ⟨c, a.property.1.trans hc.1.1, hc.1.2.trans b.property.2⟩
  refine ⟨c', hc.1.1, hc.1.2, (he c').symm.trans hc.2, ?_⟩
  intro t hat htc ht
  exact (not_le_of_gt htc) (hmin ⟨⟨hat, htc.le.trans hc.1.2⟩, (he t).trans ht⟩)

private theorem road_trace_ending_interior {T : ℝ} {w : Time T → Point}
    (hw : Continuous w) (a b : Time T) (hab : a.val ≤ b.val)
    (r : Road) (x : Set.Ioo 0 (roadLength r)) (hx : w b = .interior r x) :
    ∃ c : Time T, a.val ≤ c.val ∧ c.val ≤ b.val ∧
      (c = a ∨ w c = .left ∨ w c = .right) ∧
      ∀ t : Time T, c.val ≤ t.val → t.val ≤ b.val →
        ∃ y ∈ Set.Icc 0 (roadLength r), w t = onRoad r y := by
  let hT := a.property.1.trans a.property.2
  let f (s : ℝ) : Point := w (clampTime T hT s)
  have hf : Continuous f := hw.comp (continuous_clampTime hT)
  have he (u : Time T) : f u.val = w u := congrArg w (clampTime_eq hT u)
  let J : Set ℝ := f ⁻¹' ({Point.left, Point.right} : Set Point)
  have hJ : IsClosed J :=
    (isClosed_singleton.union isClosed_singleton :
      IsClosed (({Point.left} : Set Point) ∪ {Point.right})).preimage hf
  have hmem (u : Time T) : u.val ∈ J ↔ w u = .left ∨ w u = .right := by
    change f u.val ∈ ({Point.left, Point.right} : Set Point) ↔ _
    simp only [he, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hC : ∃ c : Time T, a.val ≤ c.val ∧ c.val ≤ b.val ∧
      (c = a ∨ w c = .left ∨ w c = .right) ∧
      ∀ t : Time T, c.val < t.val → t.val ≤ b.val → w t ≠ .left ∧ w t ≠ .right := by
    by_cases h : (Set.Icc a.val b.val ∩ J).Nonempty
    · obtain ⟨c, hc, hmax⟩ := (isCompact_Icc.inter_right hJ).exists_isGreatest h
      let c' : Time T := ⟨c, a.property.1.trans hc.1.1, hc.1.2.trans b.property.2⟩
      refine ⟨c', hc.1.1, hc.1.2, Or.inr ((hmem c').mp hc.2), fun t hct htb => ?_⟩
      have hn : t.val ∉ J := fun ht => hct.not_ge (hmax ⟨⟨hc.1.1.trans hct.le, htb⟩, ht⟩)
      exact ⟨fun h => hn ((hmem t).mpr (Or.inl h)), fun h => hn ((hmem t).mpr (Or.inr h))⟩
    · refine ⟨a, le_rfl, hab, Or.inl rfl, fun t hat htb => ?_⟩
      have hn : t.val ∉ J := fun ht => h ⟨t.val, ⟨hat.le, htb⟩, ht⟩
      exact ⟨fun h => hn ((hmem t).mpr (Or.inl h)), fun h => hn ((hmem t).mpr (Or.inr h))⟩
  obtain ⟨c, hac, hcb, hc, hn⟩ := hC
  refine ⟨c, hac, hcb, hc, fun t hct htb => ?_⟩
  by_cases hl : w t = .left
  · exact ⟨0, ⟨le_rfl, (roadLength_pos r).le⟩, hl.trans (onRoad_of_nonpos r le_rfl).symm⟩
  by_cases hr : w t = .right
  · exact ⟨roadLength r, ⟨(roadLength_pos r).le, le_rfl⟩,
      hr.trans (onRoad_of_length_le r le_rfl).symm⟩
  have hh (u : Time T) (hu : u.val ∈ Set.Icc t.val b.val) : w u ≠ .left ∧ w u ≠ .right := by
    rcases hu.1.lt_or_eq with h | h
    · exact hn u (hct.trans_lt h) hu.2
    · have heq : t = u := Subtype.ext h
      subst u
      exact ⟨hl, hr⟩
  obtain ⟨y, hy⟩ := path_on_one_road_of_interval hw (Set.Icc t.val b.val) isPreconnected_Icc hT
    (fun _ h => ⟨t.property.1.trans h.1, h.2.trans b.property.2⟩) hh
    b ⟨htb, le_rfl⟩ r ⟨x, hx.symm⟩ t ⟨le_rfl, htb⟩
  exact ⟨y.val, ⟨y.property.1.le, y.property.2.le⟩, hy.symm.trans (onRoad_interior r y).symm⟩

private theorem continuousOn_roadCoord {T v : ℝ} {w : Time T → Point}
    (hw : speedAtMost v w) (hv : 0 ≤ v) (a b : Time T) (r : Road)
    (hroad : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      ∃ x ∈ Set.Icc 0 (roadLength r), w t = onRoad r x) :
    ContinuousOn (fun s : ℝ => roadCoord r (w (clampTime T (a.property.1.trans a.property.2) s)))
      (Set.Icc a.val b.val) := by
  let hT := a.property.1.trans a.property.2
  have hLip : LipschitzOnWith ⟨v, hv⟩ (fun s : ℝ => roadCoord r (w (clampTime T hT s)))
      (Set.Icc a.val b.val) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    let s' : Time T := ⟨s, a.property.1.trans hs.1, hs.2.trans b.property.2⟩
    let t' : Time T := ⟨t, a.property.1.trans ht.1, ht.2.trans b.property.2⟩
    change dist (roadCoord r (w (clampTime T hT s'.val)))
      (roadCoord r (w (clampTime T hT t'.val))) ≤ v * dist s'.val t'.val
    rw [clampTime_eq, clampTime_eq, Real.dist_eq, Real.dist_eq]
    rcases le_total s'.val t'.val with h | h
    · rw [abs_sub_comm s'.val, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (roadCoord r (w s'))]
      exact intrinsic_roadSpeed hw hv r s' t' h
        (fun u hu h'u => hroad u (hs.1.trans hu) (h'u.trans ht.2))
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact intrinsic_roadSpeed hw hv r t' s' h
        (fun u hu h'u => hroad u (ht.1.trans hu) (h'u.trans hs.2))
  exact hLip.continuousOn

private theorem road_coord_crossing_collision {T v u : ℝ} {m w : Time T → Point}
    (hm : speedAtMost v m) (hv : 0 ≤ v) (hw : speedAtMost u w) (hu : 0 ≤ u) (r : Road)
    (a b : Time T) (hab : a.val ≤ b.val)
    (hpath : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      ∃ x ∈ Set.Icc 0 (roadLength r), m t = onRoad r x)
    (hweed : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      ∃ x ∈ Set.Icc 0 (roadLength r), w t = onRoad r x)
    (ha : roadCoord r (m a) ≤ roadCoord r (w a))
    (hb : roadCoord r (w b) ≤ roadCoord r (m b)) :
    ∃ t : Time T, a.val ≤ t.val ∧ t.val ≤ b.val ∧ w t = m t := by
  let hT := a.property.1.trans a.property.2
  let F (s : ℝ) := roadCoord r (m (clampTime T hT s)) - roadCoord r (w (clampTime T hT s))
  have hF : ContinuousOn F (Set.Icc a.val b.val) :=
    (continuousOn_roadCoord hm hv a b r hpath).sub (continuousOn_roadCoord hw hu a b r hweed)
  have he (t : Time T) : F t.val = roadCoord r (m t) - roadCoord r (w t) := by
    dsimp only [F]
    rw [clampTime_eq]
  have h₀ : (0 : ℝ) ∈ Set.Icc (F a.val) (F b.val) := by
    rw [he a, he b]
    exact ⟨sub_nonpos.mpr ha, sub_nonneg.mpr hb⟩
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc hab hF h₀
  let t : Time T := ⟨s, a.property.1.trans hs.1, hs.2.trans b.property.2⟩
  obtain ⟨x, hx, hmx⟩ := hpath t hs.1 hs.2
  obtain ⟨y, hy, hwy⟩ := hweed t hs.1 hs.2
  change F t.val = 0 at hFs
  rw [he, hmx, hwy, roadCoord_onRoad r hx, roadCoord_onRoad r hy] at hFs
  exact ⟨t, hs.1, hs.2, hwy.trans (by rw [hmx, sub_eq_zero.mp hFs])⟩

private theorem weed_after_crossing_follows_from_left {T v : ℝ} {m w : Time T → Point}
    (hm : speedAtMost v m) (hv : 0 ≤ v) (hw : speedAtMost 1 w) (r : Road)
    (a b : Time T) (hab : a.val ≤ b.val) (ha : m a = .left) (hb : m b = .right)
    (hpath : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      ∃ x ∈ Set.Icc 0 (roadLength r), m t = onRoad r x)
    (hsafe : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val → w t ≠ m t)
    (x : Set.Ioo 0 (roadLength r)) (hx : w b = .interior r x) :
    ∃ c : Time T, a.val < c.val ∧ c.val ≤ b.val ∧ w c = .left ∧ x.val ≤ b.val - c.val := by
  obtain ⟨c, hac, hcb, hc, hweed⟩ := road_trace_ending_interior
    (continuous_of_speedAtMost (by norm_num : (0 : ℝ) ≤ 1) hw) a b hab r x hx
  have hcL : w c = .left := by
    by_contra hn
    have hcoord : roadCoord r (m c) ≤ roadCoord r (w c) := by
      rcases hc with hc | hc | hc
      · rw [hc, ha, roadCoord]
        obtain ⟨y, hy, hwy⟩ := hweed a (by rw [hc]) hab
        rw [hwy, roadCoord_onRoad r hy]
        exact hy.1
      · contradiction
      · rw [hc, roadCoord]
        obtain ⟨y, hy, hmy⟩ := hpath c hac hcb
        rw [hmy, roadCoord_onRoad r hy]
        exact hy.2
    obtain ⟨t, hct, htb, he⟩ := road_coord_crossing_collision hm hv hw (by norm_num) r c b hcb
      (fun t hct htb => hpath t (hac.trans hct) htb) hweed hcoord
      (by simpa only [hb, hx, roadCoord] using x.property.2.le)
    exact hsafe t (hac.trans hct) htb he
  have hac' : a.val < c.val := by
    refine lt_of_le_of_ne hac (fun h => ?_)
    have he : a = c := Subtype.ext h
    exact hsafe a le_rfl hab ((congrArg w he).trans (hcL.trans ha.symm))
  have hdist := intrinsic_roadSpeed hw (by norm_num) r c b hcb hweed
  rw [hcL, hx, roadCoord, roadCoord, sub_zero, abs_of_pos x.property.1, one_mul] at hdist
  exact ⟨c, hac', hcb, hcL, hdist⟩

private theorem weed_below_cone_trace {T : ℝ} {w : Time T → Point}
    (hw : speedAtMost 1 w) (a b : Time T) (hab : a.val ≤ b.val)
    (r : Road) (x : Set.Ioo 0 (roadLength r)) (hx : w b = .interior r x)
    (K : ℝ) (hK : K ≤ a.val + roadLength r) (hbx : b.val + x.val < K) :
    ∃ c : Time T, a.val ≤ c.val ∧ c.val ≤ b.val ∧
      (c = a ∨ w c = .left) ∧
      (∀ t : Time T, c.val ≤ t.val → t.val ≤ b.val →
        ∃ y ∈ Set.Icc 0 (roadLength r), w t = onRoad r y) ∧
      (∀ t : Time T, c.val ≤ t.val → t.val ≤ b.val → t.val + roadCoord r (w t) < K) := by
  obtain ⟨c, hac, hcb, hc, hweed⟩ := road_trace_ending_interior
    (continuous_of_speedAtMost (by norm_num : (0 : ℝ) ≤ 1) hw) a b hab r x hx
  have hbelow (t : Time T) (hct : c.val ≤ t.val) (htb : t.val ≤ b.val) :
      t.val + roadCoord r (w t) < K := by
    have hdist := intrinsic_roadSpeed hw (by norm_num) r t b htb
      (fun u htu hub => hweed u (hct.trans htu) hub)
    rw [hx, roadCoord, one_mul] at hdist
    linarith only [hbx, (neg_le_abs _).trans hdist]
  refine ⟨c, hac, hcb, ?_, hweed, hbelow⟩
  rcases hc with hc | hc | hc
  · exact Or.inl hc
  · exact Or.inr hc
  · have hh := hbelow c le_rfl hcb
    rw [hc, roadCoord] at hh
    linarith

private theorem weed_below_cone_propagation {T : ℝ} {w : Time T → Point}
    (hw : speedAtMost 1 w) (a b : Time T) (hab : a.val ≤ b.val)
    (r : Road) (x : Set.Ioo 0 (roadLength r)) (hx : w b = .interior r x)
    (K d : ℝ) (hK : K ≤ a.val + roadLength r) (hbx : b.val + x.val < K) (hd : 0 ≤ d)
    (hstart : ∀ y : Set.Ioo 0 (roadLength r), w a = .interior r y → a.val + y.val < K → y.val ≤ d) :
    x.val ≤ d + (b.val - a.val) := by
  obtain ⟨c, hac, hcb, hc, hweed, hbelow⟩ :=
    weed_below_cone_trace hw a b hab r x hx K hK hbx
  have hcCoord : roadCoord r (w c) ≤ d := by
    rcases hc with hc | hc
    · subst c
      obtain ⟨y, hy, hwy⟩ := hweed a le_rfl hab
      rcases hy.1.lt_or_eq with hy₀ | hy₀
      · have hyL : y < roadLength r := by
          have hh := hbelow a le_rfl hab
          rw [hwy, roadCoord_onRoad r hy] at hh
          linarith
        let z : Set.Ioo 0 (roadLength r) := ⟨y, hy₀, hyL⟩
        have hza : w a = .interior r z := hwy.trans (onRoad_interior r z)
        have hh := hbelow a le_rfl hab
        rw [hza, roadCoord] at hh ⊢
        exact hstart z hza hh
      · rw [hwy, roadCoord_onRoad r hy, ← hy₀]
        exact hd
    · simpa only [hc, roadCoord] using hd
  have hdist := intrinsic_roadSpeed hw (by norm_num) r c b hcb hweed
  rw [hx, roadCoord, one_mul] at hdist
  linarith only [hac, hcCoord, (le_abs_self _).trans hdist]

private theorem roundTrip_eliminates_weed_below_cone {T v : ℝ} {m w : Time T → Point}
    (hm : speedAtMost v m) (hv : 0 ≤ v) (hw : speedAtMost 1 w)
    (a p b : Time T) (hap : a.val ≤ p.val) (hpb : p.val ≤ b.val) (r : Road)
    (hpath : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      ∃ x ∈ Set.Icc 0 (roadLength r), m t = onRoad r x)
    (hmb : m b = .left)
    (hsafe : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val → w t ≠ m t)
    (K d : ℝ) (hK : K ≤ a.val + roadLength r) (hd : 0 ≤ d)
    (hstart : ∀ y : Set.Ioo 0 (roadLength r), w a = .interior r y → a.val + y.val < K → y.val ≤ d)
    (hpeak : d + (p.val - a.val) ≤ roadCoord r (m p))
    (x : Set.Ioo 0 (roadLength r)) (hx : w b = .interior r x) :
    K ≤ b.val + x.val := by
  by_contra! hbx
  obtain ⟨c, hac, hcb, hc, hweed, hbelow⟩ :=
    weed_below_cone_trace hw a b (hap.trans hpb) r x hx K hK hbx
  have hcontra (t : Time T) (hct : c.val ≤ t.val) (htb : t.val ≤ b.val)
      (ht : roadCoord r (w t) ≤ roadCoord r (m t)) : False := by
    obtain ⟨u, htu, hub, he⟩ := road_coord_crossing_collision hw (by norm_num) hm hv r t b htb
      (fun u htu hub => hweed u (hct.trans htu) hub)
      (fun u htu hub => hpath u (hac.trans (hct.trans htu)) hub) ht
      (by simpa only [hmb, hx, roadCoord] using x.property.1.le)
    exact hsafe u (hac.trans (hct.trans htu)) hub he.symm
  by_cases hcp : c.val ≤ p.val
  · obtain ⟨y, hy, hwy⟩ := hweed p hcp hpb
    have hcoord : p.val + y < K := by
      have hh := hbelow p hcp hpb
      rwa [hwy, roadCoord_onRoad r hy] at hh
    have hyL : y < roadLength r := by linarith
    apply hcontra p hcp hpb
    rw [hwy, roadCoord_onRoad r hy]
    rcases hy.1.lt_or_eq with hy₀ | hy₀
    · let z : Set.Ioo 0 (roadLength r) := ⟨y, hy₀, hyL⟩
      exact (weed_below_cone_propagation hw a p hap r z
        (hwy.trans (onRoad_interior r z)) K d hK hcoord hd hstart).trans hpeak
    · linarith only [hy₀, hpeak, hd, hap]
  · apply hcontra c le_rfl hcb
    rcases hc with he | he
    · exact (hcp (he.symm ▸ hap)).elim
    · obtain ⟨y, hy, hmy⟩ := hpath c hac hcb
      rw [he, roadCoord, hmy, roadCoord_onRoad r hy]
      exact hy.1

private theorem alternating_sweeps_weed_support {T v : ℝ} {m w : Time T → Point}
    (hm : speedAtMost v m) (hv : 0 ≤ v) (hw : speedAtMost 1 w)
    (r : ℕ → Road) (hr : ∀ n, r (n + 2) = r n)
    (a p : ℕ → Time T) (b : Time T) (K : Road → ℝ) (d : ℕ → ℝ)
    (hap : ∀ n, (a n).val ≤ (p n).val) (hpa : ∀ n, (p n).val ≤ (a (n + 1)).val)
    (hab : ∀ n, (a n).val ≤ b.val)
    (hK : ∀ n s, K s ≤ (a n).val + roadLength s)
    (hd : ∀ n, 0 ≤ d n)
    (hd' : ∀ n, (a (n + 1)).val - (a n).val ≤ d (n + 1))
    (hpath : ∀ n (t : Time T), (a n).val ≤ t.val → t.val ≤ (a (n + 1)).val →
      ∃ x ∈ Set.Icc 0 (roadLength (r n)), m t = onRoad (r n) x)
    (hends : ∀ n, m (a (n + 1)) = .left)
    (hpeak : ∀ n, d n + ((p n).val - (a n).val) ≤ roadCoord (r n) (m (p n)))
    (hsafe : ∀ t : Time T, t.val ≤ b.val → w t ≠ m t)
    (hfirst : ∀ x : Set.Ioo 0 (roadLength (r 0)),
      w (a 0) = .interior (r 0) x → (a 0).val + x.val < K (r 0) → x.val ≤ d 0)
    (hsecond : ∀ x : Set.Ioo 0 (roadLength (r 1)),
      w (a 0) = .interior (r 1) x → (a 0).val + x.val < K (r 1) → x.val ≤ 0)
    (hlimit : ∀ s : Road, s = r 0 ∨ s = r 1 → ∀ ε > 0,
      ∃ n, r (n + 1) = s ∧ b.val - (a n).val < ε) :
    ∀ (s : Road), s = r 0 ∨ s = r 1 → ∀ x : Set.Ioo 0 (roadLength s),
      w b = .interior s x → K s ≤ b.val + x.val := by
  let Width (n : ℕ) (s : Road) (D : ℝ) := ∀ x : Set.Ioo 0 (roadLength s),
    w (a n) = .interior s x → (a n).val + x.val < K s → x.val ≤ D
  have hstate (n : ℕ) : Width n (r n) (d n) ∧ Width n (r (n + 1)) 0 := by
    induction n with
    | zero => exact ⟨hfirst, hsecond⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro x hx hxK
        have h := weed_below_cone_propagation hw (a n) (a (n + 1)) ((hap n).trans (hpa n))
          (r (n + 1)) x hx (K (r (n + 1))) 0 (hK n _) hxK le_rfl ih.2
        linarith only [h, hd' n]
      · change Width (n + 1) (r (n + 2)) 0
        rw [hr n]
        intro x hx hxK
        have h := roundTrip_eliminates_weed_below_cone hm hv hw (a n) (p n) (a (n + 1))
          (hap n) (hpa n) (r n) (hpath n) (hends n)
          (fun t _ ht => hsafe t (ht.trans (hab (n + 1))))
          (K (r n)) (d n) (hK n _) (hd n) ih.1 (hpeak n) x hx
        exact (hxK.not_ge h).elim
  intro s hs x hx
  by_contra! hxK
  obtain ⟨n, hn, hnb⟩ := hlimit s hs x.val x.property.1
  have hwidth : Width n s 0 := hn ▸ (hstate n).2
  have h := weed_below_cone_propagation hw (a n) b (hab n)
    s x hx (K s) 0 (hK n _) hxK le_rfl hwidth
  linarith only [h, hnb]

private theorem reversePoint_onRoad {r : Road} {x : ℝ}
    (hx : x ∈ Set.Icc 0 (roadLength r)) :
    reversePoint (onRoad r x) = onRoad r (roadLength r - x) := by
  rcases hx.1.lt_or_eq with h₀ | h₀
  · rcases hx.2.lt_or_eq with hL | hL
    · let y : Set.Ioo 0 (roadLength r) := ⟨x, h₀, hL⟩
      let z : Set.Ioo 0 (roadLength r) := ⟨roadLength r - x, sub_pos.mpr hL, sub_lt_self _ h₀⟩
      exact (congrArg reversePoint (onRoad_interior r y)).trans (onRoad_interior r z).symm
    · rw [hL, onRoad_of_length_le r le_rfl, sub_self, onRoad_of_nonpos r le_rfl]
      rfl
  · rw [← h₀, onRoad_of_nonpos r le_rfl, sub_zero, onRoad_of_length_le r le_rfl]
    rfl

private theorem roadDistance_left_interior (r : Road)
    (x : Set.Ioo 0 (roadLength r)) :
    roadDistance .left (.interior r x) = min x.val (1 + roadLength r - x.val) := by
  let y : Set.Ioo 0 (roadLength r) :=
    ⟨roadLength r - x.val, sub_pos.mpr x.property.2, sub_lt_self _ x.property.1⟩
  have h := roadDistance_reversePoint Point.left (Point.interior r x)
  change roadDistance .right (.interior r y) = _ at h
  rw [← h, roadDistance_right_interior]
  dsimp [y]
  congr 1 <;> ring

private def Gap (r : Road) (g : ℝ) (p : Point) : Prop :=
  ∀ x : Set.Ioo 0 (roadLength r), p = .interior r x → g ≤ x.val

private theorem Gap.weaken {p : Point} {r : Road} {g h : ℝ}
    (hg : Gap r g p) (hh : h ≤ g) : Gap r h p :=
  fun x hx => hh.trans (hg x hx)

private theorem gap_during_absence {T : ℝ} {w : Time T → Point} (hw : speedAtMost 1 w)
    {a b : Time T} (hab : a.val ≤ b.val) {r : Road} {g : ℝ}
    (hg : g ≤ roadLength r) (hgap : Gap r g (w a))
    (hL : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val → w t ≠ .left) :
    Gap r (g - (b.val - a.val)) (w b) := by
  intro x hx
  by_contra! h
  obtain ⟨c, hac, hcb, hc, hroad, hbelow⟩ := weed_below_cone_trace hw a b hab r x hx
    (a.val + g) (by linarith) (by linarith)
  have hca : c = a := hc.resolve_right (hL c hac hcb)
  subst c
  obtain ⟨y, hy, hwya⟩ := hroad a le_rfl hab
  have hy₀ : 0 < y := lt_of_le_of_ne hy.1 (fun e =>
    hL a le_rfl hab (hwya.trans (onRoad_of_nonpos r e.symm.le)))
  have hy' := hbelow a le_rfl hab
  rw [hwya, roadCoord_onRoad r hy] at hy'
  let z : Set.Ioo 0 (roadLength r) := ⟨y, hy₀, by linarith⟩
  have hh := hgap z (hwya.trans (onRoad_interior r z))
  change g ≤ y at hh
  linarith only [hh, hy']

private theorem blocked_during_trip {T v : ℝ} {m w : Time T → Point}
    (hm : speedAtMost v m) (hv : 0 ≤ v) (hw : speedAtMost 1 w)
    (a c b : Time T) (hac : a.val ≤ c.val) (hcb : c.val ≤ b.val)
    (D : ℝ) (hD : c.val - a.val < D) (hshort : D ≤ 1)
    (j : Road) (hma : m a = .left)
    (hmj : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      ∃ x ∈ Set.Icc 0 (roadLength j), m t = onRoad j x)
    (hsafe : ∀ t, w t ≠ m t)
    (hfirst : ∀ t : Time T, a.val ≤ t.val → t.val < c.val → w t ≠ .left)
    (hgap : ∀ r : Road, r ≠ j → Gap r D (w a)) :
    w c ≠ .left := by
  intro hc
  have hwa : w a ≠ .left := by simpa only [hma] using hsafe a
  have hac' : a.val < c.val := lt_of_le_of_ne hac (fun e => hwa ((Subtype.ext e : a = c) ▸ hc))
  have hnR (u : Time T) (hau : a.val ≤ u.val) (huc : u.val ≤ c.val) : w u ≠ .right := by
    intro hu
    have hh := hw c u
    rw [hc, hu, roadDistance_left_right, abs_of_nonneg (sub_nonneg.mpr huc), one_mul] at hh
    linarith only [hh, hau, hD, hshort]
  obtain ⟨r, x, hx⟩ : ∃ (r : Road) (x : Set.Ioo 0 (roadLength r)), w a = .interior r x := by
    cases h : w a with
    | left => exact (hwa h).elim
    | right => exact (hnR a le_rfl hac h).elim
    | interior r x => exact ⟨r, x, rfl⟩
  have hr (u : Time T) (hau : a.val ≤ u.val) (huc : u.val ≤ c.val) :
      ∃ x ∈ Set.Icc 0 (roadLength r), w u = onRoad r x := by
    rcases huc.lt_or_eq with h | h
    · obtain ⟨z, hz⟩ := path_on_one_road_of_interval (continuous_of_speedAtMost (by norm_num) hw)
        (Set.Ico a.val c.val) isPreconnected_Ico (b.property.1.trans b.property.2)
        (fun s hs => ⟨a.property.1.trans hs.1, hs.2.le.trans c.property.2⟩)
        (fun u hu => ⟨hfirst u hu.1 hu.2, hnR u hu.1 hu.2.le⟩)
        a ⟨le_rfl, hac'⟩ r ⟨x, hx.symm⟩ u ⟨hau, h⟩
      exact ⟨z.val, ⟨z.property.1.le, z.property.2.le⟩, hz.symm.trans (onRoad_interior r z).symm⟩
    · have eq : u = c := Subtype.ext h
      subst u
      exact ⟨0, ⟨le_rfl, (roadLength_pos r).le⟩, hc.trans (onRoad_of_nonpos r le_rfl).symm⟩
  by_cases he : r = j
  · subst r
    have hend : roadCoord j (w c) ≤ roadCoord j (m c) := by
      obtain ⟨y, hy, hmy⟩ := hmj c hac hcb
      rw [hc, hmy, roadCoord_onRoad _ hy]
      exact hy.1
    obtain ⟨u, _, _, hu⟩ := road_coord_crossing_collision hm hv hw (by norm_num)
      j a c hac (fun t hat htc => hmj t hat (htc.trans hcb)) hr
      (by simpa only [hma, hx, roadCoord] using x.property.1.le) hend
    exact hsafe u hu
  · have hh := intrinsic_roadSpeed hw (by norm_num) r a c hac hr
    rw [hc, hx, roadCoord, roadCoord, zero_sub, abs_neg, abs_of_pos x.property.1, one_mul] at hh
    linarith only [hgap r he x hx, hh, hD]

private theorem trip_end_gap {T v : ℝ} {m w : Time T → Point}
    (hv : 0 ≤ v) (hw : speedAtMost 1 w) (hsafe : ∀ t, w t ≠ m t)
    (r : Road) (a b : Time T) (hab : a.val ≤ b.val) (hshort : b.val - a.val ≤ 1)
    (hdepth : v * ((b.val - a.val) / 2) ≤ roadLength r)
    (hpath : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val →
      m t = onRoad r (v * min (t.val - a.val) (b.val - t.val))) :
    Gap r (v * ((b.val - a.val) / 2) - (b.val - a.val) / 2) (w b) := by
  let p : Time T := ⟨(a.val + b.val) / 2, by linarith [a.property.1], by linarith [b.property.2]⟩
  have hap : a.val ≤ p.val := by dsimp [p]; linarith
  have hpb : p.val ≤ b.val := by dsimp [p]; linarith
  have hbp : b.val - p.val = (b.val - a.val) / 2 := by dsimp [p]; ring
  intro x hx
  have h := return_sweep_gap hw r p b hpb hv (by rw [hbp]; linarith)
      (by rw [hbp]; exact hdepth) (fun t hpt htb => by
        rw [hpath t (hap.trans hpt) htb, min_eq_right]
        linarith only [hpt, hbp]) (fun t _ _ => hsafe t) x hx
  rwa [hbp] at h

private theorem growing_trips_protect_left {T v : ℝ} {m w : Time T → Point}
    (hm : speedAtMost v m) (hv : 0 ≤ v) (hw : speedAtMost 1 w) (hsafe : ∀ t, w t ≠ m t)
    (A : Time T) (s : ℕ → Time T) (r : ℕ → Road) (k : Road)
    (hroads : ∀ n j, j ≠ r n → j = k ∨ j = r (n + 1))
    (hA : m A = .left) (ha : ∀ n, A.val < (s n).val)
    (hs : ∀ n, (s (n + 1)).val < (s n).val)
    (htend : ∀ t : Time T, A.val < t.val → ∃ n, (s n).val < t.val)
    (hshort : ∀ n, (s n).val - (s (n + 1)).val ≤ 1)
    (hdepth : ∀ n, v * (((s n).val - (s (n + 1)).val) / 2) ≤ roadLength (r n))
    (hrec : ∀ n, v * (((s (n + 1)).val - (s (n + 2)).val) / 2) -
      ((s (n + 1)).val - (s (n + 2)).val) / 2 = (s n).val - (s (n + 1)).val)
    (hpath : ∀ n (t : Time T), (s (n + 1)).val ≤ t.val → t.val ≤ (s n).val →
      m t = onRoad (r n) (v * min (t.val - (s (n + 1)).val) ((s n).val - t.val)))
    {g : ℝ} (hg : g ≤ roadLength k) (hspan : (s 0).val - A.val ≤ g)
    (hgap : Gap k g (w A)) :
    ∀ t : Time T, A.val ≤ t.val → t.val ≤ (s 0).val → w t ≠ .left := by
  classical
  intro t hat htb ht
  have hL (n : ℕ) : m (s n) = .left := by
    rw [hpath n (s n) (hs n).le le_rfl]
    apply onRoad_of_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos hv ((min_le_right _ _).trans (sub_nonpos.mpr le_rfl))
  obtain ⟨c, hac, hct, hc, hfirst⟩ := first_visit_to
    (continuous_of_speedAtMost (by norm_num) hw) A t .left ⟨t, hat, le_rfl, ht⟩
  have hAc : A.val < c.val := lt_of_le_of_ne hac (fun e => by
    have he : A = c := Subtype.ext e
    exact hsafe A (((congrArg w he).trans hc).trans hA.symm))
  have hex : ∃ n, (s (n + 1)).val < c.val := by
    obtain ⟨i, hi⟩ := htend c hAc
    exact ⟨i, (hs i).trans hi⟩
  let n := Nat.find hex
  have hsc : (s (n + 1)).val < c.val := Nat.find_spec hex
  have hcs : c.val < (s n).val := by
    have hle : c.val ≤ (s n).val := by
      by_cases hn : n = 0
      · rw [hn]; exact hct.trans htb
      have hprev : n - 1 < Nat.find hex := by change n - 1 < n; omega
      have hh : ¬ (s (n - 1 + 1)).val < c.val := Nat.find_min hex hprev
      rw [Nat.sub_add_cancel (by omega)] at hh
      exact le_of_not_gt hh
    exact lt_of_le_of_ne hle (fun e => hsafe c
      (hc.trans (((congrArg m (Subtype.ext e : c = s n)).trans (hL n)).symm)))
  refine blocked_during_trip hm hv hw (s (n + 1)) c (s n) hsc.le hcs.le _ (sub_lt_sub_right hcs _) (hshort n)
    (r n) (hL (n + 1)) ?_ hsafe (fun u hu => hfirst u ((ha _).le.trans hu)) ?_ hc
  · intro u h₁ h₂
    refine ⟨_, ⟨mul_nonneg hv (le_min (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)), ?_⟩,
      hpath n u h₁ h₂⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hv) (hdepth n)
    linarith only [min_le_left (u.val - (s (n + 1)).val) ((s n).val - u.val),
      min_le_right (u.val - (s (n + 1)).val) ((s n).val - u.val)]
  · intro j hj
    rcases hroads n j hj with rfl | rfl
    · have hmono : Antitone (fun i => (s i).val) := antitone_nat_of_succ_le (fun i => (hs i).le)
      have hle : (s n).val ≤ (s 0).val := hmono (Nat.zero_le n)
      exact (gap_during_absence hw (ha _).le hg hgap
        (fun u hu hu' => hfirst u hu (hu'.trans_lt hsc))).weaken (by linarith only [hle, hspan])
    · rw [← hrec n]
      exact trip_end_gap hv hw hsafe _ _ _ (hs (n + 1)).le (hshort _) (hdepth _) (hpath _)

private theorem exists_growing_phase {T v : ℝ} (hv : 3 < v)
    (A B : Time T) (hAB : A.val < B.val)
    (r : ℕ → Road) (k : Road)
    (hroads : ∀ n j, j ≠ r n → j = k ∨ j = r (n + 1))
    (d : ℝ) (hd : d = (B.val - A.val) * (1 - 2 / (v - 1)))
    (hd₁ : d ≤ 1)
    (hpeak : ∀ n : ℕ, v * ((d * (2 / (v - 1)) ^ n) / 2) ≤ roadLength (r n)) :
    ∃ z : Time T → Point, speedAtMost v z ∧ z A = .left ∧ z B = .left ∧
      ∀ (m w : Time T → Point), speedAtMost v m → speedAtMost 1 w →
      (∀ t, w t ≠ m t) → (∀ t : Time T, A.val ≤ t.val → t.val ≤ B.val → m t = z t) →
      ∀ g : ℝ, g ≤ roadLength k → B.val - A.val ≤ g → Gap k g (w A) →
      (∀ t : Time T, A.val ≤ t.val → t.val ≤ B.val → w t ≠ .left) ∧
      Gap k (g - (B.val - A.val)) (w B) ∧ Gap (r 0) (v * (d / 2) - d / 2) (w B) := by
  have hv₀ : 0 ≤ v := by linarith
  have hv₁ : 0 < v - 1 := by linarith
  let q := 2 / (v - 1)
  have hq : 0 < q := div_pos (by norm_num) hv₁
  have hq₁ : q < 1 := (div_lt_iff₀ hv₁).mpr (by linarith)
  have hd₀ : 0 < d := by rw [hd]; exact mul_pos (sub_pos.mpr hAB) (sub_pos.mpr hq₁)
  let u (n : ℕ) := A.val + (B.val - A.val) * q ^ n
  have huA (n : ℕ) : A.val < u n := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hAB) (pow_pos hq _))
  have huB (n : ℕ) : u n ≤ B.val := by
    have hp : (B.val - A.val) * q ^ n ≤ B.val - A.val :=
      mul_le_of_le_one_right (sub_nonneg.mpr hAB.le) (pow_le_one₀ hq.le hq₁.le)
    dsimp only [u]
    linarith only [hp]
  let s (n : ℕ) : Time T := ⟨u n, A.property.1.trans (huA n).le, (huB n).trans B.property.2⟩
  have hs₀ : s 0 = B := by apply Subtype.ext; simp [s, u]
  have hdiff (n : ℕ) : (s n).val - (s (n + 1)).val = d * q ^ n := by
    dsimp only [s, u]
    rw [pow_succ, hd]
    dsimp only [q]
    ring
  have hs (n : ℕ) : (s (n + 1)).val < (s n).val :=
    sub_pos.mp (by rw [hdiff]; exact mul_pos hd₀ (pow_pos hq n))
  have hmono : Antitone (fun i => (s i).val) := antitone_nat_of_succ_le (fun i => (hs i).le)
  obtain ⟨p, hp, hppath, hpnone⟩ := exists_roundTrip_schedule (T := T) hv₀ r
    (fun n => T - (s n).val) (fun n => T - (s (n + 1)).val)
    (fun n => sub_lt_sub_left (hs n) _)
    (fun i j h => sub_le_sub_left (hmono (show i + 1 ≤ j from h)) _)
    (fun n => sub_nonneg.mpr (s n).property.2)
    (fun n => sub_le_self _ (s (n + 1)).property.1)
  let z (t : Time T) := p (reverseTime t)
  have hz : speedAtMost v z := speedAtMost_reverseTime hp
  have hzA : z A = .left := by
    apply hpnone
    intro n h
    exact (not_lt_of_ge (sub_le_sub_left (huA (n + 1)).le T)) h.2
  have hzB : z B = .left := by
    apply hpnone
    intro n h
    exact (not_lt_of_ge (sub_le_sub_left (huB n) T)) h.1
  refine ⟨z, hz, hzA, hzB, ?_⟩
  intro m w hm hw hsafe he g hg hspan hgap
  have hpath (n : ℕ) (t : Time T) (h₁ : (s (n + 1)).val ≤ t.val) (h₂ : t.val ≤ (s n).val) :
      m t = onRoad (r n) (v * min (t.val - (s (n + 1)).val) ((s n).val - t.val)) := by
    rw [he t ((huA _).le.trans h₁) (h₂.trans (huB _))]
    unfold z
    rw [hppath n (reverseTime t) (sub_le_sub_left h₂ T) (sub_le_sub_left h₁ T)]
    dsimp only [reverseTime]
    rw [show T - t.val - (T - (s n).val) = (s n).val - t.val by ring,
        show T - (s (n + 1)).val - (T - t.val) = t.val - (s (n + 1)).val by ring, min_comm]
  have hshort (n : ℕ) : (s n).val - (s (n + 1)).val ≤ 1 := by
    rw [hdiff]
    exact (mul_le_of_le_one_right hd₀.le (pow_le_one₀ hq.le hq₁.le)).trans hd₁
  have hdepth (n : ℕ) : v * (((s n).val - (s (n + 1)).val) / 2) ≤ roadLength (r n) := by
    rw [hdiff]
    exact hpeak n
  have hlim : Filter.Tendsto u Filter.atTop (nhds A.val) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁
    simpa only [u, mul_zero, add_zero] using (tendsto_const_nhds (x := A.val)).add
      ((tendsto_const_nhds (x := B.val - A.val)).mul hpow)
  have hblock := growing_trips_protect_left hm hv₀ hw hsafe A s r k hroads
    ((he A le_rfl hAB.le).trans hzA) huA hs
    (fun t ht => (hlim.eventually_lt_const ht).exists) hshort hdepth
    (fun n => by
      rw [show n + 2 = n + 1 + 1 by rfl, hdiff (n + 1), hdiff n, pow_succ]
      dsimp only [q]
      field_simp [hv₁.ne']
      <;> ring)
    hpath hg (by rw [hs₀]; exact hspan) hgap
  rw [hs₀] at hblock
  refine ⟨hblock, gap_during_absence hw hAB.le hg hgap hblock, ?_⟩
  have hlast := trip_end_gap hv₀ hw hsafe _ _ _ (hs 0).le (hshort 0) (hdepth 0) (hpath 0)
  rwa [hdiff, pow_zero, mul_one, hs₀] at hlast

private theorem exists_protected_crossing (v : ℝ) (hv : 4 < v) (S E : Road)
    (hSE : S = .upper ∧ E = .lower ∨ S = .lower ∧ E = .upper) :
    ∃ T : ℝ, ∃ hT : 0 < T, ∃ m : Time T → Point, speedAtMost v m ∧
      T = 3 / v + (2 / v) / (1 - 2 / (v - 1)) + 3 / v ∧
      let b : Time T := ⟨T, hT.le, le_rfl⟩
      m ⟨0, le_rfl, hT.le⟩ = .right ∧ m b = .right ∧
      ¬ weedReaches m b .left ∧
      (∀ x : Set.Ioo 0 (roadLength E), ¬ weedReaches m b (.interior E x)) ∧
      (∀ (w : Time T → Point), speedAtMost 1 w → (∀ t, w t ≠ m t) →
        Gap S (3 - T) (w b) ∧ Gap .middle (1 - 4 / v) (w b)) := by
  have hS : roadLength S = 3 := by rcases hSE with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hE : roadLength E = 3 := by rcases hSE with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hcases (j : Road) : j = S ∨ j = .middle ∨ j = E := by
    rcases hSE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases j <;> simp
  have hv₀ : 0 < v := by linarith
  have hv₁ : 0 < v - 1 := by linarith
  let q := 2 / (v - 1)
  let u := 3 / v
  let d := 2 / v
  let σ := d / (1 - q)
  let η := 1 - d / 2
  have hq : 0 < q := div_pos (by norm_num) hv₁
  have hq₁ : q < 2 / 3 := (div_lt_iff₀ hv₁).mpr (by linarith)
  have hq₂ : 0 < 1 - q := by linarith
  have hu : 0 < u := div_pos (by norm_num) hv₀
  have hd : 0 < d := div_pos (by norm_num) hv₀
  have hd₁ : d < 1 / 2 := (div_lt_iff₀ hv₀).mpr (by linarith)
  have hσ : 0 < σ := div_pos hd hq₂
  have hσ' : σ ≤ 3 * d := (div_le_iff₀ hq₂).mpr (by nlinarith only [mul_pos hd (sub_pos.mpr hq₁)])
  have hud : u = 3 * d / 2 := by dsimp [u, d]; ring
  have hη : u < η := by dsimp [η]; linarith
  have hη₁ : η ≤ 1 := by dsimp [η]; linarith
  have hbudget : σ + η ≤ 3 - u := by dsimp [η]; linarith
  have hvu : v * u = 3 := by dsimp [u]; field_simp
  have hvd : v * (d / 2) = 1 := by dsimp [d]; field_simp
  let T := u + σ + u
  have hT : 0 < T := by dsimp [T]; linarith
  let O : Time T := ⟨0, le_rfl, hT.le⟩
  let A : Time T := ⟨u, hu.le, by dsimp [T]; linarith⟩
  let B : Time T := ⟨u + σ, by linarith, by dsimp [T]; linarith⟩
  let b : Time T := ⟨T, hT.le, le_rfl⟩
  have hOA : O.val < A.val := hu
  have hAB : A.val < B.val := by change u < u + σ; linarith
  have hBb : B.val < b.val := by change u + σ < u + σ + u; linarith
  have h₁ : A.val - O.val = u := by change u - 0 = u; ring
  have h₂ : B.val - A.val = σ := by change u + σ - u = σ; ring
  have h₃ : b.val - B.val = u := by change u + σ + u - (u + σ) = u; ring
  let r (n : ℕ) : Road := if n % 2 = 0 then .middle else E
  have hroads (n : ℕ) (j : Road) (hj : j ≠ r n) : j = S ∨ j = r (n + 1) := by
    by_cases hn : n % 2 = 0
    · have hn' : (n + 1) % 2 ≠ 0 := by omega
      rcases hcases j with h | h | h <;> simp [h, r, hn, hn'] at hj ⊢
    · have hn' : (n + 1) % 2 = 0 := by omega
      rcases hcases j with h | h | h <;> simp [h, r, hn, hn'] at hj ⊢
  have hpeak (n : ℕ) : v * ((d * q ^ n) / 2) ≤ roadLength (r n) := by
    have hdn : d * q ^ n ≤ d := mul_le_of_le_one_right hd.le (pow_le_one₀ hq.le (by linarith))
    have hlen : 1 ≤ roadLength (r n) := by
      dsimp only [r]
      split
      · exact le_rfl
      · rw [hE]; norm_num
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdn (by norm_num : (0:ℝ) ≤ 2))
      hv₀.le).trans (hvd.trans_le hlen)
  obtain ⟨z, hz, hzA, hzB, hphase⟩ := exists_growing_phase (show 3 < v by linarith)
    A B hAB r S hroads d (by rw [h₂]; exact (div_mul_cancel₀ d hq₂.ne').symm)
    (by linarith) hpeak
  let f (t : Time T) := onRoad S (v * (A.val - t.val))
  let g (t : Time T) := onRoad E (v * (t.val - B.val))
  have hf : speedAtMost v f := by
    convert speedAtMost_linear_road (T := T) S (v * A.val) (-v) using 1
    · rw [abs_neg, abs_of_pos hv₀]
    · funext t
      dsimp only [f]
      congr 1
      ring
  have hg : speedAtMost v g := by
    convert speedAtMost_linear_road (T := T) E (-(v * B.val)) v using 1
    · rw [abs_of_pos hv₀]
    · funext t
      dsimp only [g]
      congr 1
      ring
  have hfA : f A = .left := onRoad_of_nonpos _ (by simp)
  have hgB : g B = .left := onRoad_of_nonpos _ (by simp)
  let p (t : Time T) := if t.val ≤ A.val then f t else z t
  have hp : speedAtMost v p := speedAtMost_glue A hf hz (hfA.trans hzA.symm)
  have hpB : p B = .left := (if_neg hAB.not_ge : p B = z B).trans hzB
  let m (t : Time T) := if t.val ≤ B.val then p t else g t
  have hm : speedAtMost v m := speedAtMost_glue B hp hg (hpB.trans hgB.symm)
  have hmB : m B = .left := (if_pos le_rfl : m B = p B).trans hpB
  have hmb : m b = .right := by
    rw [show m b = g b from if_neg hBb.not_ge]
    exact onRoad_of_length_le E (by rw [h₃, hvu, hE])
  have hmf (t : Time T) (_ : O.val ≤ t.val) (ht : t.val ≤ A.val) : m t = f t := by
    simp only [m, p, if_pos (ht.trans hAB.le), if_pos ht]
  have hmO : m O = .right := by
    rw [hmf O le_rfl hOA.le]
    exact onRoad_of_length_le S (by rw [h₁, hvu, hS])
  have hmz (t : Time T) (ha : A.val ≤ t.val) (hb : t.val ≤ B.val) : m t = z t := by
    rw [show m t = p t from if_pos hb]
    rcases ha.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · have he : A = t := Subtype.ext h
      subst t
      exact (if_pos le_rfl : p A = f A).trans (hfA.trans hzA.symm)
  have hmg (t : Time T) (ht : B.val ≤ t.val) (htb : t.val ≤ b.val) :
      ∃ x ∈ Set.Icc 0 (roadLength E), m t = onRoad E x := by
    refine ⟨v * (t.val - B.val), ⟨mul_nonneg hv₀.le (sub_nonneg.mpr ht), ?_⟩, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (show t.val - B.val ≤ u by linarith only [htb, h₃])
        hv₀.le).trans (hvu.trans hE.symm).le
    · rcases ht.lt_or_eq with h | h
      · exact if_neg h.not_ge
      · have he : B = t := Subtype.ext h
        subst t
        exact hmB.trans hgB.symm
  have hsupport (w : Time T → Point) (hw : speedAtMost 1 w) (hsafe : ∀ t, w t ≠ m t) :
      (∀ t : Time T, B.val ≤ t.val → t.val ≤ b.val → w t ≠ .left) ∧
      Gap S (3 - T) (w b) ∧ Gap .middle (1 - 4 / v) (w b) := by
    have hseed : Gap S (3 - u) (w A) := by
      intro x hx
      have hh := return_sweep_gap hw S O A hOA.le hv₀.le
        (by rw [h₁]; linarith) (by rw [h₁, hvu, hS])
        (m := m) hmf (fun t _ _ => hsafe t) x hx
      rwa [h₁, hvu] at hh
    obtain ⟨_, hU, hM⟩ := hphase m w hm hw hsafe hmz (3 - u)
      (by rw [hS]; linarith) (by rw [h₂]; linarith) hseed
    rw [h₂] at hU
    rw [hvd] at hM
    have hgap (j : Road) (hj : j ≠ E) : Gap j η (w B) := by
      rcases hcases j with h | h | h
      · rw [h]; exact hU.weaken (by linarith only [hbudget])
      · rw [h]; exact hM
      · exact (hj h).elim
    have hL (t : Time T) (ht : B.val ≤ t.val) (htb : t.val ≤ b.val) : w t ≠ .left := by
      intro ht'
      obtain ⟨c, hBc, hct, hc, hfirst⟩ := first_visit_to
        (continuous_of_speedAtMost (by norm_num) hw) B t .left ⟨t, ht, le_rfl, ht'⟩
      exact blocked_during_trip hm hv₀.le hw B c b hBc (hct.trans htb) η
        (by linarith only [hct, htb, h₃, hη]) hη₁ E hmB hmg hsafe hfirst hgap hc
    refine ⟨hL, ?_, ?_⟩
    · have hgu : 3 - u - σ ≤ roadLength S := by rw [hS]; linarith
      have hh := gap_during_absence hw hBb.le hgu hU hL
      rw [h₃] at hh
      exact hh.weaken (by dsimp [T]; linarith)
    · have hh := gap_during_absence hw hBb.le (r := .middle) hη₁ hM hL
      rw [h₃] at hh
      exact hh.weaken (by dsimp [η, u, d]; exact le_of_eq (by ring))
  refine ⟨T, hT, m, hm, rfl, hmO, hmb, ?_, ?_, fun w hw hs => (hsupport w hw hs).2⟩
  · rintro ⟨w, hw, hx, hs⟩
    exact (hsupport w hw (fun t => hs t t.property.2)).1 b hBb.le le_rfl hx
  · rintro x ⟨w, hw, hx, hs⟩
    have hsafe (t : Time T) : w t ≠ m t := hs t t.property.2
    obtain ⟨c, hBc, hcb, hc, _⟩ := weed_after_crossing_follows_from_left hm hv₀.le hw E
      B b hBb.le hmB hmb hmg (fun t _ _ => hsafe t) x hx
    exact (hsupport w hw hsafe).1 c hBc.le hcb hc

private theorem append_with_support {T U v : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hv : 0 ≤ v) {p : Time T → Point} {q : Time U → Point}
    (hp : speedAtMost v p) (hq : speedAtMost v q)
    (he : p ⟨T, hT.le, le_rfl⟩ = q ⟨0, le_rfl, hU.le⟩) :
    ∃ m : Time (T + U) → Point, speedAtMost v m ∧
      m ⟨T + U, (add_pos hT hU).le, le_rfl⟩ = q ⟨U, hU.le, le_rfl⟩ ∧
      ∀ x, weedReaches m ⟨T + U, (add_pos hT hU).le, le_rfl⟩ x →
        ∃ w : Time U → Point, speedAtMost 1 w ∧ (∀ t, w t ≠ q t) ∧
        weedReaches p ⟨T, hT.le, le_rfl⟩ (w ⟨0, le_rfl, hU.le⟩) ∧ w ⟨U, hU.le, le_rfl⟩ = x := by
  obtain ⟨m, hm, h₁, h₂⟩ := exists_concatenated_schedule hT.le hU.le hv hp hq he
  refine ⟨m, hm, h₂ ⟨U, hU.le, le_rfl⟩, ?_⟩
  rintro x ⟨w, hw, hx, hs⟩
  let a (t : Time T) : Time (T + U) := ⟨t.val, t.property.1, by linarith [t.property.2]⟩
  let b (t : Time U) : Time (T + U) :=
    ⟨T + t.val, add_nonneg hT.le t.property.1, add_le_add_right t.property.2 T⟩
  refine ⟨fun t => w (b t), ?_, ?_, ⟨fun t => w (a t), fun s t => hw (a s) (a t), ?_, ?_⟩, hx⟩
  · intro s t
    have hh := hw (b s) (b t)
    dsimp only [b] at hh
    rwa [add_sub_add_left_eq_sub] at hh
  · intro t
    rw [← h₂ t]
    exact hs (b t) (b t).property.2
  · apply congrArg w
    exact Subtype.ext (add_zero T).symm
  · intro t _
    rw [← h₁ t]
    exact hs (a t) (a t).property.2

private theorem clear_by_joining {T U v : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hv : 0 ≤ v) {p : Time T → Point} {q : Time U → Point}
    (hp : speedAtMost v p) (hq : speedAtMost v q)
    (he : p ⟨T, hT.le, le_rfl⟩ = q ⟨U, hU.le, le_rfl⟩)
    (hdisj : ∀ x, weedReaches p ⟨T, hT.le, le_rfl⟩ x →
      weedReaches q ⟨U, hU.le, le_rfl⟩ x → False) : canClear v := by
  have e₀ : reverseTime (⟨0, le_rfl, hU.le⟩ : Time U) = ⟨U, hU.le, le_rfl⟩ :=
    Subtype.ext (sub_zero U)
  obtain ⟨m, hm, _, hs⟩ := append_with_support hT hU hv hp (speedAtMost_reverseTime hq)
    (he.trans (congrArg q e₀.symm))
  refine ⟨hv, T + U, add_pos hT hU, m, hm, ?_⟩
  intro w hw
  by_contra! hn
  obtain ⟨z, hz, hsafe, hstart, _⟩ := hs _ ⟨w, hw, rfl, fun t _ => hn t⟩
  refine hdisj _ hstart ⟨_, speedAtMost_reverseTime hz, ?_, ?_⟩
  · exact congrArg z (Subtype.ext (sub_self U))
  · intro t _
    simpa only [reverseTime_reverseTime] using hsafe (reverseTime t)

private theorem clear_from_opposite_gaps {T U v A D : ℝ} (hv : 1 < v)
    (hT : 0 < T) (hU : 0 < U) {p : Time T → Point} {q : Time U → Point}
    (hp : speedAtMost v p) (hq : speedAtMost v q)
    (hpL : p ⟨T, hT.le, le_rfl⟩ = .left) (hqL : q ⟨U, hU.le, le_rfl⟩ = .left)
    (hpG : ∀ x, weedReaches p ⟨T, hT.le, le_rfl⟩ x → Gap .upper A x ∧ Gap .lower D x)
    (hqG : ∀ x, weedReaches q ⟨U, hU.le, le_rfl⟩ x → Gap .upper D x ∧ Gap .lower A x)
    (hA : A ≤ 3) (hD : D ≤ 3) (ha : 1 / v < A) (hd : 1 / v < D)
    (hAD : 3 + 1 / v < A + D) : canClear v := by
  have hv₀ : 0 < v := by linarith
  let u := 1 / v
  have hu : 0 < u := div_pos (by norm_num) hv₀
  have hu₁ : u < 1 := (div_lt_iff₀ hv₀).mpr (by linarith)
  let a : Time u := ⟨0, le_rfl, hu.le⟩
  let b : Time u := ⟨u, hu.le, le_rfl⟩
  have hab : a.val ≤ b.val := hu.le
  let f (t : Time u) := onRoad .middle (v * t.val)
  have hf : speedAtMost v f := by
    simpa only [f, zero_add, abs_of_pos hv₀] using speedAtMost_linear_road (T := u) .middle 0 v
  have hfa : f a = .left := onRoad_of_nonpos _ (by simp [a])
  have hvu : v * u = 1 := by dsimp [u]; field_simp
  have hfb : f b = .right := onRoad_of_length_le _ hvu.ge
  have hpath (t : Time u) (_ : a.val ≤ t.val) (_ : t.val ≤ b.val) :
      ∃ x ∈ Set.Icc 0 (roadLength .middle), f t = onRoad .middle x :=
    ⟨_, ⟨mul_nonneg hv₀.le t.property.1,
      (mul_le_mul_of_nonneg_left t.property.2 hv₀.le).trans hvu.le⟩, rfl⟩
  obtain ⟨m, hm, he, hs⟩ := append_with_support hT hu hv₀.le hp hf (hpL.trans hfa.symm)
  refine clear_by_joining (add_pos hT hu) hU hv₀.le hm (speedAtMost_reversePoint hq) ?_ ?_
  · rw [he, hqL]
    exact hfb
  intro x hx hx'
  obtain ⟨w, hw, hsafe, hstart, hwb⟩ := hs x hx
  change w b = x at hwb
  obtain ⟨h₁, h₂⟩ := hpG (w a) hstart
  have hq' : weedReaches q ⟨U, hU.le, le_rfl⟩ (reversePoint x) := by
    simpa only [reversePoint_reversePoint] using weedReaches_reversePoint hx'
  obtain ⟨h₃, h₄⟩ := hqG _ hq'
  have hL (t : Time u) (hat : a.val ≤ t.val) (htb : t.val ≤ b.val) : w t ≠ .left := by
    intro ht
    obtain ⟨c, hac, hct, hc, hfirst⟩ := first_visit_to
      (continuous_of_speedAtMost (by norm_num) hw) a t .left ⟨t, hat, le_rfl, ht⟩
    have hle : c.val - a.val ≤ 1 / v := by
      change c.val - 0 ≤ u
      simpa using c.property.2
    refine blocked_during_trip hf hv₀.le hw a c b hac (hct.trans htb) (min 1 (min A D))
      (hle.trans_lt (lt_min hu₁ (lt_min ha hd))) (min_le_left _ _) .middle hfa hpath
      hsafe hfirst ?_ hc
    intro j hj
    cases j with
    | upper => exact h₁.weaken ((min_le_right _ _).trans (min_le_left _ _))
    | lower => exact h₂.weaken ((min_le_right _ _).trans (min_le_right _ _))
    | middle => exact (hj rfl).elim
  cases x with
  | left => exact hL b hab le_rfl hwb
  | right => exact hsafe b (hwb.trans hfb.symm)
  | interior j y =>
    cases j with
    | middle =>
      obtain ⟨c, hac, hcb, hc, _⟩ := weed_after_crossing_follows_from_left hf hv₀.le hw
        .middle a b hab hfa hfb hpath (fun t _ _ => hsafe t) y hwb
      exact hL c hac.le hcb hc
    | upper =>
      have hh := gap_during_absence hw hab (r := .upper) hA h₁ hL y hwb
      have hh' := h₃ _ rfl
      change A - (1 / v - 0) ≤ y.val at hh
      change D ≤ 3 - y.val at hh'
      linarith
    | lower =>
      have hh := gap_during_absence hw hab (r := .lower) hD h₂ hL y hwb
      have hh' := h₄ _ rfl
      change D - (1 / v - 0) ≤ y.val at hh
      change A ≤ 3 - y.val at hh'
      linarith

/- A terminal condition is an upper bound on the support of surviving weeds.
   We append a segment by checking it for every weed satisfying the old bound. -/

private noncomputable def pace : ℝ := 847 / 200

private theorem pace_pos : 0 < pace := by norm_num [pace]

private def Outer (r s : Road) : Prop :=
  r = .upper ∧ s = .lower ∨ r = .lower ∧ s = .upper

private theorem Outer.swap {r s : Road} (h : Outer r s) : Outer s r := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

private theorem Outer.len {r s : Road} (h : Outer r s) : roadLength r = 3 := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

private theorem Outer.casesRoad {r s : Road} (h : Outer r s) (j : Road) :
    j = r ∨ j = s ∨ j = .middle := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases j <;> simp

private def Achieve (J : Point) (P : Point → Prop) : Prop :=
  ∃ T : ℝ, ∃ hT : 0 < T, ∃ m : Time T → Point, speedAtMost pace m ∧
    m ⟨T, hT.le, le_rfl⟩ = J ∧
    ∀ x, weedReaches m ⟨T, hT.le, le_rfl⟩ x → P x

private theorem Achieve.reflect {P : Point → Prop} (h : Achieve .right P) :
    Achieve .left (fun x => P (reversePoint x)) := by
  obtain ⟨T,hT,m,hm,he,hp⟩ := h
  refine ⟨T,hT,_,speedAtMost_reversePoint hm,by rw [he]; rfl,?_⟩
  intro x hx
  apply hp
  simpa only [reversePoint_reversePoint] using weedReaches_reversePoint hx

private theorem Achieve.extend {J : Point} {P Q : Point → Prop} (h : Achieve .left P)
    {T : ℝ} (hT : 0 < T) {m : Time T → Point} (hm : speedAtMost pace m)
    (ha : m ⟨0, le_rfl, hT.le⟩ = .left) (hb : m ⟨T, hT.le, le_rfl⟩ = J)
    (step : ∀ w : Time T → Point, speedAtMost 1 w → (∀ t, w t ≠ m t) →
      P (w ⟨0, le_rfl, hT.le⟩) → Q (w ⟨T, hT.le, le_rfl⟩)) : Achieve J Q := by
  obtain ⟨U,hU,p,hp,he,hs⟩ := h
  obtain ⟨n,hn,hnB,hsup⟩ := append_with_support hU hT pace_pos.le hp hm (he.trans ha.symm)
  refine ⟨U+T,add_pos hU hT,n,hn,hnB.trans hb,?_⟩
  intro x hx
  obtain ⟨w,hw,hsafe,hstart,rfl⟩ := hsup x hx
  exact step w hw hsafe (hs _ hstart)

private theorem distance_from_gaps {r s : Road} (hrs : Outer r s)
    {x : Point} {d : ℝ} (hd : d ≤ 1) (hn : x ≠ .left)
    (hr : Gap r d x) (hs : Gap s d x) (hm : Gap .middle d x) :
    d ≤ roadDistance .left x := by
  cases x with
  | left => exact (hn rfl).elim
  | right => rwa [roadDistance_left_right]
  | interior j y =>
    rw [roadDistance_left_interior]
    refine le_min ?_ (by linarith only [hd,y.property.2])
    rcases hrs.casesRoad j with h | h | h
    · subst j; exact hr y rfl
    · subst j; exact hs y rfl
    · subst j; exact hm y rfl

private theorem delay_of_distance {T : ℝ} {w : Time T → Point} (hw : speedAtMost 1 w)
    {a b : Time T} (hab : a.val ≤ b.val) {d : ℝ} {J : Point}
    (hd : d ≤ roadDistance J (w a)) (he : w b = J) : d ≤ b.val - a.val := by
  have hh := hw b a
  rw [he, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  exact hd.trans hh

private theorem gap_of_delay {T : ℝ} {w : Time T → Point} (hw : speedAtMost 1 w)
    {a b : Time T} (hab : a.val ≤ b.val) {d : ℝ}
    (hd : b.val - a.val < d) (h : d ≤ roadDistance .left (w a))
    {r : Road} {g : ℝ} (hg : g ≤ roadLength r) (hgap : Gap r g (w a)) :
    Gap r (g - (b.val - a.val)) (w b) := by
  apply gap_during_absence hw hab hg hgap
  intro t hat htb he
  have hh := delay_of_distance hw hat h he
  linarith only [hh,hd,htb]


private structure Free (r s : Road) (A B C : ℝ) (x : Point) : Prop where
  away : x ≠ .left
  first : Gap r A x
  second : Gap s B x
  middle : Gap .middle C x

private theorem Free.distance {r s : Road} {A B C d : ℝ} {x : Point}
    (h : Free r s A B C x) (hrs : Outer r s) (hA : d ≤ A) (hB : d ≤ B)
    (hC : d ≤ C) (hd : d ≤ 1) : d ≤ roadDistance .left x :=
  distance_from_gaps hrs hd h.away (h.first.weaken hA) (h.second.weaken hB)
    (h.middle.weaken hC)

private theorem Free.travel {r s : Road} {A B C D E F u : ℝ}
    (hrs : Outer r s) {T : ℝ} {a b : Time T} {w : Time T → Point}
    (h : Free r s A B C (w a)) (hw : speedAtMost 1 w)
    (hab : a.val ≤ b.val) (ht : b.val - a.val = u)
    (hA : A ≤ 3) (hB : B ≤ 3) (hC : C ≤ 1)
    (huA : u < A) (huB : u < B) (huC : u < C)
    (hD : D ≤ A - u) (hE : E ≤ B - u) (hF : F ≤ C - u) :
    Free r s D E F (w b) := by
  have hd := h.distance hrs (min_le_left A (min B C))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    (((min_le_right _ _).trans (min_le_right _ _)).trans hC)
  have hlt : b.val - a.val < min A (min B C) := ht.trans_lt (lt_min huA (lt_min huB huC))
  refine ⟨fun he => hlt.not_ge (delay_of_distance hw hab hd he), ?_, ?_, ?_⟩
  · exact (gap_of_delay hw hab hlt hd (hA.trans_eq hrs.len.symm) h.first).weaken
      (by rw [ht]; exact hD)
  · exact (gap_of_delay hw hab hlt hd (hB.trans_eq hrs.swap.len.symm) h.second).weaken
      (by rw [ht]; exact hE)
  · exact (gap_of_delay hw hab hlt hd (r := .middle) hC h.middle).weaken
      (by rw [ht]; exact hF)

private theorem gap_full_reverse {r : Road} {x : Point} (h : Gap r (roadLength r) x) :
    Gap r (roadLength r) (reversePoint x) := by
  intro y he
  have hh := congrArg reversePoint he
  rw [reversePoint_reversePoint] at hh
  have hi := h _ hh
  exact (not_lt_of_ge hi (sub_lt_self _ y.property.1)).elim

/- An empty road can only acquire weeds from its far end while
   the near junction is protected. Include the delay at that far end. -/
private theorem delayed_empty_road {T : ℝ} {a b : Time T} {w : Time T → Point}
    (hw : speedAtMost 1 w) (hab : a.val ≤ b.val) {r : Road} {d : ℝ}
    (hgap : Gap r (roadLength r) (w a))
    (hd : d ≤ roadDistance .left (reversePoint (w a)))
    (hL : ∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val → w t ≠ .left) :
    Gap r (roadLength r + d - (b.val - a.val)) (w b) := by
  intro x hx
  obtain ⟨c,hac,hcb,hc,hroad⟩ := road_trace_ending_interior
    (continuous_of_speedAtMost (by norm_num) hw) a b hab r x hx
  have hR : w c = .right := by
    rcases hc with he | he | he
    · subst c
      obtain ⟨y,hy,hya⟩ := hroad a le_rfl hab
      rcases hy.1.lt_or_eq with h₀ | h₀
      · rcases hy.2.lt_or_eq with hl | hl
        · let z : Set.Ioo 0 (roadLength r) := ⟨y,h₀,hl⟩
          exact (hl.not_ge (hgap z (hya.trans (onRoad_interior r z)))).elim
        · exact hya.trans (onRoad_of_length_le r hl.ge)
      · exact (hL a le_rfl hab (hya.trans (onRoad_of_nonpos r h₀.ge))).elim
    · exact (hL c hac hcb he).elim
    · exact he
  have hh := delay_of_distance (speedAtMost_reversePoint hw) hac hd (by rw [hR]; rfl)
  have hs := intrinsic_roadSpeed hw (by norm_num) r c b hcb hroad
  rw [hx,hR,roadCoord,roadCoord,one_mul] at hs
  linarith only [hh, (neg_le_abs _).trans hs]


/- A crossing prevents an approaching weed from using the occupied
   branch. The other two gaps bound the time of the first visit. -/
private theorem Achieve.cross {P Q : Point → Prop} (h : Achieve .left P)
    (j : Road) (u : ℝ) (hu : 0 < u) (hju : pace * u = roadLength j)
    (step : ∀ {T : ℝ} (a b : Time T) (w : Time T → Point),
      a.val ≤ b.val → b.val - a.val = u → speedAtMost 1 w → P (w a) →
      (∀ y : Set.Ioo 0 (roadLength j), w b = .interior j y →
        ∃ c : Time T, a.val < c.val ∧ c.val ≤ b.val ∧ w c = .left ∧ y.val ≤ b.val - c.val) →
      (∀ d : ℝ, d ≤ 1 → (∀ r, r ≠ j → Gap r d (w a)) →
        ∀ c : Time T, a.val ≤ c.val → c.val ≤ b.val → w c = .left → d ≤ c.val - a.val) →
      Q (w b)) : Achieve .right Q := by
  let a : Time u := ⟨0, le_rfl, hu.le⟩
  let b : Time u := ⟨u, hu.le, le_rfl⟩
  let f (t : Time u) := onRoad j (pace * t.val)
  have hf : speedAtMost pace f := by
    simpa only [f,zero_add,abs_of_pos pace_pos] using speedAtMost_linear_road (T := u) j 0 pace
  have ha : f a = .left := onRoad_of_nonpos _ (by simp [a])
  have hb : f b = .right := onRoad_of_length_le _ hju.ge
  have hab : a.val ≤ b.val := hu.le
  have hpath (t : Time u) (_ : a.val ≤ t.val) (_ : t.val ≤ b.val) :
      ∃ x ∈ Set.Icc 0 (roadLength j), f t = onRoad j x :=
    ⟨_,⟨mul_nonneg pace_pos.le t.property.1,
      (mul_le_mul_of_nonneg_left t.property.2 pace_pos.le).trans hju.le⟩,rfl⟩
  apply h.extend hu hf ha hb
  intro w hw hsafe hp
  refine step a b w hab (sub_zero u) hw hp
    (weed_after_crossing_follows_from_left hf pace_pos.le hw j a b hab ha hb hpath
      (fun t _ _ => hsafe t)) ?_
  intro d hd hg t hat htb ht
  obtain ⟨c,hac,hct,hc,hfirst⟩ := first_visit_to
    (continuous_of_speedAtMost (by norm_num) hw) a t .left ⟨t,hat,le_rfl,ht⟩
  by_contra! hlt
  exact blocked_during_trip hf pace_pos.le hw a c b hac (hct.trans htb) d
    ((sub_le_sub_right hct a.val).trans_lt hlt) hd j ha hpath hsafe hfirst hg hc

private def PairGap (r s : Road) (A B : ℝ) (x : Point) : Prop :=
  Gap r A x ∧ Gap s B x

private theorem Achieve.middle {r s : Road} (hrs : Outer r s) {A B : ℝ}
    (h : Achieve .left (PairGap r s A B))
    (hA : A ≤ 3) (hB : B ≤ 3) (ha : 1 / pace < A) (hb : 1 / pace < B) :
    Achieve .right (Free r s (A - 1 / pace) (B - 1 / pace) 1) := by
  apply h.cross .middle (1 / pace) (by norm_num [pace]) (by norm_num [pace,roadLength])
  intro T a b w hab ht hw hp hf hblock
  have hgap (j : Road) (hj : j ≠ .middle) : Gap j (min 1 (min A B)) (w a) := by
    rcases hrs.casesRoad j with h | h | h
    · subst j; exact hp.1.weaken ((min_le_right _ _).trans (min_le_left _ _))
    · subst j; exact hp.2.weaken ((min_le_right _ _).trans (min_le_right _ _))
    · exact (hj h).elim
  have hL (t : Time T) (hat : a.val ≤ t.val) (htb : t.val ≤ b.val) : w t ≠ .left := by
    intro he
    have hl := hblock _ (min_le_left _ _) hgap t hat htb he
    have hu : 1 / pace < 1 := by norm_num [pace]
    exact (lt_min hu (lt_min ha hb)).not_ge
      ((hl.trans (sub_le_sub_right htb _)).trans_eq ht)
  refine ⟨hL b hab le_rfl,?_,?_,?_⟩
  · rw [← ht]
    exact gap_during_absence hw hab (hA.trans_eq hrs.len.symm) hp.1 hL
  · rw [← ht]
    exact gap_during_absence hw hab (hB.trans_eq hrs.swap.len.symm) hp.2 hL
  · intro y hy
    obtain ⟨c,hac,hcb,hc,_⟩ := hf y hy
    exact (hL c hac.le hcb hc).elim


/- Increasing alternating trips on s and the middle road protect r.
   Their total duration u determines the last gap on s. -/
private theorem Achieve.grow {r s : Road} (hrs : Outer r s)
    {P Q : Point → Prop} (h : Achieve .left P)
    (u g : ℝ) (hu : 0 < u) (hu' : u ≤ 1531 / 1000) (hg : g ≤ 3) (hug : u ≤ g)
    (hseed : ∀ x, P x → Gap r g x)
    (step : ∀ {T : ℝ} (a b : Time T) (w : Time T → Point),
      a.val ≤ b.val → b.val - a.val = u → speedAtMost 1 w → P (w a) →
      (∀ t : Time T, a.val ≤ t.val → t.val ≤ b.val → w t ≠ .left) →
      Gap r (g - u) (w b) → Gap s (247 / 400 * u) (w b) → Q (w b)) :
    Achieve .left Q := by
  let a : Time u := ⟨0,le_rfl,hu.le⟩
  let b : Time u := ⟨u,hu.le,le_rfl⟩
  have hab : a.val < b.val := hu
  have ht : b.val - a.val = u := sub_zero u
  let f (n : ℕ) : Road := if n % 2 = 0 then s else .middle
  have hroads (n : ℕ) (j : Road) (hj : j ≠ f n) : j = r ∨ j = f (n+1) := by
    by_cases hn : n % 2 = 0
    · have hn' : (n+1) % 2 ≠ 0 := by omega
      rcases hrs.casesRoad j with he | he | he <;> simp [he,f,hn,hn'] at hj ⊢
    · have hn' : (n+1) % 2 = 0 := by omega
      rcases hrs.casesRoad j with he | he | he <;> simp [he,f,hn,hn'] at hj ⊢
  let d := u * (1 - 2 / (pace - 1))
  have hd : 0 < d := mul_pos hu (by norm_num [pace])
  have hd' : d ≤ 3 / 5 := by
    dsimp [d,pace]
    linarith only [hu']
  have hpeak (n : ℕ) : pace * ((d * (2 / (pace - 1)) ^ n) / 2) ≤ roadLength (f n) := by
    cases n with
    | zero =>
      rw [pow_zero,mul_one,show f 0 = s from rfl,hrs.swap.len]
      unfold pace
      linarith only [hd']
    | succ n =>
      have hh : (2 / (pace - 1)) ^ n ≤ 1 :=
        pow_le_one₀ (by norm_num [pace]) (by norm_num [pace])
      have hmul := mul_le_of_le_one_right hd.le hh
      rw [pow_succ,← mul_assoc]
      apply le_trans _ (roadLength_one_le (f (n+1)))
      exact (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hmul.trans hd') (by norm_num [pace]))
          (by norm_num : (0 : ℝ) ≤ 2)) pace_pos.le).trans (by norm_num [pace])
  obtain ⟨z,hz,hza,hzb,hphase⟩ := exists_growing_phase
    (show 3 < pace by norm_num [pace]) a b hab f r hroads d (by rw [ht])
    (by linarith only [hd']) hpeak
  apply h.extend hu hz hza hzb
  intro w hw hs hp
  obtain ⟨hL,h₁,h₂⟩ := hphase z w hz hw hs (fun _ _ _ => rfl) g
    (hg.trans_eq hrs.len.symm) (ht.trans_le hug) (hseed _ hp)
  rw [ht] at h₁
  have he : pace * (d / 2) - d / 2 = 247 / 400 * u := by
    dsimp [d,pace]
    ring
  rw [he] at h₂
  exact step a b w hab.le ht hw hp hL h₁ h₂


private theorem first_pair {r s : Road} (hrs : Outer r s) :
    Achieve .left (PairGap s r (17 / 10) (8 / 10)) := by
  obtain ⟨T,hT,m,hm,_,_,he,_,hroad,_⟩ :=
    exists_protected_crossing pace (by norm_num [pace]) r s hrs
  have h₀ : Achieve .right (Gap s (roadLength s)) := by
    refine ⟨T,hT,m,hm,he,?_⟩
    rintro x hx y rfl
    exact (hroad y hx).elim
  refine Achieve.grow hrs.swap h₀.reflect (13 / 10) 3 (by norm_num) (by norm_num)
    le_rfl (by norm_num) ?_ ?_
  · intro x hx
    rw [← hrs.swap.len]
    simpa only [reversePoint_reversePoint] using gap_full_reverse hx
  · intro T' a b w _ _ _ _ _ h₁ h₂
    exact ⟨h₁.weaken (by norm_num),h₂.weaken (by norm_num)⟩

/- A short trip on r followed by increasing trips on s and the middle
   leaves a gap on each long road while preserving the far junction. -/
private theorem turn_and_grow {r s : Road} (hrs : Outer r s) :
    Achieve .left (fun x => Free s r (1143 / 1000) (243 / 1000) (68 / 100) (reversePoint x) ∧
      PairGap s r (98 / 1000) (98 / 1000) x) := by
  have h₀ := Achieve.middle hrs.swap (first_pair hrs) (by norm_num) (by norm_num)
    (by norm_num [pace]) (by norm_num [pace])
  let u : ℝ := 16 / 100
  have hu : 0 < u := by norm_num [u]
  let a : Time u := ⟨0,le_rfl,hu.le⟩
  let b : Time u := ⟨u,hu.le,le_rfl⟩
  let m (t : Time u) := onRoad r (pace * min (t.val - 0) (u - t.val))
  have hm : speedAtMost pace m := speedAtMost_roundTrip pace_pos.le r 0 u
  have ha : m a = .left := onRoad_of_nonpos _ (by norm_num [a,u,pace])
  have hb : m b = .left := onRoad_of_nonpos _ (by norm_num [b,u,pace])
  have h₁ : Achieve .left (fun x =>
      Free s r (1303 / 1000) (403 / 1000) (84 / 100) (reversePoint x) ∧
      Gap r (258 / 1000) x) := by
    apply h₀.reflect.extend hu hm ha hb
    intro w hw hs hp
    have hg := trip_end_gap pace_pos.le hw hs r a b hu.le
      (by norm_num [a,b,u]) (by rw [hrs.len]; norm_num [a,b,u,pace])
      (fun _ _ _ => rfl)
    constructor
    · exact Free.travel hrs.swap (a := a) (b := b) hp (speedAtMost_reversePoint hw)
        hu.le (sub_zero u) (by norm_num [pace]) (by norm_num [pace]) le_rfl
        (by norm_num [u,pace]) (by norm_num [u,pace]) (by norm_num [u])
        (by norm_num [u,pace]) (by norm_num [u,pace]) (by norm_num [u])
    · exact hg.weaken (by norm_num [a,b,u,pace])
  refine Achieve.grow hrs h₁ u (258 / 1000) hu (by norm_num [u]) (by norm_num)
    (by norm_num [u]) (fun _ h => h.2) ?_
  intro T c d w hcd ht hw hp _ hr hs
  refine ⟨?_,hs.weaken (by norm_num [u]),hr.weaken (by norm_num [u])⟩
  exact Free.travel hrs.swap hp.1 (speedAtMost_reversePoint hw) hcd ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [u]) (by norm_num [u])
    (by norm_num [u]) (by norm_num [u]) (by norm_num [u]) (by norm_num [u])

private theorem gap_after_pass {T : ℝ} {a b : Time T} {j : Road} {w : Time T → Point}
    {d : ℝ}
    (hf : ∀ y : Set.Ioo 0 (roadLength j), w b = .interior j y →
      ∃ c : Time T, a.val < c.val ∧ c.val ≤ b.val ∧ w c = .left ∧ y.val ≤ b.val - c.val)
    (hblock : ∀ c : Time T, a.val ≤ c.val → c.val ≤ b.val → w c = .left →
      d ≤ c.val - a.val) :
    Gap j (roadLength j - (b.val - a.val) + d) (reversePoint (w b)) := by
  intro y hy
  have hh := congrArg reversePoint hy
  rw [reversePoint_reversePoint] at hh
  obtain ⟨c,hac,hcb,hc,hd⟩ := hf _ hh
  change roadLength j - y.val ≤ b.val - c.val at hd
  linarith only [hd,hblock c hac.le hcb hc]


private theorem Achieve.unreflect {P : Point → Prop}
    (h : Achieve .right (fun x => P (reversePoint x))) : Achieve .left P := by
  simpa only [reversePoint_reversePoint] using h.reflect

private theorem delayed_crossing {r s : Road} (hrs : Outer r s) :
    Achieve .left (fun x => Gap s (906 / 1000) x ∧ Gap .middle (8618 / 10000) x) := by
  apply Achieve.unreflect
  apply (turn_and_grow hrs).cross .middle (1 / pace) (by norm_num [pace])
    (by norm_num [pace,roadLength])
  intro T a b w hab ht hw hp hf hblock
  have hfar : Free s r (906 / 1000) (6 / 1000) (44 / 100) (reversePoint (w b)) :=
    Free.travel hrs.swap hp.1 (speedAtMost_reversePoint hw) hab ht
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [pace]) (by norm_num [pace])
      (by norm_num [pace]) (by norm_num [pace]) (by norm_num [pace]) (by norm_num [pace])
  have hgap (j : Road) (hj : j ≠ .middle) : Gap j (98 / 1000) (w a) := by
    rcases hrs.casesRoad j with h | h | h
    · subst j; exact hp.2.2
    · subst j; exact hp.2.1
    · exact (hj h).elim
  have hm := gap_after_pass hf (hblock _ (by norm_num) hgap)
  exact ⟨hfar.first,hm.weaken (by rw [ht]; norm_num [pace,roadLength])⟩

private theorem empty_with_delay {r s : Road} (hrs : Outer r s) :
    Achieve .right (Free s r (153 / 1000) 3 (153 / 1000)) := by
  apply (delayed_crossing hrs).cross r (3 / pace) (by norm_num [pace])
    (by rw [hrs.len]; norm_num [pace])
  intro T a b w hab ht hw hp hf hblock
  have hgap (j : Road) (hj : j ≠ r) : Gap j (86 / 100) (w a) := by
    rcases hrs.casesRoad j with h | h | h
    · exact (hj h).elim
    · subst j; exact hp.1.weaken (by norm_num)
    · subst j; exact hp.2.weaken (by norm_num)
  have hL (t : Time T) (hat : a.val ≤ t.val) (htb : t.val ≤ b.val) : w t ≠ .left := by
    intro he
    have hl := hblock _ (by norm_num) hgap t hat htb he
    have hh := (hl.trans (sub_le_sub_right htb _)).trans_eq ht
    norm_num [pace] at hh
  refine ⟨hL b hab le_rfl,?_,?_,?_⟩
  · exact (gap_during_absence hw hab (r := s) (by rw [hrs.swap.len]; norm_num)
      hp.1 hL).weaken (by rw [ht]; norm_num [pace])
  · intro y hy
    obtain ⟨c,hac,hcb,hc,_⟩ := hf y hy
    exact (hL c hac.le hcb hc).elim
  · exact (gap_during_absence hw hab (r := .middle) (by norm_num [roadLength])
      hp.2 hL).weaken (by rw [ht]; norm_num [pace])

private theorem starting_pair {r s : Road} (hrs : Outer r s) :
    Achieve .left (PairGap r s (1622 / 1000) (945 / 1000)) := by
  have h₀ := (empty_with_delay hrs).reflect
  have hseed (x : Point) (hx : Free s r (153 / 1000) 3 (153 / 1000) (reversePoint x)) :
      Gap r (roadLength r) x := by
    have hh : Gap r (roadLength r) (reversePoint x) := by rw [hrs.len]; exact hx.second
    simpa only [reversePoint_reversePoint] using gap_full_reverse hh
  refine Achieve.grow hrs h₀ (1531 / 1000) 3 (by norm_num) le_rfl le_rfl (by norm_num)
    (fun x hx => by rw [← hrs.len]; exact hseed x hx) ?_
  intro T a b w hab ht hw hp hL _ hs
  have hd := hp.distance hrs.swap le_rfl (by norm_num) le_rfl (by norm_num)
  have hg := delayed_empty_road hw hab (hseed _ hp) hd hL
  exact ⟨hg.weaken (by rw [hrs.len,ht]; norm_num),hs.weaken (by norm_num)⟩


/- Below the main front at A, the only possible weeds lie within
   distance d of the junction. They will be removed by shrinking trips. -/
private def SplitGap (r : Road) (A d : ℝ) (x : Point) : Prop :=
  ∀ y : Set.Ioo 0 (roadLength r), x = .interior r y → y.val < A → y.val ≤ d

private theorem split_gap_of_delay {T : ℝ} {a b : Time T} {w : Time T → Point}
    (hw : speedAtMost 1 w) (hab : a.val ≤ b.val) {r : Road} {A d : ℝ}
    (hA : A ≤ roadLength r) (hg : Gap r A (w a))
    (hd : b.val - a.val - d ≤ roadDistance .left (w a)) :
    SplitGap r (A - (b.val - a.val)) d (w b) := by
  intro y hy hlt
  obtain ⟨c,hac,hcb,hc,hroad,hbelow⟩ := weed_below_cone_trace hw a b hab r y hy
    (a.val + A) (by linarith only [hA]) (by linarith only [hlt])
  have he : w c = .left := by
    rcases hc with he | he
    · subst c
      obtain ⟨x,hx,hwa⟩ := hroad a le_rfl hab
      have hh := hbelow a le_rfl hab
      rw [hwa,roadCoord_onRoad r hx] at hh
      rcases hx.1.lt_or_eq with hx₀ | hx₀
      · let z : Set.Ioo 0 (roadLength r) := ⟨x,hx₀,by linarith only [hh,hA]⟩
        have hn := hg z (hwa.trans (onRoad_interior r z))
        change A ≤ x at hn
        linarith only [hh,hn]
      · exact hwa.trans (onRoad_of_nonpos r hx₀.ge)
    · exact he
  have ht := delay_of_distance hw hac hd he
  have hh := intrinsic_roadSpeed hw (by norm_num) r c b hcb hroad
  rw [hy,he,roadCoord,roadCoord,one_mul] at hh
  linarith only [ht,(le_abs_self _).trans hh]

private theorem seed_for_shrinking {r s : Road} (hrs : Outer r s)
    {A B d : ℝ} (h : Achieve .left (PairGap r s A B))
    (hA : A ≤ 3) (hB : B ≤ 3) (ha : 1 / pace < A) (hb : 1 / pace < B)
    (hd : 0 < d) (hda : 4 / pace - A ≤ d) (hdb : 4 / pace - B ≤ d) :
    Achieve .left (fun x => SplitGap r (A - 4 / pace) d x ∧ Gap s (3 - 3 / pace) x) := by
  have h₀ := (Achieve.middle hrs h hA hB ha hb).reflect
  apply Achieve.unreflect
  apply h₀.cross s (3 / pace) (by norm_num [pace]) (by rw [hrs.swap.len]; norm_num [pace])
  intro T a b w hab ht hw hp hf _
  have hu : b.val - a.val - d ≤ 1 := by rw [ht]; unfold pace; linarith only [hd]
  have hdist := hp.distance hrs (d := b.val - a.val - d)
    (by rw [ht]; unfold pace at *; linarith only [hda])
    (by rw [ht]; unfold pace at *; linarith only [hdb]) hu hu
  have hg := split_gap_of_delay (speedAtMost_reversePoint hw) hab
    (r := r) (A := A - 1 / pace) (d := d)
    (by rw [hrs.len]; unfold pace; linarith only [hA]) hp.first hdist
  have hh := gap_after_pass (d := 0) hf (fun c hac _ _ => sub_nonneg.mpr hac)
  rw [ht,show A - 1 / pace - 3 / pace = A - 4 / pace by ring] at hg
  rw [hrs.swap.len,ht,add_zero] at hh
  exact ⟨hg,hh⟩


/- The nth outward leg catches the proximal interval even if its
   endpoint runs away at speed one. On return, the other road's
   proximal interval is at most the duration of that trip. -/
private theorem shrink_pair {r s : Road} (hrs : Outer r s)
    {A B d : ℝ} (h : Achieve .left (fun x => SplitGap r A d x ∧ Gap s B x))
    (hA : A ≤ 3) (hB : B ≤ 3) (hd : 0 < d) (hd' : d ≤ 1) :
    Achieve .left (PairGap s r (B - 400 / 247 * d) (A - 400 / 247 * d)) := by
  let T := 400 / 247 * d
  let q : ℝ := 400 / 647
  have hT : 0 < T := mul_pos (by norm_num) hd
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let u (n : ℕ) := T * (1 - q ^ n)
  let D (n : ℕ) := d * q ^ n
  have hD (n : ℕ) : 0 < D n := mul_pos hd (pow_pos hq n)
  have hD' (n : ℕ) : D n ≤ 1 :=
    (mul_le_of_le_one_right hd.le (pow_le_one₀ hq.le hq'.le)).trans hd'
  have hu₀ : u 0 = 0 := by simp [u]
  have hdiff (n : ℕ) : u (n+1) - u n = D (n+1) := by
    dsimp only [u,D,T]
    rw [pow_succ]
    have he : (400 / 247 : ℝ) * (1 - q) = q := by norm_num [q]
    linear_combination d * q ^ n * he
  have hcatch (n : ℕ) : D n + D (n+1) / 2 = pace * (D (n+1) / 2) := by
    dsimp only [D]
    rw [pow_succ]
    have he : 1 + q / 2 = pace * (q / 2) := by norm_num [q,pace]
    linear_combination d * q ^ n * he
  have hu (n : ℕ) : u n < u (n+1) := sub_pos.mp ((hdiff n).trans_gt (hD _))
  have hmono : Monotone u := monotone_nat_of_le_succ (fun n => (hu n).le)
  have hun (n : ℕ) : 0 ≤ u n := hu₀.ge.trans (hmono (Nat.zero_le n))
  have hut (n : ℕ) : u n < T := by
    dsimp only [u]
    linarith only [mul_pos hT (pow_pos hq n)]
  let f (n : ℕ) := if n % 2 = 0 then r else s
  have hfr (n : ℕ) : f (n+2) = f n := by
    have hh : (n+2)%2 = n%2 := by omega
    simp only [f,hh]
  have hlen (n : ℕ) : roadLength (f n) = 3 := by
    dsimp only [f]
    split
    · exact hrs.len
    · exact hrs.swap.len
  let K (j : Road) := if j = r then A else if j = s then B else 0
  have hne : s ≠ r := by rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have hKr : K r = A := by simp [K]
  have hKs : K s = B := by simp [K,hne]
  have hK (j : Road) : K j ≤ roadLength j := by
    by_cases hr : j = r
    · rw [hr,hKr,hrs.len]; exact hA
    by_cases hs : j = s
    · rw [hs,hKs,hrs.swap.len]; exact hB
    simpa only [K,if_neg hr,if_neg hs] using (roadLength_pos j).le

  obtain ⟨m,hm,hpath,hout⟩ := exists_roundTrip_schedule pace_pos.le f u (fun n => u (n+1))
    hu (fun _ _ h => hmono (by omega)) hun (fun n => (hut (n+1)).le)
  let a (n : ℕ) : Time T := ⟨u n,hun n,(hut n).le⟩
  let p (n : ℕ) : Time T := ⟨(u n + u (n+1)) / 2,
    by linarith only [hun n,hu n],by linarith only [hu n,hut (n+1)]⟩
  let b : Time T := ⟨T,hT.le,le_rfl⟩
  have hap (n : ℕ) : (a n).val ≤ (p n).val := by dsimp [a,p]; linarith only [hu n]
  have hpa (n : ℕ) : (p n).val ≤ (a (n+1)).val := by dsimp [a,p]; linarith only [hu n]
  have hleft (n : ℕ) : m (a n) = .left := by
    rw [hpath n (a n) le_rfl (hu n).le]
    exact onRoad_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos pace_pos.le
      ((min_le_left _ _).trans (sub_nonpos.mpr le_rfl)))
  have hzero : a 0 = ⟨0,le_rfl,hT.le⟩ := Subtype.ext hu₀
  have hma : m ⟨0,le_rfl,hT.le⟩ = .left := hzero ▸ hleft 0
  have hmb : m b = .left := hout b (fun n hn => (hut (n+1)).not_ge hn.2.le)
  have hdepth (n : ℕ) : pace * (D (n+1) / 2) ≤ roadLength (f n) := by
    rw [hlen]
    unfold pace
    linarith only [hD' (n+1)]
  have hroad (n : ℕ) (t : Time T) (hnt : (a n).val ≤ t.val) (htn : t.val ≤ (a (n+1)).val) :
      ∃ x ∈ Set.Icc 0 (roadLength (f n)), m t = onRoad (f n) x := by
    refine ⟨_,⟨mul_nonneg pace_pos.le (le_min (sub_nonneg.mpr hnt) (sub_nonneg.mpr htn)),
      ?_⟩,hpath n t hnt htn⟩
    apply le_trans _ (hdepth n)
    apply mul_le_mul_of_nonneg_left _ pace_pos.le
    change min (t.val - u n) (u (n+1) - t.val) ≤ D (n+1) / 2
    linarith only [hdiff n,min_le_left (t.val - u n) (u (n+1) - t.val),
      min_le_right (t.val - u n) (u (n+1) - t.val)]
  have hpeak (n : ℕ) : D n + ((p n).val - (a n).val) ≤ roadCoord (f n) (m (p n)) := by
    have hp₁ : (p n).val - u n = D (n+1) / 2 := by
      dsimp [p]
      linarith only [hdiff n]
    have hp₂ : u (n+1) - (p n).val = D (n+1) / 2 := by
      dsimp [p]
      linarith only [hdiff n]
    change D n + ((p n).val - u n) ≤ _
    rw [hpath n (p n) (hap n) (hpa n),hp₁,hp₂,min_self,
      roadCoord_onRoad _ ⟨mul_nonneg pace_pos.le (half_pos (hD _)).le,hdepth n⟩,hcatch]
  have hlim : Filter.Tendsto u Filter.atTop (nhds T) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
    simpa only [u,sub_zero,mul_one] using
      (tendsto_const_nhds (x := T)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)
  have hlast (j : Road) (hj : j = f 0 ∨ j = f 1) (ε : ℝ) (hε : 0 < ε) :
      ∃ n, f (n+1) = j ∧ b.val - (a n).val < ε := by
    obtain ⟨n,hn⟩ := Filter.eventually_atTop.1
      (hlim.eventually_const_lt (show T - ε < T by linarith only [hε]))
    rcases hj with hj | hj
    · refine ⟨2*n+1,?_,?_⟩
      · have he : (2*n+1+1)%2 = 0 := by omega
        rw [hj,show f 0 = r from rfl]
        simp [f,he]
      · change T - u (2*n+1) < ε
        linarith only [hn (2*n+1) (by omega)]
    · refine ⟨2*n,?_,?_⟩
      · have he : (2*n+1)%2 ≠ 0 := by omega
        rw [hj,show f 1 = s from rfl]
        simp [f,he]
      · change T - u (2*n) < ε
        linarith only [hn (2*n) (by omega)]
  apply h.extend hT hm hma hmb
  intro w hw hs hp
  rw [← hzero] at hp
  have hfirst : ∀ x : Set.Ioo 0 (roadLength (f 0)), w (a 0) = .interior (f 0) x →
      (a 0).val + x.val < K (f 0) → x.val ≤ D 0 := by
    change ∀ x : Set.Ioo 0 (roadLength r), w (a 0) = .interior r x →
      u 0 + x.val < K r → x.val ≤ D 0
    rw [hu₀,hKr,show D 0 = d by simp [D]]
    intro x hx hlt
    exact hp.1 x hx (by simpa only [zero_add] using hlt)
  have hsecond : ∀ x : Set.Ioo 0 (roadLength (f 1)), w (a 0) = .interior (f 1) x →
      (a 0).val + x.val < K (f 1) → x.val ≤ 0 := by
    change ∀ x : Set.Ioo 0 (roadLength s), w (a 0) = .interior s x →
      u 0 + x.val < K s → x.val ≤ 0
    rw [hu₀,hKs]
    intro x hx hlt
    linarith only [hp.2 x hx,hlt]
  have hsupp := alternating_sweeps_weed_support hm pace_pos.le hw f hfr a p b K D
    hap hpa (fun n => (hut n).le)
    (fun n j => (hK j).trans (le_add_of_nonneg_left (hun n)))
    (fun n => (hD n).le) (fun n => (hdiff n).le) hroad (fun n => hleft (n+1))
    hpeak (fun t _ => hs t) hfirst hsecond hlast
  constructor
  · intro y hy
    have hh := hsupp s (Or.inr rfl) y hy
    rw [hKs] at hh
    change B - T ≤ y.val
    change B ≤ T + y.val at hh
    linarith only [hh]
  · intro y hy
    have hh := hsupp r (Or.inl rfl) y hy
    rw [hKr] at hh
    change A - T ≤ y.val
    change A ≤ T + y.val at hh
    linarith only [hh]


private theorem pair_step {r s : Road} (hrs : Outer r s) {A B : ℝ}
    (h : Achieve .left (PairGap r s A B)) (d A' B' : ℝ)
    (budget : A ≤ 3 ∧ B ≤ 3 ∧ 1 / pace < A ∧ 1 / pace < B ∧
      0 < d ∧ d ≤ 1 ∧ 4 / pace - A ≤ d ∧ 4 / pace - B ≤ d ∧
      A' ≤ 3 - 3 / pace - 400 / 247 * d ∧ B' ≤ A - 4 / pace - 400 / 247 * d) :
    Achieve .left (PairGap s r A' B') := by
  obtain ⟨hA,hB,ha,hb,hd,hd',hda,hdb,hA',hB'⟩ := budget
  have hs := seed_for_shrinking hrs h hA hB ha hb hd hda hdb
  obtain ⟨T,hT,m,hm,he,hg⟩ := shrink_pair hrs hs
    (by unfold pace; linarith only [hA]) (by norm_num [pace]) hd hd'
  refine ⟨T,hT,m,hm,he,?_⟩
  intro x hx
  exact ⟨(hg x hx).1.weaken hA',(hg x hx).2.weaken hB'⟩

/- Each row gives the allowed proximal width followed by the new
   pair of gaps, rounded down. The long roads exchange roles. -/
private theorem final_pair {r s : Road} (hrs : Outer r s) :
    Achieve .left (PairGap r s (21620 / 10000) (11679 / 10000)) := by
  have h₀ := starting_pair hrs
  have h₁ := pair_step hrs h₀ (1 / 10000) (22914 / 10000) (6773 / 10000)
    (by norm_num [pace])
  have h₂ := pair_step hrs.swap h₁ (2673 / 10000) (18587 / 10000) (9140 / 10000)
    (by norm_num [pace])
  have h₃ := pair_step hrs h₂ (306 / 10000) (22420 / 10000) (8646 / 10000)
    (by norm_num [pace])
  exact pair_step hrs.swap h₃ (800 / 10000) (21620 / 10000) (11679 / 10000)
    (by norm_num [pace])

private theorem clear_below_threshold : canClear pace := by
  have hrs : Outer .upper .lower := Or.inl ⟨rfl,rfl⟩
  obtain ⟨T,hT,p,hp,hpL,hpG⟩ := final_pair hrs
  obtain ⟨U,hU,q,hq,hqL,hqG⟩ := final_pair hrs.swap
  exact clear_from_opposite_gaps (A := 21620 / 10000) (D := 11679 / 10000)
    (by norm_num [pace]) hT hU hp hq hpL hqL hpG
    (fun x hx => ⟨(hqG x hx).2,(hqG x hx).1⟩)
    (by norm_num) (by norm_num) (by norm_num [pace]) (by norm_num [pace])
    (by norm_num [pace])

end OMA.S_mo_420987

open OMA.S_mo_420987

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420987.main) := by
  intro h
  have hlt : pace < 2 + Real.sqrt 5 := by
    unfold pace
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg (5 : ℝ)]
  exact h.2 (canClear_mono clear_below_threshold hlt.le)

