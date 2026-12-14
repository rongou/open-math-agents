import OMAStatements.S_mo_420987

namespace OMA.R_mo_420987_R1

open OMA.S_mo_420987

-- Credit: @bigdegenenergy.

/-- Equal-speed evasion, including every slower mower. -/
def H1 : Prop :=
  ∀ v : ℝ, v ≤ 1 → ¬ canClear v

/-- The remaining obstruction, including the proposed threshold itself. -/
def H2 : Prop :=
  ∀ v : ℝ, 1 < v → v ≤ 2 + Real.sqrt 5 → ¬ canClear v

/-- The construction at speeds strictly above the proposed threshold. -/
def H3 : Prop :=
  ∀ v : ℝ, 2 + Real.sqrt 5 < v → canClear v

lemma circle_dist_le (a b : ℝ) :
    dist (a : AddCircle (4 : ℝ)) (b : AddCircle (4 : ℝ)) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

private lemma circle_dist_of_order {a b : ℝ} (hab : a ≤ b) (hgap : b - a ≤ 4) :
    dist (a : AddCircle (4 : ℝ)) (b : AddCircle (4 : ℝ)) =
      min (b - a) (4 - (b - a)) := by
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  by_cases h : b - a ≤ 2
  · rw [min_eq_left (by linarith)]
    have hnonneg : 0 ≤ b - a := sub_nonneg.mpr hab
    have he := (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (x := b - a) h4).mpr (by
      simpa only [abs_of_nonneg hnonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) / 2 = 2 by norm_num] using h)
    rw [he, abs_of_nonneg hnonneg]
  · have he : ((b - a - 4 : ℝ) : AddCircle (4 : ℝ)) = (↑(b - a) : AddCircle (4 : ℝ)) := by
      simpa only [sub_add_cancel] using (AddCircle.coe_add_period (4 : ℝ) (b - a - 4)).symm
    have hz : b - a - 4 ≤ 0 := by linarith
    rw [min_eq_right (by linarith), ← he,
      (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (x := b - a - 4) h4).mpr (by
        rw [abs_of_nonpos hz]; norm_num; linarith), abs_of_nonpos hz]
    ring

private lemma graph_dist_comm (p q : Point) : roadDistance p q = roadDistance q p := by
  have hj : distanceViaJunctions p q = distanceViaJunctions q p := by
    simp [distanceViaJunctions, add_assoc, add_comm, add_left_comm, min_comm, min_left_comm]
  cases p <;> cases q <;> simp only [roadDistance] at * <;> try exact hj
  rename_i r x s y
  by_cases h : r = s
  · rw [if_pos h, if_pos h.symm, abs_sub_comm x.val y.val, hj]
  · rw [if_neg h, if_neg (Ne.symm h), hj]

-- Collapse the lower road linearly onto the middle road. The upper and middle
-- roads, traversed in opposite orientations, give the circle of perimeter four.
set_option maxHeartbeats 2000000 in
private lemma antipodal_map :
    ∃ A : Point → Point,
      (∀ p q, roadDistance (A p) (A q) ≤ roadDistance p q) ∧ (∀ p, A p ≠ p) := by
  classical
  let c : Point → ℝ
    | .left => 0
    | .right => 3
    | .interior .upper x => x.val
    | .interior .middle x => 4 - x.val
    | .interior .lower x => 4 - x.val / 3
  let f : Point → AddCircle (4 : ℝ) := fun p => (c p : ℝ)
  have period : ((4 : ℝ) : AddCircle (4 : ℝ)) = f .left := by
    simp [f, c, AddCircle.coe_period]
  have toLeft (p : Point) : dist (f p) (f .left) ≤ alongRoadToLeft p := by
    cases p with
    | left => simp [alongRoadToLeft]
    | right =>
      rw [← period]
      exact (circle_dist_le 3 4).trans (by norm_num [alongRoadToLeft])
    | interior r x =>
      have hx := x.property.1
      have hy := x.property.2
      cases r with
      | upper => simpa [f, c, alongRoadToLeft, abs_of_nonneg hx.le] using
          circle_dist_le x.val 0
      | middle =>
        rw [← period]
        apply (circle_dist_le (4 - x.val) 4).trans
        rw [abs_le]
        exact ⟨by simp [alongRoadToLeft], by dsimp [alongRoadToLeft]; linarith⟩
      | lower =>
        rw [← period]
        apply (circle_dist_le (4 - x.val / 3) 4).trans
        rw [abs_le]
        constructor <;> dsimp [alongRoadToLeft] <;> linarith
  have toRight (p : Point) : dist (f p) (f .right) ≤ alongRoadToRight p := by
    cases p with
    | left => simpa [dist_comm, alongRoadToLeft, alongRoadToRight] using toLeft .right
    | right => simp [alongRoadToRight]
    | interior r x =>
      have hx := x.property.1
      have hy := x.property.2
      cases r <;> dsimp [c, f, alongRoadToRight, roadLength] at *
      all_goals apply (circle_dist_le _ _).trans
      all_goals rw [abs_le]; constructor <;> linarith
  have junction (p q : Point) : dist (f p) (f q) ≤ distanceViaJunctions p q := by
    simp only [distanceViaJunctions, le_min_iff]
    have pL := toLeft p
    have pR := toRight p
    have qL := toLeft q
    have qR := toRight q
    rw [dist_comm (f q) (f .left)] at qL
    rw [dist_comm (f q) (f .right)] at qR
    have LR := toRight .left
    change dist (f .left) (f .right) ≤ 1 at LR
    have RL := toLeft .right
    change dist (f .right) (f .left) ≤ 1 at RL
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (dist_triangle (f p) (f .left) (f q)).trans (add_le_add pL qL)
    · exact (dist_triangle (f p) (f .right) (f q)).trans (add_le_add pR qR)
    · exact (dist_triangle4 (f p) (f .left) (f .right) (f q)).trans
        (add_le_add (add_le_add pL LR) qR)
    · exact (dist_triangle4 (f p) (f .right) (f .left) (f q)).trans
        (add_le_add (add_le_add pR RL) qL)
  have contract (p q : Point) : dist (f p) (f q) ≤ roadDistance p q := by
    cases p <;> cases q <;> simp only [roadDistance]
    case interior.interior r x s y =>
      by_cases h : r = s
      · subst s
        rw [if_pos rfl]
        refine le_min ?_ (junction (.interior r x) (.interior r y))
        cases r <;> apply (circle_dist_le _ _).trans
        all_goals rw [abs_le]
        all_goals have h₁ := le_abs_self (x.val - y.val)
        all_goals have h₂ := neg_abs_le (x.val - y.val)
        all_goals constructor <;> dsimp [c] <;> linarith
      · rw [if_neg h]
        exact junction (.interior r x) (.interior s y)
    case left.left => exact junction .left .left
    case left.right => exact junction .left .right
    case right.left => exact junction .right .left
    case right.right => exact junction .right .right
    case left.interior r x => exact junction .left (.interior r x)
    case right.interior r x => exact junction .right (.interior r x)
    case interior.left r x => exact junction (.interior r x) .left
    case interior.right r x => exact junction (.interior r x) .right
  -- Choose representatives on the two-road cycle, never on the collapsed road.
  let onCycle (p : Point) : Prop := ∀ x : Set.Ioo (0 : ℝ) (roadLength .lower),
    p ≠ .interior .lower x
  have reps (z : AddCircle (4 : ℝ)) : ∃ p : Point, onCycle p ∧ f p = z := by
    let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    obtain ⟨a, ha, hz⟩ := AddCircle.eq_coe_Ico z
    obtain ⟨ha0, ha4⟩ := ha
    by_cases h0 : a = 0
    · subst a
      exact ⟨.left, by simp [onCycle], hz⟩
    by_cases h3 : a = 3
    · subst a
      exact ⟨.right, by simp [onCycle], hz⟩
    by_cases h : a < 3
    · let x : Set.Ioo (0 : ℝ) (roadLength .upper) := ⟨a, lt_of_le_of_ne ha0 (Ne.symm h0), h⟩
      refine ⟨.interior .upper x, ?_, hz⟩
      intro y hy
      cases hy
    · let x : Set.Ioo (0 : ℝ) (roadLength .middle) := ⟨4 - a, by linarith,
          by change 4 - a < 1; have := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h3); linarith⟩
      refine ⟨.interior .middle x, ?_, ?_⟩
      · intro y hy
        cases hy
      · simpa [f, c, x] using hz
  -- For ordered representatives there are two arcs, of lengths b-a and 4-(b-a).
  -- Each bound below uses one of the direct or junction routes in roadDistance.
  have arcs (p q : Point) (hp : onCycle p) (hq : onCycle q) (h : c p ≤ c q) :
      roadDistance p q ≤ c q - c p ∧ roadDistance p q ≤ 4 - (c q - c p) := by
    cases p
    case' interior r x => cases r
    case interior.lower => exact (hp x rfl).elim
    all_goals
      cases q
      case' interior s y => cases s
      case interior.lower => exact (hq y rfl).elim
    all_goals try have hx0 := x.property.1
    all_goals try have hx1 := x.property.2
    all_goals try have hy0 := y.property.1
    all_goals try have hy1 := y.property.2
    all_goals try simp only [roadLength] at hx1
    all_goals try simp only [roadLength] at hy1
    all_goals simp only [c] at h
    all_goals simp only [c, roadDistance, distanceViaJunctions, alongRoadToLeft,
      alongRoadToRight, roadLength, reduceCtorEq, if_true, if_false]
    all_goals try solve | exfalso; linarith
    all_goals constructor
    all_goals
      simp only [min_le_iff]
      first
      | apply Or.inl
        first | linarith | rw [abs_le]; constructor <;> linarith
      | apply Or.inr; apply Or.inl; linarith
      | apply Or.inr; apply Or.inr; apply Or.inl; linarith
      | apply Or.inr; apply Or.inr; apply Or.inr; linarith
      | apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; linarith
      | apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; linarith
  have range_c (p : Point) : 0 ≤ c p ∧ c p ≤ 4 := by
    cases p with
    | left => norm_num [c]
    | right => norm_num [c]
    | interior r x =>
      have hx := x.property.1
      have hy := x.property.2
      cases r <;> simp only [c, roadLength] at * <;> constructor <;> linarith
  have embed_order (p q : Point) (hp : onCycle p) (hq : onCycle q) (h : c p ≤ c q) :
      roadDistance p q ≤ dist (f p) (f q) := by
    change roadDistance p q ≤ dist (c p : AddCircle (4 : ℝ)) (c q : AddCircle (4 : ℝ))
    rw [circle_dist_of_order h (by linarith [(range_c p).1, (range_c q).2])]
    exact le_min (arcs p q hp hq h).1 (arcs p q hp hq h).2
  choose g hg hfg using reps
  have section_bound (z w : AddCircle (4 : ℝ)) : roadDistance (g z) (g w) ≤ dist z w := by
    rcases le_total (c (g z)) (c (g w)) with h | h
    · simpa only [hfg] using embed_order (g z) (g w) (hg z) (hg w) h
    · rw [graph_dist_comm, dist_comm]
      simpa only [hfg] using embed_order (g w) (g z) (hg w) (hg z) h
  let half : AddCircle (4 : ℝ) := ((2 : ℝ) : AddCircle (4 : ℝ))
  have half_ne : half ≠ 0 := by
    intro he
    have hh := AddCircle.norm_half_period_eq (4 : ℝ)
    have hd : (4 : ℝ) / 2 = 2 := by norm_num
    rw [hd] at hh
    change ‖half‖ = |(4 : ℝ)| / 2 at hh
    norm_num [he] at hh
  let A : Point → Point := fun p => g (f p + half)
  refine ⟨A, ?_, ?_⟩
  · intro p q
    calc
      roadDistance (A p) (A q) ≤ dist (f p + half) (f q + half) := section_bound _ _
      _ = dist (f p) (f q) := dist_add_right _ _ _
      _ ≤ roadDistance p q := contract p q
  · intro p he
    have hh : f p + half = f p + 0 := by
      simpa only [add_zero] using (hfg (f p + half)).symm.trans (congrArg f he)
    exact half_ne (add_left_cancel hh)

theorem slow_mower_evasion : H1 := by
  intro v hv hclear
  obtain ⟨_, T, _, mower, hmower, hits⟩ := hclear
  obtain ⟨A, hA, hne⟩ := antipodal_map
  have hweeds : speedAtMost 1 (A ∘ mower) := by
    intro s t
    simpa only [Function.comp_apply, one_mul] using
      (hA (mower s) (mower t)).trans
        ((hmower s t).trans (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))
  obtain ⟨t, ht⟩ := hits (A ∘ mower) hweeds
  exact hne (mower t) ht

-- The two obstruction intervals give a lower bound and exclude equality.
-- Any greater putative lower bound is contradicted by the intervening midpoint.
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_420987.main := by
  intro h1 h2 h3
  have blocked (v : ℝ) (hv : v ≤ 2 + Real.sqrt 5) : ¬ canClear v := by
    rcases le_or_gt v 1 with h | h
    · exact h1 v h
    · exact h2 v h hv
  refine ⟨⟨?_, ?_⟩, blocked _ le_rfl⟩
  · intro v hv
    exact le_of_not_ge (fun h => blocked v h hv)
  · intro b hb
    by_contra! h
    let v := (2 + Real.sqrt 5 + b) / 2
    have hv : canClear v := h3 v (by dsimp [v]; linarith)
    have hbv : b ≤ v := hb (show v ∈ {w : ℝ | canClear w} from hv)
    dsimp [v] at hbv
    linarith

end OMA.R_mo_420987_R1
