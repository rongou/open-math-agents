import OMAStatements.S_mo_392619

-- Problem: Gap between consecutive Dirichlet eigenvalues
-- Upstream: formal-conjectures statements/mo-392619.lean:0 (declaration OMA.S_mo_392619.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section G1
open Filter MeasureTheory
open scoped ContDiff NNReal

namespace H392619

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- staircase -/
noncomputable def stair (t : ℝ) : ℝ := max (⌊t⌋ : ℝ) (2 * t - ⌊t⌋ - 1)

lemma stair_mono_lip {x y : ℝ} (h : x ≤ y) : stair x ≤ stair y ∧ stair y - stair x ≤ 2 * (y - x) := by
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  have hy1 := Int.floor_le y
  have hy2 := Int.lt_floor_add_one y
  have hf : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono h
  unfold stair
  rcases hf.eq_or_lt with he | hl
  · rw [he] at *
    constructor
    · exact max_le_max le_rfl (by linarith)
    · rcases le_total (⌊y⌋ : ℝ) (2 * y - ⌊y⌋ - 1) with h1 | h1
      · rw [max_eq_right h1]
        have := le_max_right (⌊y⌋ : ℝ) (2 * x - ⌊y⌋ - 1)
        linarith
      · rw [max_eq_left h1]
        have := le_max_left (⌊y⌋ : ℝ) (2 * x - ⌊y⌋ - 1)
        linarith
  · have hl' : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hl
    have h3 := le_max_right (⌊x⌋ : ℝ) (2 * x - ⌊x⌋ - 1)
    have h4 := le_max_left (⌊y⌋ : ℝ) (2 * y - ⌊y⌋ - 1)
    constructor
    · refine max_le ?_ ?_ <;> linarith
    · rw [sub_le_iff_le_add]
      refine max_le ?_ ?_ <;> linarith

lemma stair_lip (x y : ℝ) : |stair x - stair y| ≤ 2 * |x - y| := by
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := stair_mono_lip h
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2⟩ := stair_mono_lip h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h2

lemma stair_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ stair t := by
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast Int.floor_nonneg.2 h

lemma stair_ge (t : ℝ) : t - 1 ≤ stair t :=
  le_trans (Int.sub_one_lt_floor t).le (le_max_left _ _)

lemma stair_eq (j : ℕ) {y : ℝ} (h1 : (j : ℝ) ≤ y) (h2 : y ≤ j + 1 / 2) : stair y = j := by
  have hf : ⌊y⌋ = (j : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  unfold stair
  rw [hf]; push_cast
  apply max_eq_left; linarith

noncomputable def g (y : ℝ) : ℝ := Real.pi / 2 / Real.sqrt (1 + stair |y|)

lemma sqrt_ge_one (y : ℝ) : 1 ≤ Real.sqrt (1 + stair |y|) := by
  rw [Real.one_le_sqrt]
  have := stair_nonneg (abs_nonneg y); linarith

lemma g_pos (y : ℝ) : 0 < g y := by
  have := sqrt_ge_one y
  have := Real.pi_pos
  unfold g; positivity

lemma g_le (y : ℝ) : g y ≤ 2 := by
  have h1 := sqrt_ge_one y
  have h2 := Real.pi_le_four
  have h3 := Real.pi_pos
  unfold g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma g_neg (y : ℝ) : g (-y) = g y := by simp [g]

lemma g_eq (j : ℕ) {y : ℝ} (h1 : (j : ℝ) ≤ y) (h2 : y ≤ j + 1 / 2) :
    g y = Real.pi / 2 / Real.sqrt (1 + j) := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold g
  rw [abs_of_nonneg (by linarith), stair_eq j h1 h2]

lemma g_sq_le (y : ℝ) (hy : y ≠ 0) : g y ^ 2 ≤ 4 / |y| := by
  have h0 : 0 < |y| := abs_pos.2 hy
  have h1 := stair_ge |y|
  have h2 := stair_nonneg (abs_nonneg y)
  unfold g
  rw [div_pow, Real.sq_sqrt (by linarith)]
  have h3 := Real.pi_le_four
  have h4 := Real.pi_pos
  rw [div_le_div_iff₀ (by linarith) h0]
  have : (Real.pi / 2) ^ 2 ≤ 4 := by nlinarith
  nlinarith

lemma g_lip : LipschitzWith 4 g := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have hsx := sqrt_ge_one x
  have hsy := sqrt_ge_one y
  have h1 := stair_lip |x| |y|
  have h2 : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  have hx0 := stair_nonneg (abs_nonneg x)
  have hy0 := stair_nonneg (abs_nonneg y)
  have hqx := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + stair |x| by linarith)
  have hqy := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + stair |y| by linarith)
  rw [Real.dist_eq]
  unfold g
  set a := Real.sqrt (1 + stair |x|)
  set b := Real.sqrt (1 + stair |y|)
  have hd : b - a ≤ |x - y| := by
    have h5 : (b - a) * (b + a) ≤ 2 * |x - y| := by
      have : (b - a) * (b + a) = stair |y| - stair |x| := by nlinarith
      rw [this]
      have := (abs_le.1 (h1.trans (by linarith : 2 * |(|x| - |y|)| ≤ 2 * |x - y|))).1
      linarith
    by_contra hcon
    push Not at hcon
    have hn := abs_nonneg (x - y)
    nlinarith
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hn := abs_nonneg (x - y)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [div_add' _ _ _ hb0.ne', div_le_div_iff₀ ha0 hb0]
  push_cast
  have hab : 1 ≤ a * b := by nlinarith
  have h7 : |x - y| ≤ |x - y| * (a * b) := le_mul_of_one_le_right hn hab
  nlinarith

def Om : Set Plane := {p | |p 0| < g (p 1)}

def HasLipschitzBoundary (Ω : Set Plane) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (r : ℝ) (chart : AffineIsometryEquiv ℝ Plane Plane)
      (L : ℝ≥0) (h : ℝ → ℝ),
      0 < r ∧ LipschitzWith L h ∧
        ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ chart x 1 < h (chart x 0)

lemma cont0 : Continuous fun p : Plane => p 0 := by fun_prop
lemma cont1 : Continuous fun p : Plane => p 1 := by fun_prop

lemma Om_open : IsOpen Om :=
  isOpen_lt (cont0.abs) (g_lip.continuous.comp cont1)

lemma Om_conn : IsConnected Om := by
  have h : Om = (fun q : ℝ × ℝ => (!₂[q.1 * g q.2, q.2] : Plane)) '' (Set.Ioo (-1) 1 ×ˢ Set.univ) := by
    ext p
    constructor
    · intro hp
      have hg := g_pos (p 1)
      refine ⟨(p 0 / g (p 1), p 1), ⟨?_, trivial⟩, ?_⟩
      · have := abs_lt.1 (show |p 0| < g (p 1) from hp)
        constructor
        · rw [lt_div_iff₀ hg]; linarith [this.1]
        · rw [div_lt_iff₀ hg]; linarith [this.2]
      · ext i
        fin_cases i
        · simp [hg.ne']
        · simp
    · rintro ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
      have hg := g_pos y
      change |s * g y| < g y
      rw [abs_mul, abs_of_pos hg]
      have : |s| < 1 := abs_lt.2 hs
      nlinarith
  rw [h]
  apply IsConnected.image
  · exact (isConnected_Ioo (by norm_num)).prod isConnected_univ
  · apply Continuous.continuousOn
    have := g_lip.continuous
    fun_prop

noncomputable def swap : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

lemma swap_0 (p : Plane) : swap p 0 = p 1 := by
  simp [swap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

lemma swap_1 (p : Plane) : swap p 1 = p 0 := by
  simp [swap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

lemma Om_lip : HasLipschitzBoundary Om := by
  intro p hp
  have hg := g_pos (p 1)
  have hnot : ¬ (|p 0| < g (p 1)) := by
    have := hp.2
    rw [Om_open.interior_eq] at this
    exact this
  have hle : |p 0| ≤ g (p 1) := by
    have h1 : closure Om ⊆ {p : Plane | |p 0| ≤ g (p 1)} := by
      apply closure_minimal
      · intro q hq; exact le_of_lt (show |q 0| < g (q 1) from hq)
      · exact isClosed_le cont0.abs (g_lip.continuous.comp cont1)
    exact h1 hp.1
  have heq : |p 0| = g (p 1) := le_antisymm hle (not_lt.1 hnot)
  have hcoord : ∀ x ∈ Metric.ball p (g (p 1)), |x 0 - p 0| < g (p 1) := by
    intro x hx
    refine lt_of_le_of_lt ?_ (Metric.mem_ball.1 hx)
    rw [dist_eq_norm]
    have := PiLp.norm_apply_le (x - p) 0
    simpa using this
  rcases abs_choice (p 0) with h | h
  · refine ⟨g (p 1), swap.toAffineIsometryEquiv, 4, g, hg, g_lip, ?_⟩
    intro x hx
    have h1 := abs_lt.1 (hcoord x hx)
    have h2 : 0 < x 0 := by linarith
    change |x 0| < g (x 1) ↔ swap x 1 < g (swap x 0)
    rw [swap_0, swap_1, abs_of_pos h2]
  · refine ⟨g (p 1), (swap.trans (LinearIsometryEquiv.neg ℝ)).toAffineIsometryEquiv, 4, g, hg,
      g_lip, ?_⟩
    intro x hx
    have h1 := abs_lt.1 (hcoord x hx)
    have h2 : x 0 < 0 := by linarith
    change |x 0| < g (x 1) ↔ -(swap x 1) < g (-(swap x 0))
    rw [swap_0, swap_1, g_neg, abs_of_neg h2]

end H392619
end G1

section G2
open Filter MeasureTheory intervalIntegral
open scoped ContDiff NNReal

namespace H392619

/-- Cauchy–Schwarz against 1 -/
lemma cs1 {h : ℝ → ℝ} (hc : Continuous h) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, h x) ^ 2 ≤ (b - a) * ∫ x in a..b, h x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hd : 0 < b - a := by linarith
  set I := ∫ x in a..b, h x
  have h0 : 0 ≤ ∫ x in a..b, (h x - I / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have h1 : ∫ x in a..b, (h x - I / (b - a)) ^ 2
      = (∫ x in a..b, h x ^ 2) - 2 * (I / (b - a)) * I + (I / (b - a)) ^ 2 * (b - a) := by
    have : ∀ x, (h x - I / (b - a)) ^ 2
        = (h x ^ 2 - (2 * (I / (b - a))) * h x) + (I / (b - a)) ^ 2 := by intro x; ring
    simp only [this]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp; ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [h1] at h0
  have h2 : (∫ x in a..b, h x ^ 2) - I ^ 2 / (b - a) =
      (∫ x in a..b, h x ^ 2) - 2 * (I / (b - a)) * I + (I / (b - a)) ^ 2 * (b - a) := by
    field_simp; ring
  rw [← h2, sub_nonneg, div_le_iff₀ hd] at h0
  linarith

lemma ftc_diff {W W' : ℝ → ℝ} (hW : ∀ x, HasDerivAt W (W' x) x) (hc : Continuous W') (s t : ℝ) :
    W t - W s = ∫ x in s..t, W' x :=
  (integral_eq_sub_of_hasDerivAt (fun x _ => hW x) (hc.intervalIntegrable _ _)).symm

lemma sq_int_mono {h : ℝ → ℝ} (hc : Continuous h) {a b s t : ℝ} (h1 : a ≤ s) (h2 : s ≤ t)
    (h3 : t ≤ b) : ∫ x in s..t, h x ^ 2 ≤ ∫ x in a..b, h x ^ 2 := by
  apply intervalIntegral.integral_mono_interval h1 h2 h3
  · exact Eventually.of_forall fun x => sq_nonneg _
  · apply Continuous.intervalIntegrable; fun_prop

lemma diff_sq {W W' : ℝ → ℝ} (hW : ∀ x, HasDerivAt W (W' x) x) (hc : Continuous W') {a b s t : ℝ}
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (W s - W t) ^ 2 ≤ (b - a) * ∫ x in a..b, W' x ^ 2 := by
  have hn : 0 ≤ ∫ x in a..b, W' x ^ 2 :=
    intervalIntegral.integral_nonneg (hs.1.trans hs.2) (fun x _ => sq_nonneg _)
  wlog hst : s ≤ t generalizing s t
  · have := this ht hs (le_of_not_ge hst)
    rw [← neg_sub, neg_sq]; exact this
  rw [← neg_sub, neg_sq, ftc_diff hW hc s t]
  refine (cs1 hc hst).trans ?_
  apply mul_le_mul _ (sq_int_mono hc hs.1 hst ht.2) _ _
  · linarith [hs.1, ht.2]
  · exact intervalIntegral.integral_nonneg hst (fun x _ => sq_nonneg _)
  · linarith [hs.1, hs.2]

/-- pointwise deviation from the mean, for any function with a uniform difference bound -/
lemma dev {W : ℝ → ℝ} (hW : Continuous W) {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, (W s - W t) ^ 2 ≤ B) {s : ℝ}
    (hs : s ∈ Set.Icc a b) :
    ((b - a) * W s - ∫ t in a..b, W t) ^ 2 ≤ (b - a) ^ 2 * B := by
  have h1 : (b - a) * W s - ∫ t in a..b, W t = ∫ t in a..b, (W s - W t) := by
    rw [intervalIntegral.integral_sub (by simp) (hW.intervalIntegrable _ _)]
    simp
  rw [h1]
  refine (cs1 (by fun_prop) hab).trans ?_
  have h2 : ∫ t in a..b, (W s - W t) ^ 2 ≤ ∫ t in a..b, B := by
    apply intervalIntegral.integral_mono_on hab
    · apply Continuous.intervalIntegrable; fun_prop
    · simp
    · exact fun t ht => hB s hs t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 : 0 ≤ b - a := by linarith
  calc (b - a) * ∫ t in a..b, (W s - W t) ^ 2 ≤ (b - a) * ((b - a) * B) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by ring

/-- 1D Wirtinger -/
lemma wirt {W : ℝ → ℝ} (hW : Continuous W) {a b B : ℝ} (hab : a < b)
    (hB : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, (W s - W t) ^ 2 ≤ B) :
    ∫ x in a..b, W x ^ 2 ≤ (b - a) * B + (∫ x in a..b, W x) ^ 2 / (b - a) := by
  have hd : 0 < b - a := by linarith
  set I := ∫ x in a..b, W x with hI
  have h1 : ∫ s in a..b, ((b - a) * W s - I) ^ 2 ≤ ∫ s in a..b, (b - a) ^ 2 * B := by
    apply intervalIntegral.integral_mono_on hab.le
    · apply Continuous.intervalIntegrable; fun_prop
    · simp
    · exact fun s hs => dev hW hab.le hB hs
  have h2 : ∫ s in a..b, ((b - a) * W s - I) ^ 2
      = (b - a) ^ 2 * (∫ x in a..b, W x ^ 2) - 2 * (b - a) * I * I + I ^ 2 * (b - a) := by
    have : ∀ x, ((b - a) * W x - I) ^ 2
        = ((b - a) ^ 2 * W x ^ 2 - (2 * (b - a) * I) * W x) + I ^ 2 := by intro x; ring
    simp only [this]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hI]
    · simp; ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [h2, intervalIntegral.integral_const, smul_eq_mul] at h1
  have h3 : (b - a) ^ 2 * (∫ x in a..b, W x ^ 2) ≤ (b - a) ^ 2 * ((b - a) * B + I ^ 2 / (b - a)) := by
    have : (b - a) ^ 2 * ((b - a) * B + I ^ 2 / (b - a))
        = (b - a) * ((b - a) ^ 2 * B) + (b - a) * I ^ 2 := by field_simp
    rw [this]; nlinarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- Test functions in coordinates. -/
structure TF (U Ux Uy : ℝ → ℝ → ℝ) : Prop where
  cU : Continuous (Function.uncurry U)
  cX : Continuous (Function.uncurry Ux)
  cY : Continuous (Function.uncurry Uy)
  dX : ∀ x y, HasDerivAt (fun t => U t y) (Ux x y) x
  dY : ∀ x y, HasDerivAt (fun t => U x t) (Uy x y) y
  van : ∀ x y, g y ≤ |x| → U x y = 0 ∧ Ux x y = 0 ∧ Uy x y = 0
  box : ∃ R, ∀ x y, R ≤ |y| → U x y = 0 ∧ Ux x y = 0 ∧ Uy x y = 0

section
variable {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
include hF

lemma cont_x (y : ℝ) : Continuous fun x => F x y :=
  hF.comp (by fun_prop : Continuous fun x : ℝ => (x, y))

lemma cont_y (x : ℝ) : Continuous fun y => F x y :=
  hF.comp (by fun_prop : Continuous fun y : ℝ => (x, y))

lemma cont_int (a b : ℝ) : Continuous fun y => ∫ x in a..b, F x y := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hF.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, p.1))

lemma cont_int' (a b : ℝ) : Continuous fun x => ∫ y in a..b, F x y := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hF

lemma cont_sq : Continuous (Function.uncurry fun x y => F x y ^ 2) := by
  have : (Function.uncurry fun x y => F x y ^ 2) = fun p => (Function.uncurry F p) ^ 2 := rfl
  rw [this]; fun_prop

lemma swap_int (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  apply intervalIntegral_intervalIntegral_swap
  have hK : IsCompact (Set.uIcc a b ×ˢ Set.uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  exact (hF.continuousOn.integrableOn_compact hK).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
end

/-- one cell -/
lemma cell {U Ux Uy : ℝ → ℝ → ℝ} (h : TF U Ux Uy) {p q d : ℝ} (hd : 0 < d)
    (h0 : ∫ y in q..q + d, ∫ x in p..p + d, U x y = 0) :
    ∫ y in q..q + d, ∫ x in p..p + d, U x y ^ 2 ≤
      d ^ 2 * ∫ y in q..q + d, ((∫ x in p..p + d, Ux x y ^ 2) + ∫ x in p..p + d, Uy x y ^ 2) := by
  have hp : p ≤ p + d := by linarith
  have hq : q ≤ q + d := by linarith
  have eqd : q + d - q = d := by ring
  have epd : p + d - p = d := by ring
  set m : ℝ → ℝ := fun y => ∫ x in p..p + d, U x y with hm
  have cm : Continuous m := cont_int h.cU _ _
  have cUs := cont_sq h.cU
  have cXs := cont_sq h.cX
  have cYs := cont_sq h.cY
  set G := ∫ y in q..q + d, ∫ x in p..p + d, Uy x y ^ 2 with hG
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg hq fun y _ =>
    intervalIntegral.integral_nonneg hp fun x _ => sq_nonneg _
  have hmd : ∀ s ∈ Set.Icc q (q + d), ∀ t ∈ Set.Icc q (q + d), (m s - m t) ^ 2 ≤ d ^ 2 * G := by
    intro s hs t ht
    have e1 : m s - m t = ∫ x in p..p + d, (U x s - U x t) := by
      rw [intervalIntegral.integral_sub]
      · exact (cont_x h.cU s).intervalIntegrable _ _
      · exact (cont_x h.cU t).intervalIntegrable _ _
    rw [e1]
    have c1 : Continuous fun x => U x s - U x t := (cont_x h.cU s).sub (cont_x h.cU t)
    refine (cs1 c1 hp).trans ?_
    have e2 : ∫ x in p..p + d, (U x s - U x t) ^ 2 ≤
        ∫ x in p..p + d, d * ∫ y in q..q + d, Uy x y ^ 2 := by
      apply intervalIntegral.integral_mono_on hp
      · exact (c1.pow 2).intervalIntegrable _ _
      · exact (continuous_const.mul (cont_int' cYs _ _)).intervalIntegrable _ _
      · intro x _
        have := diff_sq (fun y => h.dY x y) (cont_y h.cY x) hs ht
        rwa [eqd] at this
    rw [intervalIntegral.integral_const_mul, swap_int cYs, ← hG] at e2
    rw [epd]
    nlinarith
  have hm0 : ∫ y in q..q + d, m y = 0 := h0
  have hm2 : ∀ y ∈ Set.Icc q (q + d), m y ^ 2 ≤ d ^ 2 * G := by
    intro y hy
    have := dev cm hq hmd hy
    rw [hm0, eqd, sub_zero, mul_pow] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hrow : ∀ y ∈ Set.Icc q (q + d), ∫ x in p..p + d, U x y ^ 2 ≤
      d ^ 2 * (∫ x in p..p + d, Ux x y ^ 2) + d * G := by
    intro y hy
    have h1 := wirt (cont_x h.cU y) (show p < p + d by linarith)
      (fun s hs t ht => diff_sq (fun x => h.dX x y) (cont_x h.cX y) hs ht)
    rw [epd] at h1
    have h2 : (∫ x in p..p + d, U x y) ^ 2 / d ≤ d * G := by
      rw [div_le_iff₀ hd]
      have := hm2 y hy
      simp only [hm] at this
      nlinarith
    nlinarith
  have hfin : ∫ y in q..q + d, ∫ x in p..p + d, U x y ^ 2 ≤
      ∫ y in q..q + d, (d ^ 2 * (∫ x in p..p + d, Ux x y ^ 2) + d * G) := by
    apply intervalIntegral.integral_mono_on hq
    · exact (cont_int cUs _ _).intervalIntegrable _ _
    · exact ((continuous_const.mul (cont_int cXs _ _)).add continuous_const).intervalIntegrable _ _
    · exact hrow
  refine hfin.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, eqd, smul_eq_mul, ← hG]
  · ring
  · exact (cont_int cXs _ _).intervalIntegrable _ _
  · exact (cont_int cYs _ _).intervalIntegrable _ _
  · exact (continuous_const.mul (cont_int cXs _ _)).intervalIntegrable _ _
  · simp

/-- slice Poincaré -/
lemma slice {U Ux Uy : ℝ → ℝ → ℝ} (h : TF U Ux Uy) (y : ℝ) :
    ∫ x in (-2 : ℝ)..2, U x y ^ 2 ≤ 4 * g y ^ 2 * ∫ x in (-2 : ℝ)..2, Ux x y ^ 2 := by
  have hg := g_pos y
  have hg2 := g_le y
  have hn : 0 ≤ ∫ x in (-2 : ℝ)..2, Ux x y ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have cU := cont_x h.cU y
  have key : ∀ x ∈ Set.Icc (-(g y)) (g y), U x y ^ 2 ≤ 2 * g y * ∫ x in (-2 : ℝ)..2, Ux x y ^ 2 := by
    intro x hx
    have h1 := diff_sq (fun x => h.dX x y) (cont_x h.cX y) hx
      (show -(g y) ∈ Set.Icc (-(g y)) (g y) from ⟨le_rfl, by linarith⟩)
    rw [(h.van (-(g y)) y (by rw [abs_neg, abs_of_pos hg])).1, sub_zero] at h1
    refine h1.trans ?_
    have h2 := sq_int_mono (cont_x h.cX y) (show (-2 : ℝ) ≤ -(g y) by linarith)
      (show -(g y) ≤ g y by linarith) hg2
    nlinarith
  have hsplit : ∫ x in (-2 : ℝ)..2, U x y ^ 2 = ∫ x in (-(g y))..(g y), U x y ^ 2 := by
    have i : ∀ a b : ℝ, IntervalIntegrable (fun x => U x y ^ 2) volume a b :=
      fun a b => (cU.pow 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (i (-2) (-(g y))) (i (-(g y)) 2),
      ← intervalIntegral.integral_add_adjacent_intervals (i (-(g y)) (g y)) (i (g y) 2)]
    have z1 : ∫ x in (-2 : ℝ)..(-(g y)), U x y ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have : g y ≤ |x| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
        simp [(h.van x y this).1]
    have z2 : ∫ x in (g y)..2, U x y ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have : g y ≤ |x| := by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
        simp [(h.van x y this).1]
    rw [z1, z2]; ring
  rw [hsplit]
  have := intervalIntegral.integral_mono_on (show -(g y) ≤ g y by linarith)
    ((show Continuous fun x => U x y ^ 2 from cU.pow 2).intervalIntegrable (μ := volume) _ _)
    (by simp) key
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  nlinarith

/-- splitting an interval in equal parts -/
lemma split_sum {φ : ℝ → ℝ} (hφ : Continuous φ) (a d : ℝ) (N : ℕ) :
    ∫ x in a..a + N * d, φ x = ∑ i ∈ Finset.range N, ∫ x in (a + i * d)..(a + i * d + d), φ x := by
  have := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume)
    (a := fun i : ℕ => a + i * d) (n := N) (fun k _ => hφ.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  push_cast; ring

/-- finite-codimension Poincaré inequality -/
lemma poincare (κ : ℝ) (hκ : 0 < κ) : ∃ (d : ℝ) (P Q : ℕ) (a b : ℝ),
    ∀ U Ux Uy : ℝ → ℝ → ℝ, TF U Ux Uy →
      (∀ i < P, ∀ j < Q, ∫ y in (b + j * d)..(b + j * d + d),
        ∫ x in (a + i * d)..(a + i * d + d), U x y = 0) →
      ∃ R₀, ∀ R, R₀ ≤ R → ∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, U x y ^ 2 ≤
        κ * ∫ y in (-R)..R, ((∫ x in (-2 : ℝ)..2, Ux x y ^ 2) + ∫ x in (-2 : ℝ)..2, Uy x y ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / κ + 1)
  have hn0 : (1 : ℝ) < n := by
    have : 0 < 1 / κ := by positivity
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (16 / κ + 1)
  have hL0 : (1 : ℝ) < L := by
    have : 0 < 16 / κ := by positivity
    linarith
  set d : ℝ := 1 / n with hd
  have hd0 : 0 < d := by positivity
  have hdκ : d ^ 2 ≤ κ := by
    have h1 : 1 / κ < n := by linarith
    rw [div_lt_iff₀ hκ] at h1
    rw [hd, div_pow, one_pow, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨d, 4 * n, 2 * L * n, -2, -L, ?_⟩
  intro U Ux Uy h hc
  have cU := cont_int (cont_sq h.cU) (-2) 2
  have cX := cont_int (cont_sq h.cX) (-2) 2
  have cY := cont_int (cont_sq h.cY) (-2) 2
  set J : ℝ → ℝ := fun y => ∫ x in (-2 : ℝ)..2, U x y ^ 2 with hJ
  set K : ℝ → ℝ := fun y => (∫ x in (-2 : ℝ)..2, Ux x y ^ 2) + ∫ x in (-2 : ℝ)..2, Uy x y ^ 2 with hK
  have cK : Continuous K := cX.add cY
  have hXn : ∀ y, 0 ≤ ∫ x in (-2 : ℝ)..2, Ux x y ^ 2 := fun y =>
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have hYn : ∀ y, 0 ≤ ∫ x in (-2 : ℝ)..2, Uy x y ^ 2 := fun y =>
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  refine ⟨L, fun R hR => ?_⟩
  have far : ∀ y, (L : ℝ) ≤ |y| → J y ≤ κ * K y := by
    intro y hy
    have hy0 : 0 < |y| := by linarith
    have h1 := slice h y
    have h2 := g_sq_le y (abs_pos.1 hy0)
    have h3 : 4 * g y ^ 2 ≤ κ := by
      have : 4 / |y| ≤ κ / 4 := by
        rw [div_le_iff₀ hy0]
        have : 16 / κ < L := by linarith
        rw [div_lt_iff₀ hκ] at this
        nlinarith
      linarith
    have := hXn y
    have := hYn y
    simp only [hJ, hK]
    nlinarith
  have en : (n : ℝ) * d = 1 := by rw [hd]; field_simp
  have mid : ∫ y in (-(L : ℝ))..L, J y ≤ κ * ∫ y in (-(L : ℝ))..L, K y := by
    have e1 : (L : ℝ) = -L + (2 * L * n : ℕ) * d := by
      push_cast; rw [mul_assoc, en]; ring
    have e2 : (2 : ℝ) = -2 + (4 * n : ℕ) * d := by
      push_cast; rw [mul_assoc, en]; ring
    have sJ : ∫ y in (-(L : ℝ))..L, J y = ∑ j ∈ Finset.range (2 * L * n),
        ∑ i ∈ Finset.range (4 * n), ∫ y in (-(L : ℝ) + j * d)..(-(L : ℝ) + j * d + d),
          ∫ x in (-2 + i * d)..(-2 + i * d + d), U x y ^ 2 := by
      conv_lhs => rw [show ∫ y in (-(L : ℝ))..L, J y
        = ∫ y in (-(L : ℝ))..(-L + (2 * L * n : ℕ) * d), J y by rw [← e1]]
      rw [split_sum cU]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [hJ]
        conv_lhs => rw [show ∫ x in (-2 : ℝ)..2, U x y ^ 2
          = ∫ x in (-2 : ℝ)..(-2 + (4 * n : ℕ) * d), U x y ^ 2 by rw [← e2]]
        rw [split_sum (show Continuous fun x => U x y ^ 2 from (cont_x h.cU y).pow 2)]
      · intro i _
        exact (cont_int (cont_sq h.cU) _ _).intervalIntegrable _ _
    have sK : ∫ y in (-(L : ℝ))..L, K y = ∑ j ∈ Finset.range (2 * L * n),
        ∑ i ∈ Finset.range (4 * n), ∫ y in (-(L : ℝ) + j * d)..(-(L : ℝ) + j * d + d),
          ((∫ x in (-2 + i * d)..(-2 + i * d + d), Ux x y ^ 2) +
            ∫ x in (-2 + i * d)..(-2 + i * d + d), Uy x y ^ 2) := by
      conv_lhs => rw [show ∫ y in (-(L : ℝ))..L, K y
        = ∫ y in (-(L : ℝ))..(-L + (2 * L * n : ℕ) * d), K y by rw [← e1]]
      rw [split_sum cK]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [hK]
        conv_lhs => rw [show ∫ x in (-2 : ℝ)..2, Ux x y ^ 2
          = ∫ x in (-2 : ℝ)..(-2 + (4 * n : ℕ) * d), Ux x y ^ 2 by rw [← e2],
          show ∫ x in (-2 : ℝ)..2, Uy x y ^ 2
          = ∫ x in (-2 : ℝ)..(-2 + (4 * n : ℕ) * d), Uy x y ^ 2 by rw [← e2]]
        rw [split_sum (show Continuous fun x => Ux x y ^ 2 from (cont_x h.cX y).pow 2),
          split_sum (show Continuous fun x => Uy x y ^ 2 from (cont_x h.cY y).pow 2),
          Finset.sum_add_distrib]
      · intro i _
        exact ((cont_int (cont_sq h.cX) _ _).add (cont_int (cont_sq h.cY) _ _)).intervalIntegrable _ _
    rw [sJ, sK, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    refine (cell h hd0 (hc i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj))).trans ?_
    apply mul_le_mul_of_nonneg_right hdκ
    apply intervalIntegral.integral_nonneg (by linarith)
    intro y _
    apply add_nonneg <;>
      exact intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have iJ : ∀ a b : ℝ, IntervalIntegrable J volume a b := fun a b => cU.intervalIntegrable _ _
  have iK : ∀ a b : ℝ, IntervalIntegrable K volume a b := fun a b => cK.intervalIntegrable _ _
  have part : ∀ a b : ℝ, a ≤ b → (∀ y ∈ Set.Icc a b, (L : ℝ) ≤ |y|) →
      ∫ y in a..b, J y ≤ κ * ∫ y in a..b, K y := by
    intro a b hab hy
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (iJ _ _) ((iK _ _).const_mul _)
      fun y hy' => far y (hy y hy')
  rw [← intervalIntegral.integral_add_adjacent_intervals (iJ (-R) (-L)) (iJ (-L) R),
    ← intervalIntegral.integral_add_adjacent_intervals (iJ (-L) L) (iJ L R),
    ← intervalIntegral.integral_add_adjacent_intervals (iK (-R) (-L)) (iK (-L) R),
    ← intervalIntegral.integral_add_adjacent_intervals (iK (-L) L) (iK L R)]
  have p1 := part (-R) (-L) (by linarith) (by
    intro y hy; rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
  have p2 := part L R hR (by
    intro y hy; rw [abs_of_nonneg (by linarith [hy.1])]; exact hy.1)
  linarith

end H392619
end G2

section G3
open Filter MeasureTheory intervalIntegral
open scoped ContDiff NNReal

namespace H392619

/-- one-dimensional profile -/
lemma profile (μ : ℝ) (hμ : 0 < μ) (α : ℝ) (hα : α = Real.pi / 2 / Real.sqrt μ) :
    ∃ f f' : ℝ → ℝ, ∃ β : ℝ, ContDiff ℝ ∞ f ∧ Continuous f' ∧ (∀ x, HasDerivAt f (f' x) x) ∧
      0 < β ∧ β < α ∧ (∀ x, β ≤ |x| → f x = 0 ∧ f' x = 0) ∧ 0 < ∫ x in (-α)..α, f x ^ 2 ∧
      μ * (∫ x in (-α)..α, (f' x - -(Real.sqrt μ * Real.sin (Real.sqrt μ * x))) ^ 2) +
        μ ^ 2 * (∫ x in (-α)..α, (f x - Real.cos (Real.sqrt μ * x)) ^ 2) ≤
        ∫ x in (-α)..α, f x ^ 2 := by
  set r := Real.sqrt μ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hμ
  have hr2 : r ^ 2 = μ := Real.sq_sqrt hμ.le
  have hα0 : 0 < α := by rw [hα]; have := Real.pi_pos; positivity
  have hrα : r * α = Real.pi / 2 := by rw [hα]; field_simp
  set C0 : ℝ := 2 * μ ^ 2 + 8 * (μ ^ 2 + 1) * α ^ 2 * μ with hC0
  have hC00 : 0 < C0 := by positivity
  set τ : ℝ := α / (2 * (C0 + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτα : τ ≤ α / 2 := by
    rw [hτ]; apply div_le_div_of_nonneg_left hα0.le (by norm_num); linarith
  have hτC : τ * C0 < α / 2 := by
    rw [hτ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let s : ContDiffBump (0 : ℝ) := ⟨α - τ, α - τ / 2, by linarith, by linarith⟩
  have sc : ContDiff ℝ ∞ s := s.contDiff
  have s1 : ∀ x, |x| ≤ α - τ → s x = 1 := fun x hx => s.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx)
  have s0 : ∀ x, α - τ / 2 ≤ |x| → s x = 0 := fun x hx => s.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; exact hx)
  have sn : ∀ x, 0 ≤ s x := fun x => s.nonneg
  have sl : ∀ x, s x ≤ 1 := fun x => s.le_one
  have sev : ∀ x, s (-x) = s x := fun x => s.neg x
  set F' : ℝ → ℝ := fun x => -(r * Real.sin (r * x)) with hF'
  set F : ℝ → ℝ := fun x => Real.cos (r * x) with hFd
  have cF' : Continuous F' := by fun_prop
  have cF : Continuous F := by fun_prop
  have dF : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have := (Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id x).const_mul r)
    refine HasDerivAt.congr_deriv (show HasDerivAt F _ x from this) ?_
    simp only [hF', mul_one]
    ring
  set h : ℝ → ℝ := fun x => F' x * s x with hh
  have hc : ContDiff ℝ ∞ h := by
    apply ContDiff.mul _ sc
    simp only [hF']
    fun_prop
  have ch : Continuous h := hc.continuous
  have hodd : ∀ x, h (-x) = -h x := by
    intro x; simp [hh, hF', sev]
  set f : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, h t) - ∫ t in (0 : ℝ)..α, h t with hf
  have df : ∀ x, HasDerivAt f (h x) x := by
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (ch.intervalIntegrable _ _)
      (ch.stronglyMeasurableAtFilter _ _) ch.continuousAt).sub_const _
  have cf : ContDiff ℝ ∞ f := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (df x).differentiableAt, ?_⟩
    have : deriv f = h := funext fun x => (df x).deriv
    rw [this]; exact hc
  have fev : ∀ x, f (-x) = f x := by
    intro x
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) h
    simp only [hodd, intervalIntegral.integral_neg, neg_zero] at h1
    have h2 := intervalIntegral.integral_symm (μ := volume) (f := h) 0 (-x)
    simp only [hf]
    linarith
  have fz : ∀ x, α - τ / 2 ≤ x → f x = 0 := by
    intro x hx
    have h1 := intervalIntegral.integral_interval_sub_left (μ := volume) (f := h)
      (ch.intervalIntegrable 0 x) (ch.intervalIntegrable 0 α)
    simp only [hf]
    rw [h1, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      have : α - τ / 2 ≤ t := le_trans (le_min (by linarith) hx) ht.1
      have h0 := s0 t (le_trans this (le_abs_self t))
      simp [hh, h0]
  have fz' : ∀ x, α - τ / 2 ≤ |x| → f x = 0 ∧ h x = 0 := by
    intro x hx
    refine ⟨?_, by simp [hh, s0 x hx]⟩
    rcases abs_choice x with e | e
    · rw [e] at hx; exact fz x hx
    · rw [e] at hx; rw [← fev]; exact fz _ hx
  have hαα : -α ≤ α := by linarith
  -- E
  set E := ∫ x in (-α)..α, (h x - F' x) ^ 2 with hE
  have cE : Continuous fun x => (h x - F' x) ^ 2 := by fun_prop
  have hEb : E ≤ 2 * τ * μ := by
    have bd : ∀ x, (h x - F' x) ^ 2 ≤ μ := by
      intro x
      have e : h x - F' x = r * Real.sin (r * x) * (1 - s x) := by simp [hh, hF']; ring
      rw [e, mul_pow, mul_pow, hr2]
      have h1 : Real.sin (r * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h2 : (1 - s x) ^ 2 ≤ 1 := by have := sn x; have := sl x; nlinarith
      have h3 : 0 ≤ Real.sin (r * x) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ (1 - s x) ^ 2 := sq_nonneg _
      have h5 : Real.sin (r * x) ^ 2 * (1 - s x) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have i : ∀ a b : ℝ, IntervalIntegrable (fun x => (h x - F' x) ^ 2) volume a b :=
      fun a b => cE.intervalIntegrable _ _
    rw [hE, ← intervalIntegral.integral_add_adjacent_intervals (i (-α) (-(α - τ))) (i _ α),
      ← intervalIntegral.integral_add_adjacent_intervals (i (-(α - τ)) (α - τ)) (i _ α)]
    have z : ∫ x in (-(α - τ))..(α - τ), (h x - F' x) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        simp [hh, s1 x (abs_le.2 hx)]
    have b1 := intervalIntegral.integral_mono_on (show -α ≤ -(α - τ) by linarith)
      (i _ _) (by simp : IntervalIntegrable (fun _ => μ) volume _ _) (fun x _ => bd x)
    have b2 := intervalIntegral.integral_mono_on (show α - τ ≤ α by linarith)
      (i _ _) (by simp : IntervalIntegrable (fun _ => μ) volume _ _) (fun x _ => bd x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
    rw [z]; linarith
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hαα fun x _ => sq_nonneg _
  -- E0
  set D := ∫ x in (-α)..α, (f x - F x) ^ 2 with hD
  have cD : Continuous fun x => (f x - F x) ^ 2 := by
    have := cf.continuous; fun_prop
  have hDb : D ≤ 4 * α ^ 2 * E := by
    have pt : ∀ x ∈ Set.Icc (-α) α, (f x - F x) ^ 2 ≤ 2 * α * E := by
      intro x hx
      have := diff_sq (fun x => (df x).sub (dF x)) (ch.sub cF') hx
        (show -α ∈ Set.Icc (-α) α from ⟨le_rfl, hαα⟩)
      have e1 : f (-α) = 0 := by rw [fev]; exact fz α (by linarith)
      have e2 : F (-α) = 0 := by simp [hFd, hrα]
      simp only [Pi.sub_apply, e1, e2, sub_zero] at this
      calc (f x - F x) ^ 2 ≤ _ := this
        _ = 2 * α * E := by rw [hE]; ring
    have := intervalIntegral.integral_mono_on hαα (cD.intervalIntegrable (μ := volume) _ _)
      (by simp) pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    calc D ≤ _ := this
      _ = _ := by ring
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hαα fun x _ => sq_nonneg _
  have hFF : ∫ x in (-α)..α, F x ^ 2 = α := by
    simp only [hFd]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hr0.ne', integral_cos_sq]
    rw [mul_neg, hrα]
    simp
    rw [hα]; field_simp
  set P := ∫ x in (-α)..α, f x ^ 2 with hP
  have hPb : α ≤ 2 * P + 2 * D := by
    rw [← hFF, hP, hD, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on hαα
      · exact (cF.pow 2).intervalIntegrable _ _
      · have := cf.continuous
        apply Continuous.intervalIntegrable; fun_prop
      · intro x _; nlinarith [sq_nonneg (2 * f x - F x)]
    · have := cf.continuous
      apply Continuous.intervalIntegrable; fun_prop
    · have := cf.continuous
      apply Continuous.intervalIntegrable; fun_prop
  have hμ2 : 0 < μ ^ 2 := by positivity
  have fin : μ * E + μ ^ 2 * D + D < α / 2 := by
    have h1 : μ * E ≤ μ * (2 * τ * μ) := mul_le_mul_of_nonneg_left hEb hμ.le
    have h2 : D ≤ 4 * α ^ 2 * (2 * τ * μ) := hDb.trans (mul_le_mul_of_nonneg_left hEb (by positivity))
    have h3 : (μ ^ 2 + 1) * D ≤ (μ ^ 2 + 1) * (4 * α ^ 2 * (2 * τ * μ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : μ * (2 * τ * μ) + (μ ^ 2 + 1) * (4 * α ^ 2 * (2 * τ * μ)) = τ * C0 := by
      rw [hC0]; ring
    linarith
  refine ⟨f, h, α - τ / 2, cf, ch, df, by linarith, by linarith, fz', ?_, ?_⟩
  · have : 0 ≤ μ * E := by positivity
    have : 0 ≤ μ ^ 2 * D := by positivity
    linarith
  · linarith

/-- the fixed bump in `y` -/
noncomputable def bump : ContDiffBump (1 / 4 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
noncomputable def chi : ℝ → ℝ := bump
noncomputable def chi' : ℝ → ℝ := deriv chi
noncomputable def chi'' : ℝ → ℝ := deriv chi'

lemma chi_smooth : ContDiff ℝ ∞ chi := bump.contDiff
lemma chi'_smooth : ContDiff ℝ ∞ chi' := (contDiff_infty_iff_deriv.1 chi_smooth).2
lemma chi''_smooth : ContDiff ℝ ∞ chi'' := (contDiff_infty_iff_deriv.1 chi'_smooth).2
lemma chi_deriv (x : ℝ) : HasDerivAt chi (chi' x) x :=
  ((contDiff_infty_iff_deriv.1 chi_smooth).1 x).hasDerivAt
lemma chi'_deriv (x : ℝ) : HasDerivAt chi' (chi'' x) x :=
  ((contDiff_infty_iff_deriv.1 chi'_smooth).1 x).hasDerivAt

lemma chi_supp : tsupport chi ⊆ Set.Icc (1 / 8) (3 / 8) := by
  have : tsupport chi = Metric.closedBall (1 / 4) (1 / 8) := bump.tsupport_eq
  rw [this, Real.closedBall_eq_Icc]
  norm_num

lemma chi'_supp : tsupport chi' ⊆ Set.Icc (1 / 8) (3 / 8) :=
  (tsupport_deriv_subset (𝕜 := ℝ)).trans chi_supp

lemma chi''_supp : tsupport chi'' ⊆ Set.Icc (1 / 8) (3 / 8) :=
  (tsupport_deriv_subset (𝕜 := ℝ)).trans chi'_supp

lemma chi_zero {x : ℝ} (hx : x ∉ Set.Icc (1 / 8 : ℝ) (3 / 8)) :
    chi x = 0 ∧ chi' x = 0 ∧ chi'' x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport fun h => hx (chi_supp h),
    image_eq_zero_of_notMem_tsupport fun h => hx (chi'_supp h),
    image_eq_zero_of_notMem_tsupport fun h => hx (chi''_supp h)⟩

noncomputable def B : ℝ := ∫ y in (0 : ℝ)..1, chi y ^ 2
noncomputable def B2 : ℝ := ∫ y in (0 : ℝ)..1, chi'' y ^ 2

lemma chi_one {x : ℝ} (hx : x ∈ Set.Icc (3 / 16 : ℝ) (5 / 16)) : chi x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Real.closedBall_eq_Icc]
  change x ∈ Set.Icc (1 / 4 - 1 / 16 : ℝ) (1 / 4 + 1 / 16)
  constructor <;> linarith [hx.1, hx.2]

lemma B_pos : 0 < B := by
  have h1 := sq_int_mono chi_smooth.continuous (show (0 : ℝ) ≤ 3 / 16 by norm_num)
    (show (3 / 16 : ℝ) ≤ 5 / 16 by norm_num) (show (5 / 16 : ℝ) ≤ 1 by norm_num)
  have h2 : ∫ x in (3 / 16 : ℝ)..(5 / 16), chi x ^ 2 = 1 / 8 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp; norm_num
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp [chi_one hx]
  rw [h2] at h1
  unfold B; linarith

lemma B2_nonneg : 0 ≤ B2 := intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _

lemma zero_int {φ : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, φ x = 0) : ∫ x in a..b, φ x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · exact fun x hx => h x hx

lemma shrink {φ : ℝ → ℝ} (hc : Continuous φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : ∀ x, a ≤ |x| → φ x = 0) : ∫ x in (-b)..b, φ x = ∫ x in (-a)..a, φ x := by
  have i : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => hc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i (-b) (-a)) (i _ b),
    ← intervalIntegral.integral_add_adjacent_intervals (i (-a) a) (i _ b)]
  rw [zero_int (a := -b) (b := -a), zero_int (a := a) (b := b)]
  · ring
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hz x (le_trans hx.1 (le_abs_self x))
  · intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact hz x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])

lemma shrink2 {φ : ℝ → ℝ} (hc : Continuous φ) {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b)
    (hz : ∀ x, x ∉ Set.Icc (1 / 8 : ℝ) (3 / 8) → φ x = 0) :
    ∫ x in a..b, φ x = ∫ x in (0 : ℝ)..1, φ x := by
  have i : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => hc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i a 0) (i _ b),
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 1) (i _ b)]
  rw [zero_int (a := a) (b := 0), zero_int (a := 1) (b := b)]
  · ring
  · intro x hx
    rw [Set.uIcc_of_le hb] at hx
    exact hz x fun h => by linarith [hx.1, h.2]
  · intro x hx
    rw [Set.uIcc_of_le ha] at hx
    exact hz x fun h => by linarith [hx.2, h.1]

lemma shift_chi (j : ℕ) {R : ℝ} (hR : (j : ℝ) + 1 ≤ R) :
    ∫ y in (-R)..R, chi (y - j) ^ 2 = B := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [intervalIntegral.integral_comp_sub_right (fun y => chi y ^ 2) (j : ℝ)]
  exact shrink2 (chi_smooth.continuous.pow 2) (by linarith) (by linarith)
    fun x hx => by simp [(chi_zero hx).1]

lemma shift_chi'' (j : ℕ) {R : ℝ} (hR : (j : ℝ) + 1 ≤ R) :
    ∫ y in (-R)..R, chi'' (y - j) ^ 2 = B2 := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [intervalIntegral.integral_comp_sub_right (fun y => chi'' y ^ 2) (j : ℝ)]
  exact shrink2 (chi''_smooth.continuous.pow 2) (by linarith) (by linarith)
    fun x hx => by simp [(chi_zero hx).2.2]

lemma abs_int_le {φ ψ : ℝ → ℝ} (h1 : Continuous φ) (h2 : Continuous ψ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, 2 * |φ x| ≤ ψ x) : 2 * |∫ x in a..b, φ x| ≤ ∫ x in a..b, ψ x := by
  have e1 : ∫ x in a..b, 2 * φ x ≤ ∫ x in a..b, ψ x :=
    intervalIntegral.integral_mono_on hab ((continuous_const.mul h1).intervalIntegrable _ _)
      (h2.intervalIntegrable _ _) fun x _ => by linarith [h x, le_abs_self (φ x)]
  have e2 : ∫ x in a..b, -(2 * φ x) ≤ ∫ x in a..b, ψ x :=
    intervalIntegral.integral_mono_on hab ((continuous_const.mul h1).neg.intervalIntegrable _ _)
      (h2.intervalIntegrable _ _) fun x _ => by linarith [h x, neg_abs_le (φ x)]
  rw [intervalIntegral.integral_neg] at e2
  rw [intervalIntegral.integral_const_mul] at e1 e2
  rcases abs_choice (∫ x in a..b, φ x) with e | e <;> rw [e] <;> linarith

set_option maxHeartbeats 2000000 in
/-- quasimode inequality -/
lemma quasi {W Wx Wy : ℝ → ℝ → ℝ} (h : TF W Wx Wy) (j : ℕ) {f f' : ℝ → ℝ} {β α : ℝ}
    (hα : α = Real.pi / 2 / Real.sqrt (1 + j)) (cf : Continuous f) (cf' : Continuous f')
    (hβ : 0 < β) (hβα : β < α) (hz : ∀ x, β ≤ |x| → f x = 0 ∧ f' x = 0)
    (hE : (1 + j : ℝ) * (∫ x in (-α)..α,
        (f' x - -(Real.sqrt (1 + j) * Real.sin (Real.sqrt (1 + j) * x))) ^ 2) +
        (1 + j : ℝ) ^ 2 * (∫ x in (-α)..α, (f x - Real.cos (Real.sqrt (1 + j) * x)) ^ 2) ≤
        ∫ x in (-α)..α, f x ^ 2)
    {R : ℝ} (hR : (j : ℝ) + 1 ≤ R) :
    2 * |∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, (Wx x y * (f' x * chi (y - j)) +
        Wy x y * (f x * chi' (y - j)) - (1 + j) * (W x y * (f x * chi (y - j))))| ≤
      1 / (1 + j) * (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, Wx x y ^ 2) +
      2 * (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, W x y ^ 2) +
      (∫ x in (-2 : ℝ)..2, f x ^ 2) * (B + B2) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set μ : ℝ := 1 + j with hμ
  have hμ1 : 1 ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  set r := Real.sqrt μ with hr
  have hr2 : r ^ 2 = μ := Real.sq_sqrt hμ0.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hμ0
  have hrα : r * α = Real.pi / 2 := by rw [hα]; field_simp
  have hα0 : 0 < α := by linarith
  have hα2 : α ≤ 2 := by
    have := g_le j
    rwa [g_eq j le_rfl (by linarith), ← hμ, ← hr, ← hα] at this
  have hRR : -R ≤ R := by linarith
  set F' : ℝ → ℝ := fun x => -(r * Real.sin (r * x)) with hF'
  set F : ℝ → ℝ := fun x => Real.cos (r * x) with hFd
  have cF' : Continuous F' := by fun_prop
  have cF : Continuous F := by fun_prop
  have dF' : ∀ x, HasDerivAt F' (-(μ * F x)) x := by
    intro x
    have := (((Real.hasDerivAt_sin (r * x)).comp x ((hasDerivAt_id x).const_mul r)).const_mul r).neg
    refine HasDerivAt.congr_deriv (show HasDerivAt F' _ x from this) ?_
    simp only [hFd]
    rw [← hr2]; ring
  set P := ∫ x in (-α)..α, f x ^ 2 with hP
  have hP2 : ∫ x in (-2 : ℝ)..2, f x ^ 2 = P :=
    shrink (cf.pow 2) hα0.le hα2 fun x hx => by simp [(hz x (by linarith)).1]
  have cW := h.cU
  have cX := h.cX
  have cY := h.cY
  have cWs := cont_sq cW
  have cXs := cont_sq cX
  have cc : Continuous fun y : ℝ => chi (y - j) := chi_smooth.continuous.comp (by fun_prop)
  have cc' : Continuous fun y : ℝ => chi' (y - j) := chi'_smooth.continuous.comp (by fun_prop)
  have cc'' : Continuous fun y : ℝ => chi'' (y - j) := chi''_smooth.continuous.comp (by fun_prop)
  -- the two pieces
  set Fn : ℝ → ℝ → ℝ := fun x y => Wx x y * f' x - μ * (W x y * f x) with hFn
  have cFn : Continuous (Function.uncurry Fn) := by
    have : Function.uncurry Fn = fun p : ℝ × ℝ => Function.uncurry Wx p * f' p.1
        - μ * (Function.uncurry W p * f p.1) := rfl
    rw [this]; fun_prop
  set Gn : ℝ → ℝ → ℝ := fun x y => Wy x y * (f x * chi' (y - j)) with hGn
  have cGn : Continuous (Function.uncurry Gn) := by
    have : Function.uncurry Gn = fun p : ℝ × ℝ => Function.uncurry Wy p * (f p.1 * chi' (p.2 - j)) := rfl
    rw [this]
    have : Continuous fun p : ℝ × ℝ => chi' (p.2 - j) := cc'.comp continuous_snd
    fun_prop
  have split : ∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, (Wx x y * (f' x * chi (y - j)) +
        Wy x y * (f x * chi' (y - j)) - μ * (W x y * (f x * chi (y - j))))
      = (∫ y in (-R)..R, chi (y - j) * ∫ x in (-2 : ℝ)..2, Fn x y) +
        ∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, Gn x y := by
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      try simp only []
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [hFn, hGn]; ring
      · exact (continuous_const.mul (cont_x cFn y)).intervalIntegrable _ _
      · exact (cont_x cGn y).intervalIntegrable _ _
    · exact (cc.mul (cont_int cFn _ _)).intervalIntegrable _ _
    · exact (cont_int cGn _ _).intervalIntegrable _ _
  -- first piece
  have piece1 : 2 * |∫ y in (-R)..R, chi (y - j) * ∫ x in (-2 : ℝ)..2, Fn x y| ≤
      ∫ y in (-R)..R, (1 / μ * (∫ x in (-2 : ℝ)..2, Wx x y ^ 2) + (∫ x in (-2 : ℝ)..2, W x y ^ 2)
        + P * chi (y - j) ^ 2) := by
    apply abs_int_le (cc.mul (cont_int cFn _ _))
    · exact ((continuous_const.mul (cont_int cXs _ _)).add (cont_int cWs _ _)).add
        (continuous_const.mul (cc.pow 2))
    · exact hRR
    intro y
    have nX : 0 ≤ ∫ x in (-2 : ℝ)..2, Wx x y ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
    have nW : 0 ≤ ∫ x in (-2 : ℝ)..2, W x y ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
    by_cases hy : y - j ∈ Set.Icc (1 / 8 : ℝ) (3 / 8)
    swap
    · change 2 * |chi (y - j) * ∫ x in (-2 : ℝ)..2, Fn x y| ≤ _
      rw [(chi_zero hy).1]
      simp only [zero_mul, abs_zero, mul_zero]
      have : 0 ≤ 1 / μ := by positivity
      nlinarith [mul_nonneg this nX]
    have hgy : g y = α := by
      rw [g_eq j (by linarith [hy.1]) (by linarith [hy.2]), ← hμ, ← hr, hα]
    have w1 : W α y = 0 := (h.van α y (by rw [hgy, abs_of_pos hα0])).1
    have w2 : W (-α) y = 0 := (h.van (-α) y (by rw [hgy, abs_neg, abs_of_pos hα0])).1
    have cWy := cont_x cW y
    have cXy := cont_x cX y
    have ibp : ∫ x in (-α)..α, (Wx x y * F' x - μ * (W x y * F x)) = 0 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -α) (b := α)
        (fun x _ => (h.dX x y).mul (dF' x)) (by
          apply Continuous.intervalIntegrable
          fun_prop)
      simp only [Pi.mul_apply, w1, w2, zero_mul, sub_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun x _ => ?_
      try simp only []
      ring
    have eI : ∫ x in (-2 : ℝ)..2, Fn x y =
        ∫ x in (-α)..α, (Wx x y * (f' x - F' x) - μ * (W x y * (f x - F x))) := by
      rw [shrink (cont_x cFn y) hα0.le hα2]
      · rw [← sub_zero (∫ x in (-α)..α, Fn x y), ← ibp, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun x _ => ?_
          simp only [hFn]; ring
        · exact (cont_x cFn y).intervalIntegrable _ _
        · apply Continuous.intervalIntegrable; fun_prop
      · intro x hx
        have := hz x (by linarith)
        simp [hFn, this.1, this.2]
    change 2 * |chi (y - j) * ∫ x in (-2 : ℝ)..2, Fn x y| ≤ _
    rw [eI, ← intervalIntegral.integral_const_mul]
    set c := chi (y - j) with hc
    have b1 : 2 * |∫ x in (-α)..α, c * (Wx x y * (f' x - F' x) - μ * (W x y * (f x - F x)))| ≤
        ∫ x in (-α)..α, ((1 / μ * Wx x y ^ 2 + W x y ^ 2) +
          c ^ 2 * (μ * (f' x - F' x) ^ 2 + μ ^ 2 * (f x - F x) ^ 2)) := by
      apply abs_int_le
      · fun_prop
      · fun_prop
      · linarith
      intro x
      have k1 : 2 * |c * (Wx x y * (f' x - F' x))| ≤ 1 / μ * Wx x y ^ 2 + c ^ 2 * (μ * (f' x - F' x) ^ 2) := by
        set A := Wx x y
        set e := c * (f' x - F' x)
        have e1 : c * (A * (f' x - F' x)) = A * e := by ring
        have e2 : c ^ 2 * (μ * (f' x - F' x) ^ 2) = μ * e ^ 2 := by ring
        rw [e1, e2]
        have k : ∀ a b : ℝ, 2 * (a * b) ≤ 1 / μ * a ^ 2 + μ * b ^ 2 := by
          intro a b
          have : 0 ≤ 1 / μ * (a - μ * b) ^ 2 := by positivity
          have e3 : 1 / μ * (a - μ * b) ^ 2 = 1 / μ * a ^ 2 + μ * b ^ 2 - 2 * (a * b) := by
            field_simp; ring
          linarith
        rcases abs_choice (A * e) with q | q
        · rw [q]; exact k A e
        · rw [q]; have := k (-A) e; linarith [neg_sq A, neg_mul A e, this, congrArg (fun z => 1 / μ * z) (neg_sq A)]
      have k2 : 2 * |c * (μ * (W x y * (f x - F x)))| ≤ W x y ^ 2 + c ^ 2 * (μ ^ 2 * (f x - F x) ^ 2) := by
        set A := W x y
        set e := c * (μ * (f x - F x))
        have e1 : c * (μ * (A * (f x - F x))) = A * e := by ring
        have e2 : c ^ 2 * (μ ^ 2 * (f x - F x) ^ 2) = e ^ 2 := by ring
        rw [e1, e2]
        rcases abs_choice (A * e) with q | q <;> rw [q] <;>
          nlinarith [sq_nonneg (A - e), sq_nonneg (A + e)]
      have k3 : |c * (Wx x y * (f' x - F' x) - μ * (W x y * (f x - F x)))| ≤
          |c * (Wx x y * (f' x - F' x))| + |c * (μ * (W x y * (f x - F x)))| := by
        rw [mul_sub]; exact abs_sub _ _
      calc 2 * |c * (Wx x y * (f' x - F' x) - μ * (W x y * (f x - F x)))|
          ≤ 2 * |c * (Wx x y * (f' x - F' x))| + 2 * |c * (μ * (W x y * (f x - F x)))| := by linarith
        _ ≤ _ := by linarith
    refine b1.trans ?_
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · have m1 := sq_int_mono cXy (show (-2 : ℝ) ≤ -α by linarith) (show -α ≤ α by linarith) hα2
      have m2 := sq_int_mono cWy (show (-2 : ℝ) ≤ -α by linarith) (show -α ≤ α by linarith) hα2
      have m3 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 1 / μ by positivity)
      have m4 := mul_le_mul_of_nonneg_left hE (sq_nonneg c)
      linarith
    all_goals apply Continuous.intervalIntegrable; fun_prop
  -- second piece
  have piece2 : 2 * |∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, Gn x y| ≤
      ∫ x in (-2 : ℝ)..2, ((∫ y in (-R)..R, W x y ^ 2) + B2 * f x ^ 2) := by
    rw [← swap_int cGn]
    apply abs_int_le (cont_int' cGn _ _)
    · exact (cont_int' cWs _ _).add (continuous_const.mul (cf.pow 2))
    · norm_num
    intro x
    have cWx := cont_y cW x
    have cYx := cont_y cY x
    have z1 : chi' (R - j) = 0 := (chi_zero fun q => by linarith [q.2]).2.1
    have z2 : chi' (-R - j) = 0 := (chi_zero fun q => by linarith [q.1]).2.1
    have ibp : ∫ y in (-R)..R, Gn x y = -∫ y in (-R)..R, f x * (W x y * chi'' (y - j)) := by
      have dd : ∀ y, HasDerivAt (fun y : ℝ => chi' (y - j)) (chi'' (y - j)) y := fun y => by
        have := (chi'_deriv (y - j)).comp y ((hasDerivAt_id y).sub_const (j : ℝ))
        simpa [Function.comp_def] using this
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
        (fun y _ => (h.dY x y).mul (dd y)) (by
          apply Continuous.intervalIntegrable
          fun_prop)
      simp only [Pi.mul_apply, z1, z2, mul_zero, sub_zero] at this
      rw [eq_neg_iff_add_eq_zero, ← intervalIntegral.integral_add]
      · rw [show (∫ y in (-R)..R, (Gn x y + f x * (W x y * chi'' (y - j)))) =
            f x * ∫ y in (-R)..R, (Wy x y * chi' (y - j) + W x y * chi'' (y - j)) from ?_, this, mul_zero]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [hGn]; ring
      · exact (cont_y cGn x).intervalIntegrable _ _
      · apply Continuous.intervalIntegrable; fun_prop
    rw [ibp, abs_neg]
    have b1 : 2 * |∫ y in (-R)..R, f x * (W x y * chi'' (y - j))| ≤
        ∫ y in (-R)..R, (W x y ^ 2 + f x ^ 2 * chi'' (y - j) ^ 2) := by
      apply abs_int_le
      · fun_prop
      · fun_prop
      · exact hRR
      intro y
      set A := W x y
      set e := f x * chi'' (y - j)
      have e1 : f x * (A * chi'' (y - j)) = A * e := by ring
      have e2 : f x ^ 2 * chi'' (y - j) ^ 2 = e ^ 2 := by ring
      rw [e1, e2]
      rcases abs_choice (A * e) with q | q <;> rw [q] <;>
        nlinarith [sq_nonneg (A - e), sq_nonneg (A + e)]
    refine b1.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, shift_chi'' j hR]
    · ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [split]
  have tri := abs_add_le (∫ y in (-R)..R, chi (y - j) * ∫ x in (-2 : ℝ)..2, Fn x y)
    (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, Gn x y)
  have r1 : ∫ y in (-R)..R, (1 / μ * (∫ x in (-2 : ℝ)..2, Wx x y ^ 2) + (∫ x in (-2 : ℝ)..2, W x y ^ 2)
        + P * chi (y - j) ^ 2) = 1 / μ * (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, Wx x y ^ 2) +
        (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, W x y ^ 2) + P * B := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, shift_chi j hR]
    · exact (continuous_const.mul (cont_int cXs _ _)).intervalIntegrable _ _
    · exact (cont_int cWs _ _).intervalIntegrable _ _
    · exact ((continuous_const.mul (cont_int cXs _ _)).add (cont_int cWs _ _)).intervalIntegrable _ _
    · exact (continuous_const.mul (cc.pow 2)).intervalIntegrable _ _
  have r2 : ∫ x in (-2 : ℝ)..2, ((∫ y in (-R)..R, W x y ^ 2) + B2 * f x ^ 2) =
      (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, W x y ^ 2) + B2 * P := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, hP2, swap_int cWs]
    · exact (cont_int' cWs _ _).intervalIntegrable _ _
    · exact (continuous_const.mul (cf.pow 2)).intervalIntegrable _ _
  rw [r1] at piece1
  rw [r2] at piece2
  rw [hP2]
  linarith

end H392619
end G3

section G4
open Filter MeasureTheory
open scoped ContDiff NNReal

namespace H392619

def IsSmoothTest (Ω : Set Plane) (u : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

noncomputable def rayleighQuotient (u : Plane → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ u x‖ ^ 2) / (∫ x, (u x) ^ 2)

noncomputable def dirichletEigenvalue (Ω : Set Plane) (k : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ V : Submodule ℝ (Plane → ℝ),
    Module.finrank ℝ V = k + 1 ∧ (∀ u ∈ V, IsSmoothTest Ω u) ∧
      t = sSup (rayleighQuotient '' {u ∈ (V : Set (Plane → ℝ)) | u ≠ 0})}

noncomputable def e0 : Plane := EuclideanSpace.single 0 1
noncomputable def e1 : Plane := EuclideanSpace.single 1 1

noncomputable def pU (u : Plane → ℝ) (x y : ℝ) : ℝ := u !₂[x, y]
noncomputable def pX (u : Plane → ℝ) (x y : ℝ) : ℝ := fderiv ℝ u !₂[x, y] e0
noncomputable def pY (u : Plane → ℝ) (x y : ℝ) : ℝ := fderiv ℝ u !₂[x, y] e1

lemma cont_mk : Continuous fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane) := by fun_prop

lemma path0 (x y : ℝ) : HasDerivAt (fun t => (!₂[t, y] : Plane)) e0 x := by
  have h : (fun t => (!₂[t, y] : Plane)) = fun t => !₂[0, y] + t • e0 := by
    funext t; ext i; fin_cases i <;> simp [e0]
  rw [h]
  simpa using ((hasDerivAt_id x).smul_const e0).const_add (!₂[0, y] : Plane)

lemma path1 (x y : ℝ) : HasDerivAt (fun t => (!₂[x, t] : Plane)) e1 y := by
  have h : (fun t => (!₂[x, t] : Plane)) = fun t => !₂[x, 0] + t • e1 := by
    funext t; ext i; fin_cases i <;> simp [e1]
  rw [h]
  simpa using ((hasDerivAt_id y).smul_const e1).const_add (!₂[x, 0] : Plane)

lemma smooth_dX {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    HasDerivAt (fun t => pU u t y) (pX u x y) x :=
  ((hu.differentiable (by simp) !₂[x, y]).hasFDerivAt).comp_hasDerivAt x (path0 x y)

lemma smooth_dY {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (x y : ℝ) :
    HasDerivAt (fun t => pU u x t) (pY u x y) y :=
  ((hu.differentiable (by simp) !₂[x, y]).hasFDerivAt).comp_hasDerivAt y (path1 x y)

lemma cont_fd {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (e : Plane) :
    Continuous fun p => fderiv ℝ u p e :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

lemma toTF {u : Plane → ℝ} (hu : IsSmoothTest Om u) : TF (pU u) (pX u) (pY u) := by
  obtain ⟨hs, hc, ht⟩ := hu
  have z : ∀ p, p ∉ tsupport u → u p = 0 ∧ fderiv ℝ u p = 0 := by
    intro p hp
    refine ⟨image_eq_zero_of_notMem_tsupport hp, ?_⟩
    by_contra h
    exact hp (support_fderiv_subset ℝ h)
  refine ⟨hs.continuous.comp cont_mk, (cont_fd hs e0).comp cont_mk, (cont_fd hs e1).comp cont_mk,
    smooth_dX hs, smooth_dY hs, ?_, ?_⟩
  · intro x y hxy
    have : (!₂[x, y] : Plane) ∉ tsupport u := by
      intro h
      have h2 : |x| < g y := ht h
      linarith
    obtain ⟨h1, h2⟩ := z _ this
    simp [pU, pX, pY, h1, h2]
  · obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    refine ⟨R + 1, fun x y hxy => ?_⟩
    have : (!₂[x, y] : Plane) ∉ tsupport u := by
      intro h
      have h2 := hR h
      rw [Metric.mem_closedBall, dist_zero_right] at h2
      have h3 := PiLp.norm_apply_le (!₂[x, y] : Plane) 1
      simp at h3
      linarith
    obtain ⟨h1, h2⟩ := z _ this
    simp [pU, pX, pY, h1, h2]

noncomputable def mE : ℝ × ℝ ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma mE_apply (q : ℝ × ℝ) : mE q = !₂[q.1, q.2] := rfl

lemma mE_mp : MeasurePreserving mE volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- transfer of integrals -/
lemma int_plane {F : Plane → ℝ} (hF : Continuous F) {R : ℝ}
    (h1 : ∀ x y, 2 ≤ |x| → F !₂[x, y] = 0) (h2 : ∀ x y, R ≤ |y| → F !₂[x, y] = 0) :
    ∫ p, F p = ∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, F !₂[x, y] := by
  have e : ∫ p, F p = ∫ q : ℝ × ℝ, F !₂[q.1, q.2] := by
    rw [← mE_mp.integral_comp mE.measurableEmbedding F]
    rfl
  have cG : Continuous fun q : ℝ × ℝ => F !₂[q.1, q.2] := hF.comp cont_mk
  have supp : HasCompactSupport fun q : ℝ × ℝ => F !₂[q.1, q.2] := by
    apply HasCompactSupport.intro (K := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-R) R)
      (isCompact_Icc.prod isCompact_Icc)
    rintro ⟨x, y⟩ hq
    by_contra hne
    apply hq
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc, ← abs_le]
      by_contra hx
      exact hne (h1 x y (le_of_lt (not_le.1 hx)))
    · rw [Set.mem_Icc, ← abs_le]
      by_contra hy
      exact hne (h2 x y (le_of_lt (not_le.1 hy)))
  have i : Integrable (fun q : ℝ × ℝ => F !₂[q.1, q.2]) (volume.prod volume) :=
    cG.integrable_of_hasCompactSupport supp
  rw [e, Measure.volume_eq_prod, integral_prod_symm _ i]
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only []
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    intro x hx
    rw [Function.mem_support] at hx
    have : |x| < 2 := by
      by_contra hcon
      exact hx (h1 x y (not_lt.1 hcon))
    exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩
  · intro y hy
    rw [Function.mem_support] at hy
    have : |y| < R := by
      by_contra hcon
      apply hy
      have : ∀ x, F !₂[x, y] = 0 := fun x => h2 x y (not_lt.1 hcon)
      simp [this]
    exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩

lemma norm_clm (T : Plane →L[ℝ] ℝ) : ‖T‖ ^ 2 = T e0 ^ 2 + T e1 ^ 2 := by
  set v := (InnerProductSpace.toDual ℝ Plane).symm T with hv
  have h1 : ‖v‖ = ‖T‖ := LinearIsometryEquiv.norm_map _ _
  have h2 : ∀ w, T w = inner ℝ v w := fun w => (InnerProductSpace.toDual_symm_apply).symm
  rw [← h1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h2, h2]
  simp [e0, e1, EuclideanSpace.inner_single_right]

noncomputable def fa (u v : Plane → ℝ) : ℝ :=
  ∫ p, (fderiv ℝ u p e0 * fderiv ℝ v p e0 + fderiv ℝ u p e1 * fderiv ℝ v p e1)
noncomputable def fb (u v : Plane → ℝ) : ℝ := ∫ p, u p * v p

lemma ray_eq (u : Plane → ℝ) : rayleighQuotient u = fa u u / fb u u := by
  unfold rayleighQuotient fa fb
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [norm_clm]; ring
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only []; ring

section test
variable {Ω : Set Plane} {u v w : Plane → ℝ}

lemma int_b (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) : Integrable fun p => u p * v p :=
  (hu.1.continuous.mul hv.1.continuous).integrable_of_hasCompactSupport (hu.2.1.mul_right)

lemma int_a1 (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) (e : Plane) :
    Integrable fun p => fderiv ℝ u p e * fderiv ℝ v p e :=
  ((cont_fd hu.1 e).mul (cont_fd hv.1 e)).integrable_of_hasCompactSupport
    ((hu.2.1.fderiv_apply (𝕜 := ℝ) e).mul_right)

lemma int_a (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) :
    Integrable fun p => fderiv ℝ u p e0 * fderiv ℝ v p e0 + fderiv ℝ u p e1 * fderiv ℝ v p e1 :=
  (int_a1 hu hv e0).add (int_a1 hu hv e1)

lemma test_add (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) : IsSmoothTest Ω (u + v) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_⟩
  exact (tsupport_add _ _).trans (Set.union_subset hu.2.2 hv.2.2)

lemma test_smul (c : ℝ) (hu : IsSmoothTest Ω u) : IsSmoothTest Ω (c • u) := by
  refine ⟨hu.1.const_smul c, ?_, ?_⟩
  · exact hu.2.1.smul_left (f := fun _ => c)
  · exact (tsupport_smul_subset_right (fun _ => c) u).trans hu.2.2

lemma fd_add (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) (p e : Plane) :
    fderiv ℝ (u + v) p e = fderiv ℝ u p e + fderiv ℝ v p e := by
  rw [fderiv_add (hu.1.differentiable (by simp) p) (hv.1.differentiable (by simp) p)]
  rfl

lemma fd_smul (hu : IsSmoothTest Ω u) (c : ℝ) (p e : Plane) :
    fderiv ℝ (c • u) p e = c * fderiv ℝ u p e := by
  rw [fderiv_const_smul (hu.1.differentiable (by simp) p)]
  rfl

lemma fb_comm (u v : Plane → ℝ) : fb u v = fb v u := by
  unfold fb; simp only [mul_comm]

lemma fa_comm (u v : Plane → ℝ) : fa u v = fa v u := by
  unfold fa; simp only [mul_comm]

lemma int_expand {f g h k : Plane → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (e : ∀ p, k p = f p + 2 * g p + h p) :
    ∫ p, k p = (∫ p, f p) + 2 * (∫ p, g p) + ∫ p, h p := by
  have i1 : Integrable fun p => f p + 2 * g p := hf.add (hg.const_mul 2)
  have i2 : Integrable fun p => 2 * g p := hg.const_mul 2
  simp only [e]
  rw [integral_add i1 hh, integral_add hf i2, MeasureTheory.integral_const_mul]

lemma fb_add (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) :
    fb (u + v) (u + v) = fb u u + 2 * fb u v + fb v v :=
  int_expand (int_b hu hu) (int_b hu hv) (int_b hv hv) fun p => by
    simp only [Pi.add_apply]; ring

lemma fa_add (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) :
    fa (u + v) (u + v) = fa u u + 2 * fa u v + fa v v :=
  int_expand (int_a hu hu) (int_a hu hv) (int_a hv hv) fun p => by
    simp only [fd_add hu hv]; ring

lemma fb_smul (c : ℝ) (u v : Plane → ℝ) : fb (c • u) (c • v) = c ^ 2 * fb u v := by
  unfold fb
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma fa_smul (c : ℝ) (hu : IsSmoothTest Ω u) (hv : IsSmoothTest Ω v) :
    fa (c • u) (c • v) = c ^ 2 * fa u v := by
  unfold fa
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [fd_smul hu, fd_smul hv]; ring

lemma fb_nonneg (u : Plane → ℝ) : 0 ≤ fb u u := integral_nonneg fun _ => mul_self_nonneg _

lemma fa_nonneg (u : Plane → ℝ) : 0 ≤ fa u u :=
  integral_nonneg fun _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma fb_pos (hu : IsSmoothTest Ω u) (h0 : u ≠ 0) : 0 < fb u u := by
  rcases (fb_nonneg u).lt_or_eq with h | h
  · exact h
  exfalso
  apply h0
  have h1 : (fun p => u p * u p) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => mul_self_nonneg _) (int_b hu hu)).1 h.symm
  have h2 : (fun p => u p * u p) = 0 :=
    (Continuous.ae_eq_iff_eq volume (hu.1.continuous.mul hu.1.continuous) continuous_zero).1 h1
  funext p
  exact mul_self_eq_zero.1 (congrFun h2 p)

end test

end H392619
end G4

section G5
open Filter MeasureTheory
open scoped ContDiff NNReal

namespace H392619

lemma norm_sq_toLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (hf : MemLp f 2 (volume : Measure Plane)) : ‖hf.toLp f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  have h0 : 0 ≤ ∫ p, ‖f p‖ ^ (2 : ENNReal).toReal := integral_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

section
variable {Ω : Set Plane} {u v : Plane → ℝ}

lemma memLp_u (hu : IsSmoothTest Ω u) : MemLp u 2 (volume : Measure Plane) :=
  hu.1.continuous.memLp_of_hasCompactSupport hu.2.1

lemma memLp_d (hu : IsSmoothTest Ω u) : MemLp (fderiv ℝ u) 2 (volume : Measure Plane) :=
  (hu.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hu.2.1.fderiv (𝕜 := ℝ))

lemma lin_bound {V E₁ E₂ : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : V →ₗ[ℝ] E₁) (D : V →ₗ[ℝ] E₂) (inj : Function.Injective A) :
    ∃ C, ∀ u, ‖D u‖ ≤ C * ‖A u‖ := by
  let e := LinearEquiv.ofInjective A inj
  let T : LinearMap.range A →ₗ[ℝ] E₂ := D ∘ₗ e.symm.toLinearMap
  refine ⟨‖LinearMap.toContinuousLinearMap T‖, fun u => ?_⟩
  have h1 : D u = LinearMap.toContinuousLinearMap T (e u) := by
    simp [T]
  have h2 := (LinearMap.toContinuousLinearMap T).le_opNorm (e u)
  rw [← h1] at h2
  exact h2

noncomputable def lpA {V : Submodule ℝ (Plane → ℝ)} (hV : ∀ u ∈ V, IsSmoothTest Ω u) :
    V →ₗ[ℝ] Lp ℝ 2 (volume : Measure Plane) where
  toFun u := (memLp_u (hV u.1 u.2)).toLp u.1
  map_add' u v := MemLp.toLp_add (memLp_u (hV u.1 u.2)) (memLp_u (hV v.1 v.2))
  map_smul' c u := MemLp.toLp_const_smul c (memLp_u (hV u.1 u.2))

noncomputable def lpD {V : Submodule ℝ (Plane → ℝ)} (hV : ∀ u ∈ V, IsSmoothTest Ω u) :
    V →ₗ[ℝ] Lp (Plane →L[ℝ] ℝ) 2 (volume : Measure Plane) where
  toFun u := (memLp_d (hV u.1 u.2)).toLp (fderiv ℝ u.1)
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    refine Eventually.of_forall fun p => ?_
    exact fderiv_add ((hV u.1 u.2).1.differentiable (by simp) p)
      ((hV v.1 v.2).1.differentiable (by simp) p)
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine Eventually.of_forall fun p => ?_
    exact fderiv_const_smul ((hV u.1 u.2).1.differentiable (by simp) p) c

lemma lpA_norm {V : Submodule ℝ (Plane → ℝ)} (hV : ∀ u ∈ V, IsSmoothTest Ω u) (u : V) :
    ‖lpA hV u‖ ^ 2 = fb u.1 u.1 := by
  refine (norm_sq_toLp (memLp_u (hV u.1 u.2))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Real.norm_eq_abs, sq_abs]; ring

lemma lpD_norm {V : Submodule ℝ (Plane → ℝ)} (hV : ∀ u ∈ V, IsSmoothTest Ω u) (u : V) :
    ‖lpD hV u‖ ^ 2 = fa u.1 u.1 := by
  refine (norm_sq_toLp (memLp_d (hV u.1 u.2))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [norm_clm]; ring

lemma bdd_fa {V : Submodule ℝ (Plane → ℝ)} [FiniteDimensional ℝ V]
    (hV : ∀ u ∈ V, IsSmoothTest Ω u) : ∃ C, ∀ u ∈ V, fa u u ≤ C * fb u u := by
  have inj : Function.Injective (lpA hV) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    have h1 : 0 < fb u.1 u.1 := fb_pos (hV u.1 u.2) fun h => hne (Subtype.ext h)
    rw [← lpA_norm hV, hu] at h1
    simp at h1
  obtain ⟨C, hC⟩ := lin_bound (lpA hV) (lpD hV) inj
  refine ⟨C ^ 2, fun u hu => ?_⟩
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (hC ⟨u, hu⟩) 2
  rw [mul_pow, lpA_norm hV, lpD_norm hV] at h4
  exact h4

lemma bdd_ray {V : Submodule ℝ (Plane → ℝ)} [FiniteDimensional ℝ V]
    (hV : ∀ u ∈ V, IsSmoothTest Ω u) :
    BddAbove (rayleighQuotient '' {u ∈ (V : Set (Plane → ℝ)) | u ≠ 0}) := by
  obtain ⟨C, hC⟩ := bdd_fa hV
  refine ⟨C, ?_⟩
  rintro _ ⟨u, ⟨hu, h0⟩, rfl⟩
  rw [ray_eq, div_le_iff₀ (fb_pos (hV u hu) h0)]
  exact hC u hu

lemma ray_nonneg (u : Plane → ℝ) : 0 ≤ rayleighQuotient u := by
  rw [ray_eq]; exact div_nonneg (fa_nonneg u) (fb_nonneg u)

end

def Sk (Ω : Set Plane) (k : ℕ) : Set ℝ :=
  {t : ℝ | ∃ V : Submodule ℝ (Plane → ℝ),
    Module.finrank ℝ V = k + 1 ∧ (∀ u ∈ V, IsSmoothTest Ω u) ∧
      t = sSup (rayleighQuotient '' {u ∈ (V : Set (Plane → ℝ)) | u ≠ 0})}

lemma dE_eq (Ω : Set Plane) (k : ℕ) : dirichletEigenvalue Ω k = sInf (Sk Ω k) := rfl

lemma Sk_nonneg {Ω : Set Plane} {k : ℕ} {t : ℝ} (ht : t ∈ Sk Ω k) : 0 ≤ t := by
  obtain ⟨V, -, -, rfl⟩ := ht
  apply Real.sSup_nonneg
  rintro _ ⟨u, -, rfl⟩
  exact ray_nonneg u

lemma Sk_bdd (Ω : Set Plane) (k : ℕ) : BddBelow (Sk Ω k) := ⟨0, fun _ ht => Sk_nonneg ht⟩

lemma dE_nonneg (Ω : Set Plane) (k : ℕ) : 0 ≤ dirichletEigenvalue Ω k :=
  Real.sInf_nonneg fun _ ht => Sk_nonneg ht

lemma Sk_nonempty (k : ℕ) : (Sk Om k).Nonempty := by
  have h0 : (0 : Plane) ∈ Om := by
    change |(0 : Plane) 0| < g ((0 : Plane) 1)
    simpa using g_pos 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Om_open 0 h0
  let f0 : ContDiffBump (0 : Plane) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have ht : tsupport f0 ⊆ Om := by
    rw [f0.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  let Lm : Polynomial.degreeLT ℝ (k + 1) →ₗ[ℝ] (Plane → ℝ) :=
    { toFun := fun q p => f0 p * q.1.eval (p 0)
      map_add' := fun q r => by
        funext p; simp [mul_add]
      map_smul' := fun c q => by
        funext p; simp; ring }
  have inj : Function.Injective Lm := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    apply Subtype.ext
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite (show (0 : ℝ) < ε / 4 by linarith)).mono
    intro x hx
    have h1 := congrFun hq (x • e0)
    have h2 : f0 (x • e0) = 1 := by
      apply f0.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      simp only [e0, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos hx.1]; exact hx.2.le
    have h3 : (x • e0 : Plane) 0 = x := by simp [e0]
    change f0 (x • e0) * q.1.eval ((x • e0 : Plane) 0) = 0 at h1
    rw [h2, h3, one_mul] at h1
    exact h1
  refine ⟨_, LinearMap.range Lm, ?_, ?_, rfl⟩
  · rw [LinearMap.finrank_range_of_inj inj, (Polynomial.degreeLTEquiv ℝ (k + 1)).finrank_eq]
    simp
  · rintro _ ⟨q, rfl⟩
    have e : Lm q = fun p => f0 p * q.1.eval (p 0) := rfl
    rw [e]
    refine ⟨?_, f0.hasCompactSupport.mul_right, (tsupport_mul_subset_left).trans ht⟩
    apply f0.contDiff.mul
    have : ContDiff ℝ ∞ fun p : Plane => p 0 := by fun_prop
    have h2 : ContDiff ℝ ∞ fun x : ℝ => q.1.eval x := by
      simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) q.1 ∞
    exact h2.comp this

lemma fin_dim {V : Submodule ℝ (Plane → ℝ)} {k : ℕ} (h : Module.finrank ℝ V = k + 1) :
    FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)

/-- transfer of fa, fb to coordinates -/
lemma coord {u v : Plane → ℝ} (hu : IsSmoothTest Om u) (hv : IsSmoothTest Om v) :
    ∃ R₀, ∀ R, R₀ ≤ R →
      fb u v = (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, pU u x y * pU v x y) ∧
      fa u v = (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, (pX u x y * pX v x y + pY u x y * pY v x y)) := by
  have hT := toTF hu
  obtain ⟨R₀, hR₀⟩ := hT.box
  have hvan : ∀ x y, 2 ≤ |x| → pU u x y = 0 ∧ pX u x y = 0 ∧ pY u x y = 0 := fun x y hx =>
    hT.van x y ((g_le y).trans hx)
  refine ⟨R₀, fun R hR => ⟨?_, ?_⟩⟩
  · apply int_plane (F := fun p => u p * v p) (hu.1.continuous.mul hv.1.continuous)
    · intro x y hx
      have : u !₂[x, y] = 0 := (hvan x y hx).1
      simp [this]
    · intro x y hy
      have : u !₂[x, y] = 0 := (hR₀ x y (hR.trans hy)).1
      simp [this]
  · apply int_plane (F := fun p => fderiv ℝ u p e0 * fderiv ℝ v p e0 + fderiv ℝ u p e1 * fderiv ℝ v p e1)
      (((cont_fd hu.1 e0).mul (cont_fd hv.1 e0)).add ((cont_fd hu.1 e1).mul (cont_fd hv.1 e1)))
    · intro x y hx
      have h1 : fderiv ℝ u !₂[x, y] e0 = 0 := (hvan x y hx).2.1
      have h2 : fderiv ℝ u !₂[x, y] e1 = 0 := (hvan x y hx).2.2
      simp [h1, h2]
    · intro x y hy
      have h1 : fderiv ℝ u !₂[x, y] e0 = 0 := (hR₀ x y (hR.trans hy)).2.1
      have h2 : fderiv ℝ u !₂[x, y] e1 = 0 := (hR₀ x y (hR.trans hy)).2.2
      simp [h1, h2]

/-- squares version -/
lemma coord_sq {u : Plane → ℝ} (hu : IsSmoothTest Om u) :
    ∃ R₀, ∀ R, R₀ ≤ R →
      fb u u = (∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, pU u x y ^ 2) ∧
      fa u u = (∫ y in (-R)..R, ((∫ x in (-2 : ℝ)..2, pX u x y ^ 2) +
        ∫ x in (-2 : ℝ)..2, pY u x y ^ 2)) := by
  obtain ⟨R₀, hR₀⟩ := coord hu hu
  have hT := toTF hu
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨h1, h2⟩ := hR₀ R hR
  refine ⟨?_, ?_⟩
  · rw [h1]; simp only [sq]
  · rw [h2]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [sq]
    rw [intervalIntegral.integral_add]
    · exact ((cont_x hT.cX y).mul (cont_x hT.cX y)).intervalIntegrable _ _
    · exact ((cont_x hT.cY y).mul (cont_x hT.cY y)).intervalIntegrable _ _

lemma tendsto_dE : Tendsto (dirichletEigenvalue Om) atTop atTop := by
  rw [tendsto_atTop]
  intro T
  rw [eventually_atTop]
  obtain ⟨d, P, Q, a, b, hP⟩ := poincare (1 / (|T| + 1)) (by positivity)
  refine ⟨P * Q, fun k hk => ?_⟩
  rw [dE_eq]
  apply le_csInf (Sk_nonempty k)
  rintro t ⟨V, hfin, hV, rfl⟩
  have := fin_dim hfin
  have cU : ∀ u : V, Continuous (Function.uncurry (pU u.1)) := fun u => (toTF (hV u.1 u.2)).cU
  let Lm : V →ₗ[ℝ] (Fin P × Fin Q → ℝ) :=
    { toFun := fun u ij => ∫ y in (b + (ij.2 : ℕ) * d)..(b + (ij.2 : ℕ) * d + d),
        ∫ x in (a + (ij.1 : ℕ) * d)..(a + (ij.1 : ℕ) * d + d), pU u.1 x y
      map_add' := fun u v => by
        funext ij
        simp only [Pi.add_apply]
        rw [← intervalIntegral.integral_add]
        · refine intervalIntegral.integral_congr fun y _ => ?_
          try simp only []
          rw [← intervalIntegral.integral_add]
          · rfl
          · exact (cont_x (cU u) y).intervalIntegrable _ _
          · exact (cont_x (cU v) y).intervalIntegrable _ _
        · exact (cont_int (cU u) _ _).intervalIntegrable _ _
        · exact (cont_int (cU v) _ _).intervalIntegrable _ _
      map_smul' := fun c u => by
        funext ij
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        try simp only []
        rw [← intervalIntegral.integral_const_mul]
        rfl }
  have hker : LinearMap.ker Lm ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [hfin]
    simp
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hut := hV u.1 u.2
  have hu0' : u.1 ≠ 0 := fun h => hu0 (Subtype.ext h)
  obtain ⟨R₀, hR₀⟩ := hP _ _ _ (toTF hut) (by
    intro i hi j hj
    exact congrFun (LinearMap.mem_ker.1 hu) (⟨i, hi⟩, ⟨j, hj⟩))
  obtain ⟨R₁, hR₁⟩ := coord_sq hut
  have h1 := hR₀ (max R₀ R₁) (le_max_left _ _)
  obtain ⟨h2, h3⟩ := hR₁ (max R₀ R₁) (le_max_right _ _)
  rw [← h2, ← h3] at h1
  have hb := fb_pos hut hu0'
  have h4 : T ≤ rayleighQuotient u.1 := by
    rw [ray_eq, le_div_iff₀ hb]
    have hT : T ≤ |T| + 1 := by linarith [le_abs_self T]
    have : (|T| + 1) * fb u.1 u.1 ≤ fa u.1 u.1 := by
      have h5 : 0 < |T| + 1 := by positivity
      have := mul_le_mul_of_nonneg_left h1 h5.le
      rw [← mul_assoc, mul_one_div_cancel h5.ne', one_mul] at this
      exact this
    nlinarith
  exact h4.trans (le_csSup (bdd_ray hV) ⟨u.1, ⟨u.2, hu0'⟩, rfl⟩)

end H392619
end G5

section G6
open Filter MeasureTheory
open scoped ContDiff NNReal

namespace H392619

lemma quasi_test (j : ℕ) : ∃ u : Plane → ℝ, IsSmoothTest Om u ∧ u ≠ 0 ∧
    ∀ w, IsSmoothTest Om w → 2 * |fa w u - (1 + j) * fb w u| ≤
      1 / (1 + j) * fa w w + 2 * fb w w + (1 + B2 / B) * fb u u := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set α : ℝ := Real.pi / 2 / Real.sqrt (1 + j) with hα
  obtain ⟨f, f', β, sf, cf', df, hβ, hβα, hz, hP, hE⟩ := profile (1 + j) (by linarith) α hα
  have cf := sf.continuous
  have hα2 : α ≤ 2 := by
    have := g_le j
    rwa [g_eq j le_rfl (by linarith), ← hα] at this
  set u : Plane → ℝ := fun p => f (p 0) * chi (p 1 - j) with hu
  have su : ContDiff ℝ ∞ u := by
    apply ContDiff.mul
    · exact sf.comp (by fun_prop : ContDiff ℝ ∞ fun p : Plane => p 0)
    · exact chi_smooth.comp (by fun_prop : ContDiff ℝ ∞ fun p : Plane => p 1 - j)
  set K : Set Plane := (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Plane)) ''
    (Set.Icc (-β) β ×ˢ Set.Icc (j + 1 / 8 : ℝ) (j + 3 / 8)) with hK
  have cK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image cont_mk
  have zK : ∀ p, p ∉ K → u p = 0 := by
    intro p hp
    by_contra hne
    apply hp
    have h1 : f (p 0) ≠ 0 := fun h => hne (by simp [hu, h])
    have h2 : chi (p 1 - j) ≠ 0 := fun h => hne (by simp [hu, h])
    refine ⟨(p 0, p 1), ⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_Icc, ← abs_le]
      by_contra hcon
      exact h1 (hz _ (not_le.1 hcon).le).1
    · by_contra hcon
      apply h2
      refine (chi_zero fun h => hcon ?_).1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · ext i; fin_cases i <;> simp
  have KOm : K ⊆ Om := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change |x| < g y
    rw [g_eq j (by linarith [hy.1]) (by linarith [hy.2]), ← hα]
    exact lt_of_le_of_lt (abs_le.2 hx) hβα
  have tu : IsSmoothTest Om u := by
    refine ⟨su, HasCompactSupport.intro cK zK, ?_⟩
    refine (closure_minimal ?_ cK.isClosed).trans KOm
    intro p hp
    by_contra h
    exact hp (zK p h)
  have eU : ∀ x y, pU u x y = f x * chi (y - j) := fun x y => by simp [pU, hu]
  have eX : ∀ x y, pX u x y = f' x * chi (y - j) := by
    intro x y
    refine (smooth_dX su x y).unique ?_
    simp only [eU]
    exact (df x).mul_const _
  have eY : ∀ x y, pY u x y = f x * chi' (y - j) := by
    intro x y
    refine (smooth_dY su x y).unique ?_
    simp only [eU]
    have := (chi_deriv (y - j)).comp y ((hasDerivAt_id y).sub_const (j : ℝ))
    have h2 : HasDerivAt (fun y : ℝ => chi (y - j)) (chi' (y - j)) y := by
      simpa [Function.comp_def] using this
    exact h2.const_mul _
  set P := ∫ x in (-2 : ℝ)..2, f x ^ 2 with hPd
  have hPP : P = ∫ x in (-α)..α, f x ^ 2 :=
    shrink (cf.pow 2) (by linarith) hα2 fun x hx => by simp [(hz x (by linarith)).1]
  have hP0 : 0 < P := by rw [hPP]; exact hP
  have buu : fb u u = P * B := by
    obtain ⟨R₀, hR₀⟩ := coord_sq tu
    rw [(hR₀ (max R₀ (j + 1)) (le_max_left _ _)).1]
    rw [← shift_chi j (le_max_right R₀ ((j : ℝ) + 1)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [eU, mul_pow]
    rw [intervalIntegral.integral_mul_const]
  have hB := B_pos
  have hu0 : u ≠ 0 := by
    intro h
    have h1 : fb u u = 0 := by rw [h]; simp [fb]
    rw [buu] at h1
    have : 0 < P * B := mul_pos hP0 hB
    linarith
  refine ⟨u, tu, hu0, fun w hw => ?_⟩
  obtain ⟨R₀, hR₀⟩ := coord hw tu
  obtain ⟨R₁, hR₁⟩ := coord_sq hw
  set R := max (max R₀ R₁) (j + 1) with hRd
  have hRj : (j : ℝ) + 1 ≤ R := le_max_right _ _
  obtain ⟨b1, a1⟩ := hR₀ R ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨b2, a2⟩ := hR₁ R ((le_max_right _ _).trans (le_max_left _ _))
  have hT := toTF hw
  have hR0 : -R ≤ R := by linarith
  have cX2 := cont_sq hT.cX
  have cY2 := cont_sq hT.cY
  have q := quasi hT j hα cf cf' hβ hβα hz hE hRj
  have cc : Continuous fun p : ℝ × ℝ => chi (p.2 - j) :=
    chi_smooth.continuous.comp (by fun_prop)
  have cc' : Continuous fun p : ℝ × ℝ => chi' (p.2 - j) :=
    chi'_smooth.continuous.comp (by fun_prop)
  have cA : Continuous (Function.uncurry fun x y => pX w x y * (f' x * chi (y - j)) +
      pY w x y * (f x * chi' (y - j))) := by
    have e : (Function.uncurry fun x y => pX w x y * (f' x * chi (y - j)) +
      pY w x y * (f x * chi' (y - j))) = fun p : ℝ × ℝ =>
        Function.uncurry (pX w) p * (f' p.1 * chi (p.2 - j)) +
        Function.uncurry (pY w) p * (f p.1 * chi' (p.2 - j)) := rfl
    rw [e]
    have h1 := hT.cX
    have h2 := hT.cY
    fun_prop
  have cB : Continuous (Function.uncurry fun x y => pU w x y * (f x * chi (y - j))) := by
    have e : (Function.uncurry fun x y => pU w x y * (f x * chi (y - j))) = fun p : ℝ × ℝ =>
        Function.uncurry (pU w) p * (f p.1 * chi (p.2 - j)) := rfl
    rw [e]
    have h1 := hT.cU
    fun_prop
  have eq1 : fa w u - (1 + j) * fb w u = ∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2,
      (pX w x y * (f' x * chi (y - j)) + pY w x y * (f x * chi' (y - j))
        - (1 + j) * (pU w x y * (f x * chi (y - j)))) := by
    rw [a1, b1]
    simp only [eU, eX, eY]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      try simp only []
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · exact (cont_x cA y).intervalIntegrable _ _
      · exact (continuous_const.mul (cont_x cB y)).intervalIntegrable _ _
    · exact (cont_int cA _ _).intervalIntegrable _ _
    · exact (continuous_const.mul (cont_int cB _ _)).intervalIntegrable _ _
  rw [eq1]
  refine q.trans ?_
  have hX : ∫ y in (-R)..R, ∫ x in (-2 : ℝ)..2, pX w x y ^ 2 ≤ fa w w := by
    rw [a2]
    apply intervalIntegral.integral_mono_on hR0
    · exact (cont_int cX2 _ _).intervalIntegrable _ _
    · exact ((cont_int cX2 _ _).add (cont_int cY2 _ _)).intervalIntegrable _ _
    · intro y _
      have : 0 ≤ ∫ x in (-2 : ℝ)..2, pY w x y ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
      linarith
  have e3 : P * (B + B2) = (1 + B2 / B) * fb u u := by
    rw [buu]; field_simp
  rw [← e3, b2]
  have : 0 ≤ 1 / (1 + (j : ℝ)) := by positivity
  have := mul_le_mul_of_nonneg_left hX this
  linarith

lemma fb_smul_left (c : ℝ) (u v : Plane → ℝ) : fb (c • u) v = c * fb u v := by
  unfold fb
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem not_all : ¬ (∀ Ω : Set Plane, IsOpen Ω → IsConnected Ω → HasLipschitzBoundary Ω →
      Tendsto (dirichletEigenvalue Ω) atTop atTop → ∀ N : ℝ, 0 < N →
        ∃ k : ℕ, N < dirichletEigenvalue Ω (k + 1) - dirichletEigenvalue Ω k) := by
  intro H
  have hB := B_pos
  have hB2 := B2_nonneg
  set C1 : ℝ := 1 + B2 / B with hC1
  have hC1p : 1 ≤ C1 := by
    have : 0 ≤ B2 / B := div_nonneg hB2 hB.le
    linarith
  set C : ℝ := 3 + C1 with hC
  set M : ℝ := 5 * C with hM
  obtain ⟨k, hk⟩ := H Om Om_open Om_conn Om_lip tendsto_dE (2 * M + 2) (by linarith)
  set lam := dirichletEigenvalue Om k with hlam
  have hlam0 : 0 ≤ lam := dE_nonneg _ _
  obtain ⟨t, ⟨V, hfin, hV, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (Sk_nonempty k)
    (show sInf (Sk Om k) < lam + 1 by rw [← dE_eq, ← hlam]; linarith)
  have := fin_dim hfin
  set j : ℕ := ⌈lam + M⌉₊ with hj
  have hj1 : lam + M ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < lam + M + 1 := Nat.ceil_lt_add_one (by linarith)
  set μ : ℝ := 1 + j with hμ
  have hμ1 : 1 ≤ μ := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hμ0 : 0 < μ := by linarith
  -- Rayleigh on `V`
  have hVa : ∀ v ∈ V, fa v v ≤ (μ - M) * fb v v := by
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]; simp [fa, fb]
    · have hb := fb_pos (hV v hv) h0
      have h1 : rayleighQuotient v ≤ _ := le_csSup (bdd_ray hV) ⟨v, ⟨hv, h0⟩, rfl⟩
      have h2 : rayleighQuotient v ≤ μ - M := by linarith
      rw [ray_eq, div_le_iff₀ hb] at h2
      exact h2
  obtain ⟨u, tu, hu0, hq⟩ := quasi_test j
  have hbu := fb_pos tu hu0
  have hinv : 1 / μ * μ = 1 := by field_simp
  have hinv0 : 0 ≤ 1 / μ := by positivity
  have hinv1 : 1 / μ ≤ 1 := by rw [div_le_one hμ0]; exact hμ1
  -- the cross term
  have hcross : ∀ v ∈ V, 2 * |fa v u - μ * fb v u| ≤ 3 * fb v v + C1 * fb u u := by
    intro v hv
    have h1 := hq v (hV v hv)
    have h2 := hVa v hv
    have h3 := fb_nonneg v
    have h4 : fa v v ≤ μ * fb v v := by
      have : 0 ≤ M * fb v v := by apply mul_nonneg _ h3; linarith
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 hinv0
    rw [← mul_assoc, hinv, one_mul] at h5
    linarith
  have hself : fa u u - μ * fb u u ≤ C * fb u u := by
    have h1 := hq u tu
    have h2 := le_abs_self (fa u u - μ * fb u u)
    by_contra hcon
    push Not at hcon
    have h3 : 0 < fa u u - μ * fb u u := by
      refine lt_trans ?_ hcon
      apply mul_pos _ hbu; linarith
    have h4 : 1 / μ * fa u u ≤ (fa u u - μ * fb u u) + fb u u := by
      have e : 1 / μ * fa u u = 1 / μ * (fa u u - μ * fb u u) + fb u u := by
        rw [mul_sub, ← mul_assoc, hinv]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hinv1 h3.le
      linarith
    rw [hC] at hcon
    nlinarith
  have huV : u ∉ V := by
    intro h
    have h1 := hcross u h
    have h2 := hVa u h
    have h3 := neg_abs_le (fa u u - μ * fb u u)
    rw [hM, hC] at h2
    nlinarith
  -- the bigger space
  set V' : Submodule ℝ (Plane → ℝ) := V ⊔ Submodule.span ℝ {u} with hV'
  have hV't : ∀ w ∈ V', IsSmoothTest Om w := by
    intro w hw
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact test_add (hV v hv) (test_smul c tu)
  have hfin' : Module.finrank ℝ V' = k + 1 + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {u})
    have h2 : V ⊓ Submodule.span ℝ {u} = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨hw1, hw2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw2
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply huV
        have := V.smul_mem c⁻¹ hw1
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [h2, finrank_bot, hfin, finrank_span_singleton hu0] at h1
    simpa using h1
  have hbound : ∀ v ∈ V, fa (v + u) (v + u) ≤ (μ + M) * fb (v + u) (v + u) := by
    intro v hv
    have tv := hV v hv
    have h1 := hcross v hv
    have h2 := hVa v hv
    have h3 := le_abs_self (fa v u - μ * fb v u)
    have h4 := fb_nonneg ((2 : ℝ) • v + u)
    rw [fb_add (test_smul 2 tv) tu, fb_smul, fb_smul_left] at h4
    have h5 := fb_nonneg v
    have h6 := fb_nonneg (v + u)
    rw [fa_add tv tu]
    rw [fb_add tv tu] at h6 ⊢
    set avv := fa v v
    set avu := fa v u
    set auu := fa u u
    set bvv := fb v v
    set bvu := fb v u
    set buu := fb u u
    set bw := bvv + 2 * bvu + buu with hbw
    have h7 : buu ≤ 2 * bw + 2 * bvv := by rw [hbw]; nlinarith
    have hC0 : 0 ≤ C := by linarith
    have h8 : avv + 2 * avu + auu - μ * bw ≤ -M * bvv + (3 * bvv + C1 * buu) + C * buu := by
      rw [hbw]; nlinarith
    have h9 : 3 * bvv + C1 * buu ≤ C * bvv + C * buu := by
      rw [hC]; nlinarith
    have h10 : 2 * C * buu ≤ 2 * C * (2 * bw + 2 * bvv) :=
      mul_le_mul_of_nonneg_left h7 (by linarith)
    have h11 : 0 ≤ C * bw := mul_nonneg hC0 h6
    rw [hM] at h8 ⊢
    nlinarith
  have hray : ∀ w ∈ V', w ≠ 0 → rayleighQuotient w ≤ μ + M := by
    intro w hw hw0
    have tw := hV't w hw
    rw [ray_eq, div_le_iff₀ (fb_pos tw hw0)]
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    by_cases hc : c = 0
    · rw [hc, zero_smul, add_zero]
      have := hVa v hv
      have h5 := fb_nonneg v
      have hM0 : 0 ≤ M := by linarith
      nlinarith [mul_nonneg hM0 h5]
    · have e : v + c • u = c • (c⁻¹ • v + u) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
      have tv' := test_smul c⁻¹ (hV v hv)
      rw [e, fa_smul c (test_add tv' tu) (test_add tv' tu), fb_smul]
      have := hbound _ (V.smul_mem c⁻¹ hv)
      nlinarith [sq_nonneg c]
  have hmem : sSup (rayleighQuotient '' {u ∈ (V' : Set (Plane → ℝ)) | u ≠ 0}) ∈ Sk Om (k + 1) :=
    ⟨V', hfin', hV't, rfl⟩
  have h1 : dirichletEigenvalue Om (k + 1) ≤ _ := csInf_le (Sk_bdd Om (k + 1)) hmem
  have h2 : sSup (rayleighQuotient '' {u ∈ (V' : Set (Plane → ℝ)) | u ≠ 0}) ≤ μ + M := by
    apply csSup_le
    · refine ⟨_, u, ⟨?_, hu0⟩, rfl⟩
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
      exact hray w hw hw0
  linarith

end H392619
end G6

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392619.main) :=
  H392619.not_all
