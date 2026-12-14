import OMAStatements.S_mo_355860

-- Credit: @AgenticEdge-CA
/-
Both examples use rotation by the square root of two. At stage i we have a
continuous nonnegative function fᵢ with integral below 1/4. We only increase
these functions. The final set K(t) consists of points where every fᵢ is at
most t, for a suitable threshold between 1 and 2.

For the two endpoints, each increment g satisfies Aₙ g ≤ g + δ for every
starting point and every time, with summable errors. From a point in K(t)
the tails therefore have uniformly small averages. Continuous cutoffs of
the finite stages recover the lower bound on visiting frequency.

For the interval, instead freeze long initial orbit segments at high
frequency, then exclude most points of a much longer segment. The increments
of the running averages tend to zero, giving every intermediate limit.
-/
open Set Filter Topology MeasureTheory OMA.S_mo_355860
noncomputable section
namespace Rot

abbrev X := UnitAddCircle
local instance prob : IsProbabilityMeasure (volume : Measure X) :=
  ⟨by simp [X, UnitAddCircle, AddCircle.measure_univ]⟩

def a : ℝ := Real.sqrt 2
lemma irr : Irrational a := irrational_sqrt_two
def u : X := a
def T (x : X) := x + u
def A (n : ℕ) (x : X) (f : X → ℝ) := birkhoffAverage ℝ T f (n+1) x
def I (f : X → ℝ) := ∫ x, f x
def ind (C : Set X) := C.indicator fun _ => (1 : ℝ)
def V (C : Set X) := (volume C).toReal

lemma dense : DenseRange (fun i : ℤ => i • u) :=
  AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irr)

lemma it (n : ℕ) (x : X) : T^[n] x = x + n • u := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, T, succ_nsmul, add_assoc]

lemma formula (n : ℕ) (x : X) (f : X → ℝ) :
    A n x f = (∑ i ∈ Finset.range (n+1), f (x + i • u)) / ((n : ℝ)+1) := by
  simp [A, birkhoffAverage, birkhoffSum, it, div_eq_inv_mul]

lemma monoA {f g : X → ℝ} (n : ℕ) (x : X)
    (h : ∀ i ≤ n, f (x + i • u) ≤ g (x + i • u)) : A n x f ≤ A n x g := by
  rw [formula, formula]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i hi => h i (by simpa using hi)) (by positivity)

lemma constA (n : ℕ) (x : X) (r : ℝ) : A n x (fun _ => r) = r := by
  rw [formula, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma addA (n : ℕ) (x : X) (f g : X → ℝ) :
    A n x (fun y => f y + g y) = A n x f + A n x g := by
  simp [formula, Finset.sum_add_distrib, add_div]

lemma mulA (n : ℕ) (x : X) (c : ℝ) (f : X → ℝ) :
    A n x (fun y => c * f y) = c * A n x f := by
  simp [formula, ← Finset.mul_sum, mul_div_assoc]

lemma contA (n : ℕ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => A n x f) := by
  simp only [formula]
  fun_prop

lemma intA (n : ℕ) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, A n x f) = I f := by
  simp only [formula]
  rw [integral_div, integral_finsetSum]
  · simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, I]
    field_simp
  · exact fun i _ => (hf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma shift (f : X → ℝ) (hf : Continuous f) (z : ℤ) :
    Tendsto (fun n => A n (z • u) f - A n 0 f) atTop (𝓝 0) := by
  have step (x : X) : Tendsto (fun n => A n (x+u) f - A n x f) atTop (𝓝 0) :=
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ
      (isCompact_range hf).isBounded T x).comp (tendsto_add_atTop_nat 1)
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    simpa [add_smul, add_sub_add_comm, sub_add_sub_cancel] using (step ((i : ℤ) • u)).add ih
  | pred i ih =>
    have h := step ((-(i : ℤ)-1) • u)
    rw [sub_smul, one_smul, sub_add_cancel] at h
    simpa [sub_smul, sub_sub_sub_cancel_left] using ih.sub h

lemma integ {f : X → ℝ} (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- Compare all starting points to zero using finitely many translates.
-- The spatial integral of the averages is independent of time.
lemma uniform {f : X → ℝ} (hf : Continuous f) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ x, |A n x f - I f| < e := by
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (e/5) (by positivity)
  have cover : univ ⊆ ⋃ z : ℤ, Metric.ball (z • u) d := by
    intro x _
    obtain ⟨z, hz⟩ := dense.exists_mem_open (Metric.isOpen_ball (x := x))
      ⟨x, Metric.mem_ball_self hd⟩
    exact mem_iUnion.mpr ⟨z, by simpa [Metric.mem_ball, dist_comm] using hz⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) cover
  have ev : ∀ᶠ n in atTop, ∀ z ∈ s, |A n (z • u) f - A n 0 f| < e/5 :=
    s.eventually_all.mpr fun z _ => by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (shift f hf z) (e/5) (by positivity))
  filter_upwards [ev] with n hn
  have b (x : X) : |A n x f - A n 0 f| ≤ 2*e/5 := by
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨h, hx⟩ := mem_iUnion.mp hz
    have c (i : ℕ) : |f (x + i • u) - f (z • u + i • u)| < e/5 := by
      rw [← Real.dist_eq]
      exact hd' (by rw [dist_add_right]; exact hx)
    have l := monoA n x (f := f) (g := fun y => f (y - x + z • u) + e/5)
      (fun i _ => by rw [add_sub_cancel_left, add_comm (i • u)]; linarith [(abs_lt.mp (c i)).2])
    have r := monoA n x (f := fun y => f (y - x + z • u)) (g := fun y => f y + e/5)
      (fun i _ => by rw [add_sub_cancel_left, add_comm (i • u)]; linarith [(abs_lt.mp (c i)).1])
    have eq : A n x (fun y => f (y - x + z • u)) = A n (z • u) f := by
      simp [formula, add_comm _ (z • u)]
    rw [addA, constA, eq] at l
    rw [addA, constA, eq] at r
    exact abs_le.mpr (by constructor <;> linarith [(abs_lt.mp (hn z h)).1, (abs_lt.mp (hn z h)).2])
  have l := integral_mono (μ := volume) (integrable_const (A n 0 f - 2*e/5))
    (integ (contA n hf)) (fun x => by linarith [(abs_le.mp (b x)).1])
  have r := integral_mono (μ := volume) (integ (contA n hf))
    (integrable_const (A n 0 f + 2*e/5)) (fun x => by linarith [(abs_le.mp (b x)).2])
  simp only [integral_const, probReal_univ, one_smul, intA n hf] at l r
  intro x
  exact abs_lt.mpr (by constructor <;> linarith [(abs_le.mp (b x)).1, (abs_le.mp (b x)).2])

lemma intInd {C : Set X} (h : MeasurableSet C) : I (ind C) = V C :=
  integral_indicator_one h

lemma intgInd {C : Set X} (h : MeasurableSet C) : Integrable (ind C) volume :=
  (integrable_const (1 : ℝ)).indicator h

lemma ib (C : Set X) (x : X) : ind C x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : x ∈ C <;> simp [ind, h]

lemma upperFun {C : Set X} (hC : IsClosed C) {r : ℝ} (hr : V C < r) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      EqOn f 1 C ∧ I f < r := by
  have hr' : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  obtain ⟨U, sub, op, lt⟩ := C.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal r)
    ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal hr'.le]; exact hr))
  obtain ⟨f, h0, h1, hf⟩ := exists_continuous_zero_one_of_isClosed op.isClosed_compl
    hC (disjoint_left.mpr fun x hx hx' => hx (sub hx'))
  refine ⟨f, f.continuous, hf, h1, lt_of_le_of_lt
    (integral_mono (integ f.continuous) (intgInd op.measurableSet) ?_) ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · simpa [ind, hx] using (hf x).2
    · simp [ind, hx, h0 (show x ∈ Uᶜ from hx)]
  · change I (ind U) < r
    rw [intInd op.measurableSet]
    simpa [V, ENNReal.toReal_ofReal hr'.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr lt

lemma upper {C : Set X} (hC : IsClosed C) {r : ℝ} (hr : V C < r) :
    ∀ᶠ n in atTop, ∀ x, A n x (ind C) < r := by
  obtain ⟨f, hf, hb, h1, hi⟩ := upperFun hC hr
  filter_upwards [uniform hf (sub_pos.mpr hi)] with n hn
  intro x
  refine lt_of_le_of_lt (monoA n x (g := f) ?_) (by linarith [(abs_lt.mp (hn x)).2])
  intro i _
  by_cases h : x + i • u ∈ C
  · simp [ind, h, h1 h]
  · simpa [ind, h] using (hb (x + i • u)).1

local instance nullPt : NullSingletonClass (volume : Measure X) :=
  ⟨fun x => by rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; norm_num⟩

lemma bump {S P : Set X} (hs : S.Finite) (hp : P.Finite) (hd : Disjoint S P)
    {r : ℝ} (hr : 0 < r) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      S ⊆ interior {x | f x = 1} ∧ EqOn f 0 P ∧ I f < r := by
  obtain ⟨U, sub, op, lt⟩ := S.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal r)
    (by rw [hs.countable.measure_zero]; exact ENNReal.ofReal_pos.mpr hr)
  obtain ⟨W, ow, sw, hw⟩ := normal_exists_closure_subset hs.isClosed
    (op.inter hp.isClosed.isOpen_compl) (show S ⊆ U ∩ Pᶜ from fun _ h =>
      ⟨sub h, fun h' => disjoint_left.mp hd h h'⟩)
  obtain ⟨f, h0, h1, hf⟩ := exists_continuous_zero_one_of_isClosed
    (op.inter hp.isClosed.isOpen_compl).isClosed_compl isClosed_closure
    (disjoint_left.mpr fun x hx hx' => hx (hw hx'))
  refine ⟨f, f.continuous, hf, sw.trans (interior_maximal
    (fun x hx => h1 (subset_closure hx)) ow), fun x hx => h0
      (show x ∈ (U ∩ Pᶜ)ᶜ from fun hx' => hx'.2 hx), ?_⟩
  refine lt_of_le_of_lt (integral_mono (integ f.continuous) (intgInd op.measurableSet) ?_) ?_
  · intro x
    by_cases hx : x ∈ U
    · simpa [ind, hx] using (hf x).2
    · simp [ind, hx, h0 (show x ∈ (U ∩ Pᶜ)ᶜ from fun h => hx h.1)]
  · change I (ind U) < r
    rw [intInd op.measurableSet]
    simpa [V, ENNReal.toReal_ofReal hr.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr lt

def future (P : Set X) := ⋃ i : ℕ, (fun x => x + i • u) '' P

lemma avgBound {f : X → ℝ} {b : ℝ} (h : ∀ y, f y ≤ b) (n : ℕ) (x : X) :
    A n x f ≤ b := (monoA n x (g := fun _ => b) (fun _ _ => h _)).trans_eq (constA n x b)

-- Build a function of height k with average excess bounded by 1 + k*r.
-- For the next layer start with a bump b whose long averages are small.
-- The induction hypothesis gives a plateau of height k around the finitely
-- many short backward translates of S. Trim b so that a short orbit can
-- see the new bump only if its starting point already lies on the plateau.
lemma layer (k : ℕ) {S P : Set X} (hs : S.Finite) (hp : P.Finite)
    (hd : Disjoint S (future P)) {r : ℝ} (hr : 0 < r) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0:ℝ) k) ∧
      S ⊆ interior {x | f x = k} ∧ EqOn f 0 P ∧ I f < r ∧
      ∀ n x, A n x f ≤ f x + 1 + (k : ℝ)*r := by
  induction k generalizing S r with
  | zero =>
    refine ⟨fun _ => 0, continuous_const, by simp, by simp, by simp [EqOn],
      by simpa [I] using hr, ?_⟩
    simp [constA]
  | succ k ih =>
    have d : Disjoint S P := hd.mono_right (by
      intro x hx
      unfold future
      exact mem_iUnion.mpr ⟨0, x, hx, by simp⟩)
    obtain ⟨b, cb, bb, sb, pb, ib⟩ := bump hs hp d (show 0 < r/2 by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (uniform cb (show 0 < r - I b by linarith))
    let D := ⋃ i ∈ Finset.range (N+1), (fun x => x - i • u) '' S
    have fd : D.Finite := (Finset.range (N+1)).finite_toSet.biUnion fun i _ => hs.image _
    have dd : Disjoint D (future P) := by
      rw [disjoint_left]
      intro x hx h
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨_, y, hy, rfl⟩ := mem_iUnion.mp hi
      obtain ⟨j, z, hz, e⟩ := mem_iUnion.mp h
      exact disjoint_left.mp hd hy (mem_iUnion.mpr ⟨j+i, z, hz, by
        change z + (j+i) • u = y
        change z + j • u = y - i • u at e
        rw [add_smul, ← add_assoc, e, sub_add_cancel]⟩)
    obtain ⟨f, cf, bf, sf, pf, iF, af⟩ := ih fd dd (show 0 < r/2 by positivity)
    let W := interior {x | f x = k}
    let U := ⋂ i ∈ Finset.range (N+1), (fun y => y - i • u) ⁻¹' W
    have ou : IsOpen U := isOpen_biInter_finset fun i _ =>
      isOpen_interior.preimage (continuous_id.sub continuous_const)
    have su : S ⊆ U := fun y hy => mem_iInter₂.mpr fun i hi =>
      sf (mem_iUnion₂.mpr ⟨i, hi, y, hy, rfl⟩)
    obtain ⟨c, cc, sc, ic⟩ := exists_continuous_zero_one_of_isClosed
      ou.isClosed_compl hs.isClosed (disjoint_left.mpr fun y h h' => h (su h'))
    let g := fun y => min (b y) (2 * c y)
    have cg : Continuous g := cb.min (continuous_const.mul c.continuous)
    have bg (y) : 0 ≤ g y := le_min (bb y).1 (by have := (ic y).1; positivity)
    have gb (y) : g y ≤ b y := min_le_left ..
    have sg : S ⊆ interior {x | g x = 1} := by
      intro y hy
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp (sb hy),
        c.continuous.continuousAt (lt_mem_nhds (show (1:ℝ)/2 < c y by
          have hh : c y = 1 := sc hy
          linarith))] with z hz hz'
      change b z = 1 at hz
      change (1:ℝ)/2 < c z at hz'
      exact (min_eq_left (by linarith : b z ≤ 2 * c z)).trans hz
    refine ⟨fun y => f y + g y, cf.add cg, fun y => ⟨add_nonneg (bf y).1 (bg y),
      by push_cast; linarith [(bf y).2, gb y, (bb y).2]⟩, ?_, ?_, ?_, ?_⟩
    · intro y hy
      have sy : y ∈ D := mem_iUnion₂.mpr ⟨0, by simp, y, hy, by simp⟩
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp (sf sy),
        mem_interior_iff_mem_nhds.mp (sg hy)] with z h1 h2
      exact (congrArg₂ (· + ·) (show f z = k from h1) (show g z = 1 from h2)).trans
        (Nat.cast_succ k).symm
    · intro y hy
      have p : f y = 0 := pf hy
      have q : b y = 0 := pb hy
      change f y + g y = 0
      linarith [bg y, gb y]
    · unfold I at *
      rw [integral_add (integ cf) (integ cg)]
      linarith [integral_mono (integ cg) (integ cb) gb]
    · intro n x
      push_cast
      by_cases h : f x = k
      · have B := avgBound (f := fun y => f y + g y) (b := (k : ℝ)+1)
          (fun y => by linarith [(bf y).2, gb y, (bb y).2]) n x
        nlinarith [bg x, Nat.cast_nonneg (α := ℝ) k]
      have l : A n x g ≤ r := by
        by_cases m : N ≤ n
        · exact (monoA n x (g := b) fun i _ => gb _).trans
            (by linarith [(abs_lt.mp (hN n m x)).2])
        · refine (monoA n x (g := fun _ => r) ?_).trans_eq (constA n x r)
          intro i hi
          have out : x + i • u ∈ Uᶜ := by
            intro hh
            have hh' : x + i • u - i • u ∈ W :=
              mem_iInter₂.mp hh i (Finset.mem_range.mpr (by omega))
            rw [add_sub_cancel_right] at hh'
            exact h (interior_subset (s := {y | f y = k}) hh')
          have z : c (x + i • u) = 0 := cc out
          exact (min_le_right _ _).trans (by rw [z]; linarith)
      rw [addA]
      nlinarith [af n x, bg x, Nat.cast_nonneg (α := ℝ) k]

-- Rescaling a tall stack makes both the integral and average excess small.
lemma peak {S P : Set X} (hs : S.Finite) (hp : P.Finite)
    (hd : Disjoint S (future P)) {e : ℝ} (he : 0 < e) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x ∈ S, 2 ≤ g x) ∧ EqOn g 0 P ∧ I g < e ∧
      ∀ n x, A n x g ≤ g x + e := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4/e)
  have h : 4 < (k : ℝ)*e := (div_lt_iff₀ he).mp hk
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  obtain ⟨f, cf, bf, sf, pf, iF, af⟩ := layer k hs hp hd (show 0 < e/4 by positivity)
  refine ⟨fun y => (2/k)*f y, continuous_const.mul cf, fun y =>
    mul_nonneg (by positivity) (bf y).1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have z : f y = k := interior_subset (s := {x | f x = k}) (sf hy)
    change 2 ≤ 2 / (k:ℝ) * f y
    rw [z, div_mul_cancel₀ _ hk'.ne']
  · intro y hy
    simp [pf hy]
  · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hk' : 0 < k)
    unfold I at *
    rw [integral_const_mul, div_mul_eq_mul_div, div_lt_iff₀ hk']
    nlinarith
  · intro n x
    rw [mulA]
    field_simp
    nlinarith [af n x]

lemma fresh {U P : Set X} (ho : IsOpen U) (h : U.Nonempty) (hp : P.Countable) :
    ∃ x ∈ U, x ∉ P := by
  apply not_subset_iff_exists_mem_notMem.mp
  intro hs
  exact (ho.measure_pos volume h).not_ge ((measure_mono hs).trans_eq (hp.measure_zero _))

def orb (m : ℕ) := (fun i : ℕ => i • u) '' Iic m

lemma finiteOrb (m : ℕ) : (orb m).Finite := (finite_Iic m).image _

def eps (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)

lemma ep (k : ℕ) : 0 < eps k := by unfold eps; positivity

lemma et : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma makePeak (b : Bool) (k : ℕ) {U P : Set X} (ho : IsOpen U) (h : U.Nonempty)
    (hp : P.Finite) {e : ℝ} (he : 0 < e) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∃ x ∈ U, 2 ≤ g x) ∧ EqOn g 0 P ∧ I g < e ∧
      (b = true → ∀ n x, A n x g ≤ g x + e) ∧
      (b = false → ∃ n ≥ k, ∀ C : Set X, (∀ y ∈ C, g y < 2) → A n 0 (ind C) < eps k) := by
  have count : (future P).Countable := countable_iUnion fun i => hp.countable.image _
  obtain ⟨x, hx, xp⟩ := fresh ho h count
  cases b with
  | true =>
    obtain ⟨g, cg, bg, sg, pg, ig, ag⟩ := peak (finite_singleton x) hp
      (disjoint_singleton_left.mpr xp) he
    exact ⟨g, cg, bg, ⟨x, hx, sg x rfl⟩, pg, ig, fun _ => ag, by simp⟩
  | false =>
    have vp : V P < eps k := by simpa [V, hp.countable.measure_zero] using ep k
    obtain ⟨m, hm, am⟩ := ((eventually_ge_atTop k).and (upper hp.isClosed vp)).exists
    let S := insert x (orb m) \ P
    have fs : S.Finite := ((finiteOrb m).insert x).sdiff
    obtain ⟨f, cf, bf, sf, pf, iF⟩ := bump fs hp disjoint_sdiff_left
      (show 0 < e/2 by positivity)
    have hh (y) (hy : y ∈ S) : f y = 1 := interior_subset (s := {z | f z = 1}) (sf hy)
    have nx : x ∉ P := fun hx' => xp (by unfold future; exact mem_iUnion.mpr ⟨0, x, hx', by simp⟩)
    refine ⟨fun y => 2 * f y, continuous_const.mul cf, fun y =>
      mul_nonneg (by norm_num) (bf y).1, ⟨x, hx, by simp [hh x ⟨mem_insert _ _, nx⟩]⟩,
      fun y hy => by simp [pf hy], ?_, by simp, fun _ => ⟨m, hm, ?_⟩⟩
    · unfold I at *
      rw [integral_const_mul]
      linarith
    · intro C hC
      refine lt_of_le_of_lt (monoA m 0 (g := ind P) ?_) (am 0)
      intro i hi
      rw [zero_add]
      by_cases hc : i • u ∈ C
      · have p : i • u ∈ P := by
          by_contra nh
          have w := hC _ hc
          change 2 * f (i • u) < 2 at w
          rw [hh (i • u) ⟨mem_insert_of_mem _ ⟨i, hi, rfl⟩, nh⟩] at w
          linarith
        simp [ind, hc, p]
      · simpa [ind, hc] using (ib P (i • u)).1

open TopologicalSpace

abbrev Req := countableBasis X × ℚ × ℕ
def win (r d : ℝ) (f : X → ℝ) (x : X) := max 0 (min 1 ((r - f x) / d))

lemma wc {f : X → ℝ} (hf : Continuous f) (r d : ℝ) :
    Continuous (win r d f) := by unfold win; fun_prop

structure Stage where
  f : X → ℝ
  c : Continuous f
  pos : ∀ x, 0 ≤ f x
  small : I f < 1/4
  p : Set X
  fin : p.Finite
  fix : 0 ∈ p
  zero : f 0 = 0

-- Each request specifies a basic open set, a rational level and a time
-- bound. Freeze two points below the level whenever possible and put a
-- peak somewhere in the open set. The last two clauses distinguish the
-- endpoint construction from the oscillating one.
def Step (b : Bool) (i : ℕ) (R : Req) (s t : Stage) : Prop :=
  s.f ≤ t.f ∧ s.p ⊆ t.p ∧ EqOn t.f s.f s.p ∧
  (∃ x ∈ R.1.val, 2 ≤ t.f x) ∧
  ((∃ x ∈ R.1.val, s.f x < (R.2.1 : ℝ)) →
    ∃ x ∈ R.1.val, ∃ y ∈ R.1.val, x ≠ y ∧ x ∈ t.p ∧ y ∈ t.p ∧
      t.f x < (R.2.1 : ℝ) ∧ t.f y < (R.2.1 : ℝ)) ∧
  (b = true → ∀ n x, A n x t.f ≤ A n x s.f + t.f x - s.f x + eps i - eps (i+1)) ∧
  (b = false →
    (∃ m ≥ R.2.2, orb m ⊆ t.p ∧ I (win R.2.1 (eps R.2.2) s.f) - eps R.2.2 <
      A m 0 (win R.2.1 (eps R.2.2) s.f) ∧ EqOn t.f s.f (orb m)) ∧
    (∃ n ≥ R.2.2, ∀ C : Set X, (∀ y ∈ C, t.f y < 2) → A n 0 (ind C) < eps R.2.2))

lemma extend (b : Bool) (i : ℕ) (R : Req) (s : Stage) : ∃ t, Step b i R s t := by
  rcases R with ⟨⟨U, hU⟩, r, k⟩
  have ho := isOpen_of_mem_countableBasis hU
  obtain ⟨m, hm, am⟩ := ((eventually_ge_atTop k).and
    (uniform (wc s.c r (eps k)) (ep k))).exists
  obtain ⟨Q, fq, hQ⟩ : ∃ Q : Set X, Q.Finite ∧
      ((∃ x ∈ U, s.f x < r) → ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x ∈ Q ∧ y ∈ Q ∧
        s.f x < r ∧ s.f y < r) := by
    by_cases h : ∃ x ∈ U, s.f x < r
    · obtain ⟨x, hx, fx⟩ := h
      obtain ⟨y, ⟨hy, fy⟩, ne⟩ := fresh (ho.inter (isOpen_lt s.c (continuous_const (y := (r:ℝ)))))
        ⟨x, hx, fx⟩ (countable_singleton x)
      exact ⟨{x,y}, by simp, fun _ => ⟨x,hx,y,hy,Ne.symm ne,by simp,by simp,fx,fy⟩⟩
    · exact ⟨∅, finite_empty, fun h' => (h h').elim⟩
  let P := s.p ∪ Q ∪ orb m
  have fp : P.Finite := (s.fin.union fq).union (finiteOrb m)
  have dp : 0 < eps i - eps (i+1) := by
    unfold eps
    push_cast
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  obtain ⟨g, cg, bg, ⟨x,hx,gx⟩, pg, ig, ag, lo⟩ := makePeak b k ho
    (nonempty_of_mem_countableBasis hU) fp (lt_min dp (sub_pos.mpr s.small))
  have eg (y) (hy : y ∈ P) : s.f y + g y = s.f y := by simp [pg hy]
  have zp : (0:X) ∈ P := Or.inl (Or.inl s.fix)
  have small : I (fun y => s.f y + g y) < 1/4 := by
    have hh := (lt_min_iff.mp ig).2
    unfold I at *
    rw [integral_add (integ s.c) (integ cg)]
    linarith
  refine ⟨⟨fun y => s.f y + g y, s.c.add cg, fun y => add_nonneg (s.pos y) (bg y),
    small, P, fp, zp, (eg 0 zp).trans s.zero⟩, ?_⟩
  unfold Step
  dsimp only
  refine ⟨fun y => le_add_of_nonneg_right (bg y), fun y hy => Or.inl (Or.inl hy),
    fun y hy => eg y (Or.inl (Or.inl hy)), ⟨x, hx, by linarith [s.pos x]⟩, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨y,hy,z,hz,ne,py,pz,fy,fz⟩ := hQ h
    have qy : y ∈ P := Or.inl (Or.inr py)
    have qz : z ∈ P := Or.inl (Or.inr pz)
    exact ⟨y,hy,z,hz,ne,qy,qz,by rwa [eg y qy],by rwa [eg z qz]⟩
  · intro hb n y
    rw [addA]
    linarith [(ag hb n y).trans (add_le_add_right (min_le_left _ _) _)]
  · intro hb
    obtain ⟨n,hn,an⟩ := lo hb
    exact ⟨⟨m,hm,fun _ h => Or.inr h, by linarith [(abs_lt.mp (am 0)).1],
      fun y hy => eg y (Or.inr hy)⟩, n,hn,fun C hc => an C fun y hy =>
        by linarith [hc y hy, s.pos y]⟩

structure Chain (b : Bool) where
  s : ℕ → Stage
  step : ∀ i, ∃ R, Step b i R (s i) (s (i+1))
  all : ∀ R, ∃ i, Step b i R (s i) (s (i+1))

lemma baseExists : Nonempty (countableBasis X) := by
  obtain ⟨U,hU,_⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (mem_univ (0:X)) isOpen_univ
  exact ⟨⟨U,hU⟩⟩

def build (b : Bool) : Chain b := by
  classical
  haveI := baseExists
  have := (countable_countableBasis X).to_subtype
  let R := Classical.choose (exists_surjective_nat Req)
  have onto : Function.Surjective R := Classical.choose_spec (exists_surjective_nat Req)
  let init : Stage := ⟨fun _ => 0, continuous_const, by simp, by norm_num [I],
    {0}, finite_singleton _, rfl, rfl⟩
  let s : ℕ → Stage := Nat.rec init fun i st => Classical.choose (extend b i (R i) st)
  have st (i) : Step b i (R i) (s i) (s (i+1)) :=
    Classical.choose_spec (extend b i (R i) (s i))
  refine ⟨s, fun i => ⟨_, st i⟩, fun r => ?_⟩
  obtain ⟨i, rfl⟩ := onto r
  exact ⟨i, st i⟩

namespace Chain
variable {b : Bool} (c : Chain b)
def K (r : ℝ) := {x | ∀ i, (c.s i).f x ≤ r}

lemma inc : Monotone (fun i => (c.s i).f) :=
  monotone_nat_of_le_succ fun i => (c.step i).choose_spec.1

lemma pin {i : ℕ} {x : X} (h : x ∈ (c.s i).p) {j : ℕ} (hj : i ≤ j) :
    x ∈ (c.s j).p ∧ (c.s j).f x = (c.s i).f x := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ j _ ih =>
    have d := (c.step j).choose_spec
    exact ⟨d.2.1 ih.1, (d.2.2.1 ih.1).trans ih.2⟩

lemma kept {i : ℕ} {x : X} {r : ℝ} (h : x ∈ (c.s i).p) (l : (c.s i).f x ≤ r) :
    x ∈ c.K r := by
  intro j
  rcases le_total j i with hj|hj
  · exact (c.inc hj x).trans l
  · exact (c.pin h hj).2.le.trans l

lemma closed (r : ℝ) : IsClosed (c.K r) := by
  simp only [K, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (c.s i).c continuous_const

lemma nest : Monotone c.K := fun _ _ h _ hx i => (hx i).trans h

lemma holes {t : ℝ} (ht : t < 2) : Dense (c.K t)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  obtain ⟨W,hw,_,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx ho
  obtain ⟨i,st⟩ := c.all (⟨W,hw⟩,0,0)
  obtain ⟨y,hy,ly⟩ := st.2.2.2.1
  exact ⟨y, sub hy, fun hh => ht.not_ge (ly.trans (hh (i+1)))⟩

lemma mass {t : ℝ} (ht : 1 < t) : 0 < V (c.K t) := by
  by_contra! h
  obtain ⟨f, cf, bf, hf, fi⟩ := upperFun (c.closed t) (show V (c.K t) < 1/4 by linarith)
  let D (i : ℕ) := {y | (c.s i).f y ≤ t}
  have dec : Antitone D := fun _ _ hij y hy => (c.inc hij y).trans hy
  have cl (i) : IsClosed (D i) := isClosed_le (c.s i).c continuous_const
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact' dec.directed_ge
    (fun i => (cl i).isCompact) cl (U := {y | 1/2 < f y}) (by
      intro x hx
      have eq : f x = 1 := hf (show x ∈ c.K t from fun j => mem_iInter.mp hx j)
      exact (isOpen_lt continuous_const cf).mem_nhds (by change 1/2 < f x; linarith))
  have l := integral_mono (μ := volume) (integrable_const (1/2 : ℝ))
    (integ (cf.add (c.s i).c)) (by
      intro x
      change 1/2 ≤ f x + (c.s i).f x
      by_cases hx : x ∈ D i
      · exact (show 1/2 < f x from hi hx).le.trans (le_add_of_nonneg_right ((c.s i).pos x))
      · have hh : ¬ (c.s i).f x ≤ t := hx
        linarith [(bf x).1])
  simp only [Pi.add_apply] at l
  rw [integral_const, probReal_univ, one_smul, integral_add (integ cf) (integ (c.s i).c)] at l
  change 1/2 ≤ I f + I (c.s i).f at l
  linarith [(c.s i).small]

def Thick (t : ℝ) : Prop :=
  ∀ U ∈ countableBasis X, (∃ x ∈ U, x ∈ c.K t) →
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x ∈ c.K t ∧ y ∈ c.K t

-- Avoid discontinuities of the volume and of each basic open set's
-- intersection test. Every open set meeting K(t) then meets an earlier
-- sublevel, so its request supplied two permanent points in K(t).
lemma threshold : ∃ t : ℝ, 1 < t ∧ t < 2 ∧ c.Thick t ∧
    ∀ l < V (c.K t), ∃ r < t, l < V (c.K r) := by
  classical
  have := (countable_countableBasis X).to_subtype
  let d (U : countableBasis X) (t : ℝ) : ℝ :=
    if ∃ x ∈ U.val, x ∈ c.K t then 1 else 0
  have md (U) : Monotone (d U) := by
    intro r t h
    unfold d
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨x,hx,hx'⟩ := h1
      exact (h2 ⟨x,hx,c.nest h hx'⟩).elim
    · exact zero_le_one
    · exact le_rfl
  have mv : Monotone (fun t => V (c.K t)) :=
    fun _ _ h => measureReal_mono (c.nest h)
  have count := mv.countable_not_continuousAt.union
    (countable_iUnion fun U => (md U).countable_not_continuousAt)
  obtain ⟨t, ⟨ht, ht'⟩, good⟩ := dense_iff_inter_open.mp (count.dense_compl ℝ)
    (Ioo 1 2) isOpen_Ioo (by exact ⟨3/2, by norm_num, by norm_num⟩)
  have approx (f : ℝ → ℝ) (hf : ContinuousAt f t) (l : ℝ) (hl : l < f t) :
      ∃ r < t, l < f r := by
    have ev : ∀ᶠ r in 𝓝[<] t, l < f r :=
      (hf.continuousWithinAt (s := Iio t)).eventually (lt_mem_nhds hl)
    exact (eventually_mem_nhdsWithin.and ev).exists
  refine ⟨t,ht,ht',?_,fun l hl => approx _ (by
    by_contra hn
    exact good (Or.inl hn)) l hl⟩
  intro U hU hit
  let W : countableBasis X := ⟨U,hU⟩
  have cont : ContinuousAt (d W) t := by
    by_contra hn
    exact good (Or.inr (mem_iUnion.mpr ⟨W,hn⟩))
  obtain ⟨r,hr,h⟩ := approx _ cont 0 (by unfold d; rw [if_pos hit]; exact zero_lt_one)
  have hr' : ∃ x ∈ U, x ∈ c.K r := by
    by_contra hn
    simp [d, W, hn] at h
  obtain ⟨x,hx,hx'⟩ := hr'
  obtain ⟨q,rq,qt⟩ := exists_rat_btwn hr
  obtain ⟨i,st⟩ := c.all (W,q,0)
  obtain ⟨y,hy,z,hz,ne,py,pz,fy,fz⟩ :=
    st.2.2.2.2.1 ⟨x,hx,lt_of_le_of_lt (hx' i) rq⟩
  exact ⟨y,hy,z,hz,ne,c.kept py (fy.trans qt).le,c.kept pz (fz.trans qt).le⟩

end Chain

-- Refine the nth separating test on each cell of the current partition.
-- If the test is constant there, choose a different test that splits it.
-- This gives a full binary tree of clopen cells with singleton branches.
lemma cantor {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    (perf : ∀ U : Set Y, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ y ∈ U, x ≠ y)
    (q : ℕ → Y → Bool) (cq : ∀ n, Continuous (q n))
    (sep : ∀ x y, x ≠ y → ∃ n, q n x ≠ q n y) :
    Nonempty (Y ≃ₜ (ℕ → Bool)) := by
  classical
  have split (n : ℕ) (U : Set Y) :
      ∃ p : Y → Bool, Continuous p ∧
        (∀ x ∈ U, ∀ y ∈ U, p x = p y → q n x = q n y) ∧
        (IsOpen U → U.Nonempty → ∀ b, ∃ x ∈ U, p x = b) := by
    have both (p : Y → Bool) {x y} (hx : x ∈ U) (hy : y ∈ U) (h : p x ≠ p y) (b) :
        ∃ z ∈ U, p z = b := by
      by_cases e : p x = b
      · exact ⟨x,hx,e⟩
      exact ⟨y,hy,by
        generalize p x = v at h e
        generalize p y = w at h ⊢
        cases v <;> cases w <;> cases b <;> simp_all only [ne_eq, Bool.false_eq_true,
          Bool.true_eq_false, not_true_eq_false, not_false_eq_true]⟩
    by_cases h : ∀ x ∈ U, ∀ y ∈ U, q n x = q n y
    · by_cases hu : IsOpen U ∧ U.Nonempty
      · obtain ⟨x,hx,y,hy,ne⟩ := perf _ hu.1 hu.2
        obtain ⟨i,hi⟩ := sep x y ne
        exact ⟨q i,cq i,fun x hx y hy _ => h x hx y hy,fun _ _ => both _ hx hy hi⟩
      exact ⟨q n,cq n,fun _ _ _ _ e => e,fun o m => (hu ⟨o,m⟩).elim⟩
    push Not at h
    obtain ⟨x,hx,y,hy,ne⟩ := h
    exact ⟨q n,cq n,fun _ _ _ _ e => e,fun _ _ => both _ hx hy ne⟩
  choose p cp refineQ onto using split
  let D : ℕ → Y → Set Y := Nat.rec (fun _ => univ)
    fun i prev x => prev x ∩ (p i (prev x)) ⁻¹' {p i (prev x) x}
  have ds (n) (x) : D (n+1) x = D n x ∩ (p n (D n x)) ⁻¹' {p n (D n x) x} := rfl
  have op (n) (x) : IsOpen (D n x) := by
    induction n with
    | zero => exact isOpen_univ
    | succ n ih => rw [ds]; exact ih.inter ((isOpen_discrete _).preimage (cp _ _))
  have mem (n) (x) : x ∈ D n x := by
    induction n with
    | zero => exact mem_univ _
    | succ n ih => exact ⟨ih, rfl⟩
  have same (n) (x y) (h : y ∈ D n x) : D n y = D n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ds] at h
      rw [ds, ds, ih h.1, show p n (D n x) y = p n (D n x) x from h.2]
  let code (x : Y) (n : ℕ) := p n (D n x) x
  have ct (n) : Continuous (fun x => code x n) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (cp n (D n x)).continuousAt.congr
    filter_upwards [(op n x).mem_nhds (mem n x)] with y hy
    simp only [code, same n x y hy]
  have inj : Function.Injective code := by
    intro x y h
    have eq (n) : D n x = D n y := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change D n x ∩ (p n (D n x)) ⁻¹' {code x n} =
          D n y ∩ (p n (D n y)) ⁻¹' {code y n}
        rw [ih,h]
    by_contra hn
    obtain ⟨n,ne⟩ := sep x y hn
    have e : p n (D n x) x = p n (D n y) y := congrFun h n
    rw [← eq n] at e
    exact ne (refineQ _ _ _ (mem n x) _ (by rw [eq n]; exact mem n y) e)
  have sur : Function.Surjective code := by
    intro w
    let E (n : ℕ) := {x | ∀ i < n, code x i = w i}
    have cl (n) : IsClosed (E n) := by
      simp only [E, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (ct i) continuous_const
    have dec (x) : Antitone (fun n => D n x) :=
      antitone_nat_of_succ_le fun i => inter_subset_left
    have ne (n) : (E n).Nonempty := by
      induction n with
      | zero => exact ⟨Classical.arbitrary Y, by simp [E]⟩
      | succ n ih =>
        obtain ⟨x,hx⟩ := ih
        obtain ⟨y,hy,hp⟩ := onto n _ (op n x) ⟨x,mem n x⟩ (w n)
        refine ⟨y,fun i hi => ?_⟩
        have e : code y i = p i (D i x) y := by
          unfold code
          rw [same i x y (dec x (by omega : i ≤ n) hy)]
        rw [e]
        rcases Nat.eq_or_lt_of_le (by omega : i ≤ n) with rfl|l
        · exact hp
        · have m : y ∈ D (i+1) x := dec x l hy
          rw [ds] at m
          exact (show p i (D i x) y = code x i from m.2).trans (hx i l)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
      (fun i _ h j hj => h j (by omega)) ne (cl 0).isCompact cl
    exact ⟨x,funext fun i => mem_iInter.mp hx (i+1) i (Nat.lt_succ_self _)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective code ⟨inj,sur⟩)
    (continuous_pi ct)⟩

lemma separate (K : Set X) (hd : Dense Kᶜ) :
    ∃ q : ℕ → K → Bool, (∀ n, Continuous (q n)) ∧
      ∀ x y, x ≠ y → ∃ n, q n x ≠ q n y := by
  let S := {v : ℝ | (v : X) ∉ K}
  have ds : Dense S := QuotientAddGroup.dense_preimage_mk.mpr hd
  have : Nonempty S := ds.nonempty.to_subtype
  let z (n : ℕ) := (denseSeq S n).val
  have dz : DenseRange z := ds.denseRange_val.comp (denseRange_denseSeq S) continuous_subtype_val
  let g (x : K) := (AddCircle.equivIco (1:ℝ) (z 0) x.val).val
  have back (x : K) : (g x : X) = x.val := AddCircle.coe_equivIco
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : x.val ≠ (z 0 : X) := fun h => (denseSeq S 0).property (h ▸ x.property)
    exact continuousAt_subtype_val.comp
      ((AddCircle.continuousAt_equivIco (1:ℝ) (z 0) hx).comp continuousAt_subtype_val)
  let U (n) := {x : K | g x < z n}
  have cl (n) : IsClopen (U n) := by
    have eq : U n = {x | g x ≤ z n} := by
      ext x
      change g x < z n ↔ g x ≤ z n
      exact ⟨fun h => le_of_lt h,fun h => lt_of_le_of_ne h fun e => (denseSeq S n).property
        (by change (z n : X) ∈ K; rw [← e, back]; exact x.property)⟩
    exact ⟨eq.symm ▸ isClosed_le cg continuous_const,isOpen_lt cg continuous_const⟩
  refine ⟨fun n => (U n).boolIndicator, fun n =>
    (continuous_boolIndicator_iff_isClopen _).mpr (cl n), ?_⟩
  have aux (x y : K) (h : g x < g y) : ∃ n, (U n).boolIndicator x ≠ (U n).boolIndicator y := by
    obtain ⟨n,hn⟩ := dz.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)
    refine ⟨n,?_⟩
    rw [((U n).mem_iff_boolIndicator x).mp hn.1,
      ((U n).notMem_iff_boolIndicator y).mp (not_lt.mpr hn.2.le)]
    decide
  intro x y h
  rcases lt_trichotomy (g x) (g y) with hxy|hxy|hxy
  · exact aux _ _ hxy
  · exact (h (Subtype.ext (by rw [← back, ← back, hxy]))).elim
  · obtain ⟨n,hn⟩ := aux _ _ hxy
    exact ⟨n,hn.symm⟩

lemma Chain.fat {b : Bool} (c : Chain b) {t : ℝ} (ht : 1 < t) (ht' : t < 2)
    (th : c.Thick t) : FatCantor (c.K t) := by
  have pos : 0 < volume (c.K t) := pos_of_ne_zero (fun h => by
    have l := c.mass ht
    simp [V,h] at l)
  have : Nonempty (c.K t) := (nonempty_of_measure_ne_zero pos.ne').to_subtype
  have : CompactSpace (c.K t) := isCompact_iff_compactSpace.mp (c.closed t).isCompact
  obtain ⟨q,cq,sep⟩ := separate _ (c.holes ht')
  refine ⟨cantor ?_ q cq sep,pos⟩
  rintro U ho ⟨x,hx⟩
  obtain ⟨W,ow,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨B,hB,xB,sub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (show x.val ∈ W from hx) ow
  obtain ⟨y,hy,z,hz,ne,py,pz⟩ := th B hB ⟨x.val,xB,x.property⟩
  exact ⟨⟨y,py⟩,sub hy,⟨z,pz⟩,sub hz,fun h => ne (congrArg Subtype.val h)⟩

lemma lowerA {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : X) : 0 ≤ A n x f :=
  (constA n x 0).symm.le.trans (monoA n x (fun _ _ => h _))

lemma inside {C : Set X} (hc : IsClosed C) : spectrum a C ⊆ Icc 0 (V C) := by
  rintro y ⟨x,m,hm,hy⟩
  change Tendsto (fun i => A (m i) x (ind C)) atTop (𝓝 y) at hy
  refine ⟨ge_of_tendsto hy (Eventually.of_forall fun _ =>
    lowerA (fun z => (ib C z).1) _ _), ?_⟩
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨i,hi,hi'⟩ := ((hm.tendsto_atTop.eventually (upper hc hr)).and
    (hy.eventually (lt_mem_nhds hr'))).exists
  exact (hi x).not_ge (le_of_lt hi')

lemma zeroMem {C : Set X} (hc : IsClosed C) (hd : Dense Cᶜ) : 0 ∈ spectrum a C := by
  let U (i : ℕ) := (fun x : X => x + i • u) ⁻¹' Cᶜ
  have op (i) : IsOpen (U i) := hc.isOpen_compl.preimage (continuous_id.add continuous_const)
  have den (i) : Dense (U i) := hd.preimage (isOpenMap_add_right _)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen op den).nonempty
  refine ⟨x,id,strictMono_id,?_⟩
  change Tendsto (fun n => A n x (ind C)) atTop (𝓝 0)
  have h (i : ℕ) : x + i • u ∉ C := mem_iInter.mp hx i
  simp [formula, ind, h]

lemma winBig (r d : ℝ) (hd : 0 < d) {f : X → ℝ} {x : X}
    (h : f x ≤ r - d) : win r d f x = 1 := by
  unfold win
  rw [min_eq_left ((le_div_iff₀ hd).mpr (by linarith)),max_eq_right zero_le_one]

lemma winLe {r d : ℝ} {f : X → ℝ} (hd : 0 < d) (C : Set X) (x : X)
    (h : f x < r → x ∈ C) : win r d f x ≤ ind C x := by
  by_cases hx : x ∈ C
  · simp only [ind,indicator_of_mem hx,win]
    exact max_le zero_le_one (min_le_left ..)
  have h' : r ≤ f x := le_of_not_gt (mt h hx)
  exact (max_le le_rfl ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hd.le))).trans (ib C x).1

namespace Chain

lemma winMass {b : Bool} (c : Chain b) (i : ℕ) {r d q : ℝ} (hd : 0 < d) (h : q ≤ r-d) :
    V (c.K q) ≤ I (win r d (c.s i).f) := by
  rw [← intInd (c.closed q).measurableSet]
  apply integral_mono (intgInd (c.closed q).measurableSet) (integ (wc (c.s i).c _ _))
  intro x
  by_cases hx : x ∈ c.K q
  · rw [winBig _ _ hd ((hx i).trans h)]
    exact (ib _ _).2
  · simp only [ind, indicator_of_notMem hx, win]
    exact le_max_left _ _

variable (c : Chain true)
lemma telescope (n : ℕ) (x : X) (i j : ℕ) (h : i ≤ j) :
    A n x (c.s j).f - A n x (c.s i).f ≤
      (c.s j).f x - (c.s i).f x + eps i - eps j := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hh := (c.step j).choose_spec.2.2.2.2.2.1 rfl n x
    linarith

lemma approxTail {x : X} {t : ℝ} (hx : x ∈ c.K t) {e : ℝ} (he : 0 < e) :
    ∃ i, ∀ j ≥ i, ∀ n, A n x (c.s j).f - A n x (c.s i).f < e := by
  let f (i : ℕ) := (c.s i).f x
  have hb : BddAbove (range f) := ⟨t, by rintro _ ⟨i,rfl⟩; exact hx i⟩
  have hm : Monotone f := fun _ _ h => c.inc h x
  obtain ⟨i,hi,hi'⟩ := (((tendsto_atTop_ciSup hm hb).eventually
    (lt_mem_nhds (show (⨆ i, f i) - e/2 < ⨆ i, f i by linarith))).and
      (et.eventually (gt_mem_nhds (show 0 < e/2 by positivity)))).exists
  refine ⟨i, fun j hj n => ?_⟩
  have jj : (c.s j).f x ≤ ⨆ i, f i := le_ciSup hb j
  change (⨆ i, f i) - e/2 < (c.s i).f x at hi
  change eps i < e/2 at hi'
  linarith [c.telescope n x i j hj, ep j]

lemma finiteTest (n : ℕ) (x : X) (i : ℕ) (t : ℝ) :
    ∃ j ≥ i, ∀ k ≤ n, (c.s j).f (x + k • u) ≤ t → x + k • u ∈ c.K t := by
  have ev : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (n+1),
      (c.s j).f (x + k • u) ≤ t → x + k • u ∈ c.K t := by
    apply (Finset.range (n+1)).eventually_all.mpr
    intro k _
    by_cases h : x + k • u ∈ c.K t
    · exact Eventually.of_forall fun _ _ => h
    unfold K at h
    simp only [mem_ofPred_eq, not_forall, not_le] at h
    obtain ⟨m,hm⟩ := h
    filter_upwards [eventually_ge_atTop m] with j hj
    exact fun hh => (hm.not_ge ((c.inc hj _).trans hh)).elim
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop i).and ev).exists
  exact ⟨j,hj,fun k hk => h k (Finset.mem_range.mpr (by omega))⟩

-- On a finite orbit segment membership is decided at some finite stage j.
-- At a missed point the cutoff at stage i costs at most (fⱼ - fᵢ)/d.
lemma compare (n : ℕ) (x : X) (i : ℕ) (t d e : ℝ) (hd : 0 < d)
    (h : ∀ j ≥ i, A n x (c.s j).f - A n x (c.s i).f < d * e) :
    A n x (win t d (c.s i).f) < A n x (ind (c.K t)) + e := by
  obtain ⟨j,hj,p⟩ := c.finiteTest n x i t
  have l : A n x (fun y => d * win t d (c.s i).f y + (c.s i).f y) ≤
      A n x (fun y => d * ind (c.K t) y + (c.s j).f y) := by
    apply monoA
    intro k hk
    let y := x + k • u
    change d * win t d (c.s i).f y + (c.s i).f y ≤
      d * ind (c.K t) y + (c.s j).f y
    by_cases hy : (c.s j).f y ≤ t
    · exact add_le_add (mul_le_mul_of_nonneg_left
        (winLe hd _ y (fun _ => p k hk hy)) hd.le) (c.inc hj y)
    have hh : d * win t d (c.s i).f y + (c.s i).f y ≤ (c.s j).f y := by
      unfold win
      rcases le_total (min 1 ((t - (c.s i).f y) / d)) 0 with hv|hv
      · rw [max_eq_left hv,mul_zero,zero_add]
        exact c.inc hj y
      rw [max_eq_right hv]
      have e1 := mul_le_mul_of_nonneg_left (min_le_right 1 ((t - (c.s i).f y)/d)) hd.le
      rw [mul_div_cancel₀ _ hd.ne'] at e1
      linarith
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg hd.le (ib _ _).1))
  rw [addA, addA, mulA, mulA] at l
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith [h j hj]

lemma hitLimit {x : X} {t : ℝ} (hx : x ∈ c.K t)
    (good : ∀ l < V (c.K t), ∃ r < t, l < V (c.K r)) :
    Tendsto (fun n => A n x (ind (c.K t))) atTop (𝓝 (V (c.K t))) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨r,hr,hv⟩ := good l hl
    let d := t-r
    let e := (V (c.K r) - l)/2
    have hd : 0 < d := sub_pos.mpr hr
    have he : 0 < e := half_pos (sub_pos.mpr hv)
    obtain ⟨i,hi⟩ := c.approxTail hx (mul_pos hd he)
    have wm := c.winMass i (r := t) (q := r) hd (by unfold d; linarith)
    filter_upwards [uniform (wc (c.s i).c t d) he] with n hn
    have cp := c.compare n x i t d e hd (fun j hj => hi j hj n)
    linarith [(abs_lt.mp (hn x)).1, show 2*e = V (c.K r)-l by unfold e; ring]
  · intro r hr
    filter_upwards [upper (c.closed t) hr] with n hn
    exact hn x

end Chain

lemma backLimit {x : X} (C : Set X) (k : ℕ) (l : ℝ)
    (h : Tendsto (fun n => A n (x + k • u) (ind C)) atTop (𝓝 l)) :
    Tendsto (fun n => A n x (ind C)) atTop (𝓝 l) := by
  have bd : Bornology.IsBounded (range (ind C)) :=
    (isCompact_Icc (a := (0:ℝ)) (b := 1)).isBounded.subset (by
      rintro _ ⟨y,rfl⟩; exact ib C y)
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    have ht : Tendsto (fun n => A n (x + (k+1) • u) (ind C) - A n (x + k • u) (ind C))
        atTop (𝓝 0) := by
      rw [succ_nsmul, ← add_assoc]
      exact (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ bd T (x + k • u)).comp
        (tendsto_add_atTop_nat 1)
    simpa using h.sub ht

lemma ends : ∃ C, FatCantor C ∧ spectrum a C = {0, V C} := by
  let c := build true
  obtain ⟨t,ht,ht',th,good⟩ := c.threshold
  refine ⟨c.K t,c.fat ht ht' th,Subset.antisymm ?_ ?_⟩
  · rintro y ⟨x,m,hm,hy⟩
    change Tendsto (fun n => A (m n) x (ind (c.K t))) atTop (𝓝 y) at hy
    by_cases h : ∃ k : ℕ, x + k • u ∈ c.K t
    · obtain ⟨k,hk⟩ := h
      exact Or.inr (show y = V (c.K t) from tendsto_nhds_unique hy
        ((backLimit _ k _ (c.hitLimit hk good)).comp hm.tendsto_atTop))
    push Not at h
    have hz : Tendsto (fun n => A (m n) x (ind (c.K t))) atTop (𝓝 0) := by
      simp [formula, ind, h]
    exact Or.inl (tendsto_nhds_unique hy hz)
  · have h0 : (0:X) ∈ c.K t := fun i => (c.s i).zero.le.trans (by linarith)
    rintro y (rfl|hy)
    · exact zeroMem (c.closed t) (c.holes ht')
    rw [mem_singleton_iff] at hy
    subst y
    exact ⟨0,id,strictMono_id,c.hitLimit h0 good⟩

lemma low (c : Chain false) {t : ℝ} (ht : t < 2) {e : ℝ} (he : 0 < e) :
    ∃ᶠ n in atTop, A n 0 (ind (c.K t)) < e := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop N).and
    (et.eventually (gt_mem_nhds he))).exists
  obtain ⟨U⟩ := baseExists
  obtain ⟨i,st⟩ := c.all (U,0,k)
  obtain ⟨n,hn,an⟩ := (st.2.2.2.2.2.2 rfl).2
  exact ⟨n,hk.trans hn,(an (c.K t) (fun y hy => (hy (i+1)).trans_lt ht)).trans h⟩

lemma high (c : Chain false) {t : ℝ}
    (good : ∀ l < V (c.K t), ∃ r < t, l < V (c.K r))
    {l : ℝ} (hl : l < V (c.K t)) :
    ∃ᶠ n in atTop, l < A n 0 (ind (c.K t)) := by
  obtain ⟨r,hr,hv⟩ := good l hl
  obtain ⟨q,rq,qt⟩ := exists_rat_btwn hr
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop N).and
    (et.eventually (gt_mem_nhds (lt_min (sub_pos.mpr rq) (sub_pos.mpr hv))))).exists
  change eps k < min ((q:ℝ)-r) (V (c.K r)-l) at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  obtain ⟨U⟩ := baseExists
  obtain ⟨i,st⟩ := c.all (U,q,k)
  obtain ⟨m,hm,pm,am,eq⟩ := (st.2.2.2.2.2.2 rfl).1
  have w := c.winMass i (r := q) (q := r) (ep k) (by linarith)
  refine ⟨m,hk.trans hm,lt_of_lt_of_le (lt_trans
    (show l < I (win q (eps k) (c.s i).f) - eps k by linarith) am) ?_⟩
  apply monoA
  intro j hj
  rw [zero_add]
  have mem : j • u ∈ orb m := ⟨j,hj,rfl⟩
  apply winLe (ep k)
  intro fj
  exact c.kept (pm mem) ((eq mem).le.trans (fj.trans qt).le)

lemma smallJump (C : Set X) (n : ℕ) :
    A (n+1) 0 (ind C) ≤ A n 0 (ind C) + eps (n+1) := by
  have recurrence : A (n+1) 0 (ind C) * ((n:ℝ)+1+1) =
      A n 0 (ind C) * ((n:ℝ)+1) + ind C (T^[n+1] 0) := by
    simp only [A, birkhoffAverage, smul_eq_mul, birkhoffSum_succ T (ind C) (n+1)]
    push_cast
    field_simp
  have l := lowerA (f := ind C) (fun x => (ib C x).1) n 0
  have hh : eps (n+1) * ((n:ℝ)+1+1) = 1 := by
    unfold eps
    push_cast
    field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1+1 by positivity)
  linarith [(ib C (T^[n+1] 0)).2]

-- Take the first crossing after a late low value. The upward overshoot
-- is at most one reciprocal observation time.
lemma crossing {f : ℕ → ℝ} {y : ℝ} (jump : ∀ n, f (n+1) ≤ f n + eps (n+1))
    (lo : ∀ e > 0, ∃ᶠ n in atTop, f n < y + e)
    (hi : ∀ e > 0, ∃ᶠ n in atTop, y - e < f n) :
    MapClusterPt y atTop f := by
  classical
  apply Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr
  intro e he
  apply frequently_atTop.mpr
  intro N
  obtain ⟨M,hM⟩ := eventually_atTop.mp (et.eventually (gt_mem_nhds he))
  obtain ⟨i,hi',li⟩ := frequently_atTop.mp (lo e he) (max N M)
  have ex := frequently_atTop.mp (hi e he) i
  let m := Nat.find ex
  have spec : i ≤ m ∧ y - e < f m := Nat.find_spec ex
  refine ⟨m,by omega,?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  refine ⟨by linarith [spec.2],?_⟩
  rcases spec.1.eq_or_lt with eq|lt
  · rw [← eq]; linarith
  obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have earlier : ¬ (i ≤ j ∧ y - e < f j) := Nat.find_min ex (show j < m by omega)
  have l := le_of_not_gt (fun h => earlier ⟨by omega,h⟩)
  have b : eps (j+1) < e := hM _ (by omega)
  rw [ej]
  linarith [jump j]

lemma full : ∃ C, FatCantor C ∧ spectrum a C = Icc 0 (V C) := by
  let c := build false
  obtain ⟨t,ht,ht',th,good⟩ := c.threshold
  refine ⟨c.K t,c.fat ht ht' th,Subset.antisymm (inside (c.closed t)) ?_⟩
  rintro y ⟨hy,hy'⟩
  have h := crossing (y := y) (smallJump (c.K t))
    (fun e he => low c ht' (by linarith)) (fun e he => high c good (by linarith))
  obtain ⟨m,hm,lim⟩ := h.tendsto_subseq
  exact ⟨0,m,hm,lim⟩


end Rot

theorem OMA.solution : type_of% @OMA.S_mo_355860.main := by
  obtain ⟨C, hC, h⟩ := Rot.ends
  obtain ⟨D, hD, g⟩ := Rot.full
  exact ⟨⟨Rot.a, C, Rot.irr, hC, h⟩, Rot.a, D, Rot.irr, hD, g⟩
