import OMAStatements.S_oeis_a343755
import Mathlib

/-!
For a finite arrangement containing nonparallel lines, choose a transverse abscissa.
Each end of the abscissa detects one more unbounded sign cell than there are lines.
The two end counts overlap precisely in the cells above and below every line.

In the triangle, a line along a side is determined by the side. Every other line
is determined by its two boundary points, which occupy either a vertex and its
opposite open side or two different open sides.
-/

namespace OMA.A343755

open Set
open S_oeis_a343755

noncomputable section

private def abscissa (k : ℝ) (p : Point) : ℝ := p.1 + k * p.2
private def chart (k x y : ℝ) : Point := (x - k * y, y)

@[simp] private lemma abscissa_chart (k x y : ℝ) : abscissa k (chart k x y) = x := by
  simp [abscissa, chart]

private def eval (g : ℝ × ℝ) (x : ℝ) : ℝ := g.1 * x + g.2

private def clear {ι : Type*} (k : ℝ) (f : ι → ℝ × ℝ) : Set Point :=
  {p | ∀ i, p.2 ≠ eval (f i) (abscissa k p)}

private def cell {ι : Type*} (k : ℝ) (f : ι → ℝ × ℝ) (s : ι → Bool) : Set Point :=
  {p | ∀ i, if s i then eval (f i) (abscissa k p) < p.2
                 else p.2 < eval (f i) (abscissa k p)}

private def sign {ι : Type*} (k : ℝ) (f : ι → ℝ × ℝ) (p : Point) (i : ι) : Bool :=
  if eval (f i) (abscissa k p) < p.2 then true else false

private lemma cell_clear {ι : Type*} {k : ℝ} {f : ι → ℝ × ℝ} {s : ι → Bool}
    {p : Point} (hp : p ∈ cell k f s) : p ∈ clear k f := by
  intro i
  have h := hp i
  split at h
  · exact h.ne'
  · exact h.ne

private lemma cell_sign {ι : Type*} {k : ℝ} {f : ι → ℝ × ℝ} {s : ι → Bool}
    {p : Point} (hp : p ∈ cell k f s) : sign k f p = s := by
  funext i
  have h := hp i
  cases hs : s i
  · simp only [hs, Bool.false_eq_true, if_false] at h
    simp [sign, not_lt_of_gt h]
  · simp only [hs, if_true] at h
    simp [sign, h]

private lemma mem_cell_sign {ι : Type*} {k : ℝ} {f : ι → ℝ × ℝ}
    {p : Point} (hp : p ∈ clear k f) : p ∈ cell k f (sign k f p) := by
  intro i
  rcases lt_or_gt_of_ne (hp i) with h | h <;> simp [sign, h, not_lt_of_gt h]

private lemma convex_cell {ι : Type*} (k : ℝ) (f : ι → ℝ × ℝ) (s : ι → Bool) :
    Convex ℝ (cell k f s) := by
  intro p hp q hq a b ha hb hab i
  have he : eval (f i) (abscissa k (a • p + b • q)) =
      a * eval (f i) (abscissa k p) + b * eval (f i) (abscissa k q) := by
    simp only [abscissa, eval, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    linear_combination -(f i).2 * hab
  rw [he]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hi := hp i
  have hj := hq i
  cases hs : s i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hi hj ⊢
  all_goals
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have h : b = 1 := by linarith
      simpa [h] using hj
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hi ha')
        (mul_le_mul_of_nonneg_left hj.le hb)

private lemma open_cell {ι : Type*} [Finite ι] (k : ℝ) (f : ι → ℝ × ℝ) (s : ι → Bool) :
    IsOpen (cell k f s) := by
  have he : cell k f s = ⋂ i, {p : Point | if s i then
      eval (f i) (abscissa k p) < p.2 else p.2 < eval (f i) (abscissa k p)} := by
    ext p
    simp [cell]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun p : Point => eval (f i) (abscissa k p)) :=
    (continuous_const.mul (continuous_fst.add (continuous_const.mul continuous_snd))).add
      continuous_const
  cases s i
  · exact isOpen_lt continuous_snd hc
  · exact isOpen_lt hc continuous_snd

-- The sign-cell argument is also used in oeis-a360042.
private lemma component_eq_cell {ι : Type*} [Finite ι] {k : ℝ} {f : ι → ℝ × ℝ}
    {p : Point} (hp : p ∈ clear k f) :
    connectedComponentIn (clear k f) p = cell k f (sign k f p) := by
  apply Subset.antisymm
  · let U := cell k f (sign k f p)
    let V := ⋃ t : {t : ι → Bool // t ≠ sign k f p}, cell k f t.1
    have hu : IsOpen U := open_cell k f _
    have hv : IsOpen V := isOpen_iUnion fun t => open_cell k f t
    have hd : Disjoint U V := by
      rw [Set.disjoint_left]
      intro q hq hq'
      obtain ⟨⟨t, ht⟩, hqt⟩ := Set.mem_iUnion.mp hq'
      exact ht ((cell_sign hqt).symm.trans (cell_sign hq))
    have hc : connectedComponentIn (clear k f) p ⊆ U ∪ V := by
      intro q hq
      have h := mem_cell_sign (connectedComponentIn_subset (clear k f) p hq)
      by_cases hs : sign k f q = sign k f p
      · exact Or.inl (by simpa only [hs] using h)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨_, hs⟩, h⟩)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv hd hc
      ⟨p, mem_connectedComponentIn hp, mem_cell_sign hp⟩
  · exact (convex_cell k f _).isPreconnected.subset_connectedComponentIn
      (mem_cell_sign hp) fun _ h => cell_clear h

/-- The sign patterns realizable on a transverse slice with these line heights. -/
private def cuts {ι : Type*} (a : ι → ℝ) : Set (ι → Bool) :=
  {s | ∀ i j, s i = true → s j = false → a i < a j}

private lemma cuts_realized {ι : Type*} [Fintype ι] {a : ι → ℝ} {s : ι → Bool} :
    s ∈ cuts a ↔ ∃ y : ℝ, ∀ i, if s i then a i < y else y < a i := by
  classical
  constructor
  · intro hs
    let l := Finset.univ.filter fun i => s i = true
    let u := Finset.univ.filter fun i => s i = false
    by_cases hl : l.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image l a hl
      have hi' : s i = true := (Finset.mem_filter.mp hi).2
      by_cases hu : u.Nonempty
      · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image u a hu
        have hj' : s j = false := (Finset.mem_filter.mp hj).2
        have hij := hs i j hi' hj'
        refine ⟨(a i + a j) / 2, fun t => ?_⟩
        cases ht : s t
        · simp only [Bool.false_eq_true, if_false]
          have := hmin t (by simp [u, ht])
          linarith
        · simp only [if_true]
          have := hmax t (by simp [l, ht])
          linarith
      · refine ⟨a i + 1, fun t => ?_⟩
        cases ht : s t
        · exact (hu ⟨t, by simp [u, ht]⟩).elim
        · simp only [if_true]
          have := hmax t (by simp [l, ht])
          linarith
    · obtain ⟨y, hy⟩ := (Set.finite_range a).bddBelow
      refine ⟨y - 1, fun t => ?_⟩
      cases ht : s t
      · simp only [Bool.false_eq_true, if_false]
        have := hy (Set.mem_range_self t)
        linarith
      · exact (hl ⟨t, by simp [l, ht]⟩).elim
  · rintro ⟨y, hy⟩ i j hi hj
    have h₁ := hy i
    have h₂ := hy j
    simp only [hi, if_true] at h₁
    simp only [hj, Bool.false_eq_true, if_false] at h₂
    exact h₁.trans h₂

private lemma ncard_cuts {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : Function.Injective a) :
    (cuts a).ncard = Fintype.card ι + 1 := by
  classical
  let code : Option ι → (ι → Bool)
    | none => fun _ => false
    | some j => fun i => decide (a i ≤ a j)
  have hc : cuts a = Set.range code := by
    ext s
    constructor
    · intro hs
      let l := Finset.univ.filter fun i => s i = true
      by_cases hl : l.Nonempty
      · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image l a hl
        have hj' : s j = true := (Finset.mem_filter.mp hj).2
        refine ⟨some j, funext fun i => ?_⟩
        cases hi : s i
        · have h := hs j i hj' hi
          simp [code, not_le_of_gt h]
        · have h := hmax i (by simp [l, hi])
          simp [code, h]
      · refine ⟨none, funext fun i => ?_⟩
        cases hi : s i
        · rfl
        · exact (hl ⟨i, by simp [l, hi]⟩).elim
    · rintro ⟨j, rfl⟩ i t hi ht
      cases j with
      | none => simp [code] at hi
      | some j =>
        simp only [code, decide_eq_true_eq] at hi
        simp only [code, decide_eq_false_iff_not, not_le] at ht
        exact hi.trans_lt ht
  have hinj : Function.Injective code := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => simpa [code] using congrFun h j
    | some i =>
      cases j with
      | none => simpa [code] using congrFun h i
      | some j =>
        have h₁ : a i ≤ a j := by simpa [code] using (congrFun h i).symm
        have h₂ : a j ≤ a i := by simpa [code] using congrFun h j
        simp [ha (le_antisymm h₁ h₂)]
  rw [hc, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_option]

open Filter

/-- The eventual strict order of two line heights as the abscissa tends to infinity. -/
private def ahead (u v : ℝ × ℝ) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

private def reverseSlope (u : ℝ × ℝ) : ℝ × ℝ := (-u.1, u.2)

@[simp] private lemma eval_reverse (u : ℝ × ℝ) (x : ℝ) :
    eval (reverseSlope u) x = eval u (-x) := by
  simp [eval, reverseSlope]

private lemma eventually_lt_of_slope_lt {u v : ℝ × ℝ} (h : u.1 < v.1) :
    ∀ᶠ x in atTop, eval u x < eval v x := by
  filter_upwards [eventually_gt_atTop ((u.2 - v.2) / (v.1 - u.1))] with x hx
  have he := (div_lt_iff₀ (sub_pos.mpr h)).mp hx
  dsimp [eval]
  nlinarith only [he]

private lemma eventually_ahead (u v : ℝ × ℝ) :
    ∀ᶠ x in atTop, (eval u x < eval v x ↔ ahead u v) := by
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · filter_upwards [eventually_lt_of_slope_lt h] with x hx
    simp [hx, ahead, h]
  · exact Eventually.of_forall fun x => by simp [ahead, eval, h]
  · filter_upwards [eventually_lt_of_slope_lt h] with x hx
    simp [not_lt_of_gt hx, ahead, not_lt_of_gt h, ne_of_gt h]

private def tailCuts {ι : Type*} (f : ι → ℝ × ℝ) : Set (ι → Bool) :=
  {s | ∀ i j, s i = true → s j = false → ahead (f i) (f j)}

private lemma tail_stable {ι : Type*} [Finite ι] (f : ι → ℝ × ℝ) :
    ∃ R : ℝ, ∀ x ≥ R, ∀ i j, eval (f i) x < eval (f j) x ↔ ahead (f i) (f j) := by
  exact eventually_atTop.mp (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_ahead (f i) (f j))

private lemma tail_eq_cuts {ι : Type*} {f : ι → ℝ × ℝ} {x : ℝ}
    (h : ∀ i j, eval (f i) x < eval (f j) x ↔ ahead (f i) (f j)) :
    tailCuts f = cuts (fun i => eval (f i) x) := by
  ext s
  simp only [tailCuts, cuts, mem_ofPred_eq, h]

private lemma ncard_tail {ι : Type*} [Fintype ι] {f : ι → ℝ × ℝ}
    (hf : Function.Injective f) : (tailCuts f).ncard = Fintype.card ι + 1 := by
  obtain ⟨R, hR⟩ := tail_stable f
  rw [tail_eq_cuts (hR R le_rfl)]
  apply ncard_cuts
  intro i j h
  rcases lt_trichotomy (f i).1 (f j).1 with h₁ | h₁ | h₁
  · exact ((hR R le_rfl i j).2 (Or.inl h₁)).ne h |>.elim
  · rcases lt_trichotomy (f i).2 (f j).2 with h₂ | h₂ | h₂
    · exact ((hR R le_rfl i j).2 (Or.inr ⟨h₁, h₂⟩)).ne h |>.elim
    · exact hf (Prod.ext h₁ h₂)
    · exact ((hR R le_rfl j i).2 (Or.inr ⟨h₁.symm, h₂⟩)).ne h.symm |>.elim
  · exact ((hR R le_rfl j i).2 (Or.inl h₁)).ne h.symm |>.elim

private lemma mem_cuts_at {ι : Type*} {k : ℝ} {f : ι → ℝ × ℝ} {s : ι → Bool}
    {p : Point} (hp : p ∈ cell k f s) : s ∈ cuts (fun i => eval (f i) (abscissa k p)) := by
  intro i j hi hj
  have h₁ := hp i
  have h₂ := hp j
  simp only [hi, if_true] at h₁
  simp only [hj, Bool.false_eq_true, if_false] at h₂
  exact h₁.trans h₂

private lemma cut_point {ι : Type*} [Fintype ι] {k : ℝ} {f : ι → ℝ × ℝ}
    {s : ι → Bool} {x : ℝ} (hs : s ∈ cuts (fun i => eval (f i) x)) :
    ∃ p ∈ cell k f s, abscissa k p = x := by
  obtain ⟨y, hy⟩ := cuts_realized.mp hs
  refine ⟨chart k x y, ?_, abscissa_chart k x y⟩
  intro i
  rw [abscissa_chart]
  exact hy i

private lemma abs_le_of_mem_closedBall {p : Point} {B : ℝ}
    (hp : p ∈ Metric.closedBall (0 : Point) B) : |p.1| ≤ B ∧ |p.2| ≤ B := by
  simpa only [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
    Real.dist_eq, sub_zero, max_le_iff] using hp

private lemma bounded_of_coords {k : ℝ} {C : Set Point} {R Y : ℝ}
    (hx : ∀ p ∈ C, |abscissa k p| ≤ R) (hy : ∀ p ∈ C, |p.2| ≤ Y) :
    Bornology.IsBounded C := by
  apply Metric.isBounded_closedBall (x := (0 : Point)) (r := max (R + |k| * Y) Y) |>.subset
  intro p hp
  have h₁ := hx p hp
  have h₂ := hy p hp
  have hab : |p.1| ≤ R + |k| * Y := by
    calc
      |p.1| = |abscissa k p - k * p.2| := by simp [abscissa]
      _ ≤ |abscissa k p| + |k * p.2| := abs_sub _ _
      _ ≤ R + |k| * Y := by
        rw [abs_mul]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
  simp only [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
    Real.dist_eq, sub_zero, max_le_iff]
  exact ⟨hab.trans (le_max_left _ _), h₂.trans (le_max_right _ _)⟩

/-- A cell is unbounded exactly when it reaches one of the two ends of the abscissa. -/
private lemma unbounded_cell {ι : Type*} [Fintype ι] (k : ℝ)
    (f : ι → ℝ × ℝ) (s : ι → Bool) :
    ¬ Bornology.IsBounded (cell k f s) ↔
      s ∈ tailCuts f ∪ tailCuts (reverseSlope ∘ f) := by
  obtain ⟨R, hR⟩ := tail_stable f
  obtain ⟨L, hL⟩ := tail_stable (reverseSlope ∘ f)
  constructor
  · contrapose!
    rw [Set.mem_union, not_or] at *
    rintro ⟨hr, hl⟩
    have htrue : ∃ i, s i = true := by
      by_contra! h
      exact hr (fun i _ hi _ => (h i hi).elim)
    have hfalse : ∃ j, s j = false := by
      by_contra! h
      exact hr (fun _ j _ hj => (h j hj).elim)
    obtain ⟨i, hi⟩ := htrue
    obtain ⟨j, hj⟩ := hfalse
    let B := max |R| |L|
    have hx (p : Point) (hp : p ∈ cell k f s) : |abscissa k p| ≤ B := by
      have hc := mem_cuts_at hp
      have h₁ : abscissa k p < R := by
        by_contra! h
        apply hr
        rw [tail_eq_cuts (hR _ h)]
        exact hc
      have h₂ : -abscissa k p < L := by
        by_contra! h
        apply hl
        rw [tail_eq_cuts (hL _ h)]
        simpa [Function.comp_def] using hc
      rw [abs_le]
      have hBR : R ≤ B := (le_abs_self _).trans (le_max_left _ _)
      have hBL : L ≤ B := (le_abs_self _).trans (le_max_right _ _)
      constructor <;> linarith
    have he (g : ℝ × ℝ) (p : Point) (hp : p ∈ cell k f s) :
        |eval g (abscissa k p)| ≤ |g.1| * B + |g.2| := by
      calc
        _ ≤ |g.1 * abscissa k p| + |g.2| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul]
          exact add_le_add_left (mul_le_mul_of_nonneg_left (hx p hp) (abs_nonneg _)) _
    let Y := max (|(f i).1| * B + |(f i).2|) (|(f j).1| * B + |(f j).2|)
    apply bounded_of_coords hx (Y := Y)
    intro p hp
    have hp₁ := hp i
    have hp₂ := hp j
    simp only [hi, if_true] at hp₁
    simp only [hj, Bool.false_eq_true, if_false] at hp₂
    have h₁ : |eval (f i) (abscissa k p)| ≤ Y := (he (f i) p hp).trans (le_max_left _ _)
    have h₂ : |eval (f j) (abscissa k p)| ≤ Y := (he (f j) p hp).trans (le_max_right _ _)
    rw [abs_le] at h₁ h₂ ⊢
    exact ⟨h₁.1.trans hp₁.le, hp₂.le.trans h₂.2⟩
  · intro hs hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : Point)
    let B := M + |k| * M
    have hbound (p : Point) (hp : p ∈ cell k f s) : |abscissa k p| ≤ B := by
      obtain ⟨h₁, h₂⟩ := abs_le_of_mem_closedBall (hM hp)
      calc
        _ ≤ |p.1| + |k * p.2| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul]
          exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    rcases hs with hs | hs
    · let x := max R B + 1
      have hx : R ≤ x := by dsimp [x]; linarith [le_max_left R B]
      obtain ⟨p, hp, he⟩ := cut_point (k := k) (tail_eq_cuts (hR _ hx) ▸ hs)
      have := (le_abs_self (abscissa k p)).trans (hbound p hp)
      rw [he] at this
      dsimp [x] at this
      linarith [le_max_right R B]
    · let x := max L B + 1
      have hx : L ≤ x := by dsimp [x]; linarith [le_max_left L B]
      have hc : s ∈ cuts (fun i => eval (f i) (-x)) := by
        have h := tail_eq_cuts (hL _ hx) ▸ hs
        simpa [Function.comp_def] using h
      obtain ⟨p, hp, he⟩ := cut_point (k := k) hc
      have := (neg_le_abs (abscissa k p)).trans (hbound p hp)
      rw [he] at this
      dsimp [x] at this
      linarith [le_max_right L B]

private lemma ncard_unbounded_sigs {ι : Type*} [Fintype ι] (k : ℝ)
    {f : ι → ℝ × ℝ} (hf : Function.Injective f) (hn : ∃ i j, (f i).1 ≠ (f j).1) :
    {s | ¬ Bornology.IsBounded (cell k f s)}.ncard = 2 * Fintype.card ι := by
  classical
  have he : {s | ¬ Bornology.IsBounded (cell k f s)} =
      tailCuts f ∪ tailCuts (reverseSlope ∘ f) := Set.ext fun s => unbounded_cell k f s
  have hr : Function.Injective (reverseSlope ∘ f) := by
    intro i j h
    apply hf
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (neg_injective h₁) h₂
  obtain ⟨i₀, j₀, h₀⟩ := hn
  have hi : tailCuts f ∩ tailCuts (reverseSlope ∘ f) =
      ({(fun _ : ι => true), (fun _ : ι => false)} : Set (ι → Bool)) := by
    ext s
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases ht : ∀ i, s i = true
      · exact Or.inl (funext ht)
      by_cases hb : ∀ i, s i = false
      · exact Or.inr (funext hb)
      exfalso
      push Not at ht hb
      obtain ⟨j, hj⟩ := ht
      obtain ⟨i, hi⟩ := hb
      have hcross (u v : ι) (hu : s u = true) (hv : s v = false) :
          (f u).1 = (f v).1 := by
        have ha := h₁ u v hu hv
        have hb := h₂ u v hu hv
        simp only [ahead, Function.comp_apply, reverseSlope, neg_lt_neg_iff,
          neg_inj] at ha hb
        rcases ha with ha | ⟨ha, _⟩ <;> rcases hb with hb | ⟨hb, _⟩ <;> linarith
      have hall (u : ι) : (f u).1 = (f i).1 := by
        cases hu : s u
        · exact (hcross i u (Bool.eq_true_of_not_eq_false hi) hu).symm
        · exact (hcross u j hu (Bool.eq_false_of_not_eq_true hj)).trans
            (hcross i j (Bool.eq_true_of_not_eq_false hi) (Bool.eq_false_of_not_eq_true hj)).symm
      exact h₀ ((hall i₀).trans (hall j₀).symm)
    · intro hs
      rcases (show s = (fun _ => true) ∨ s = (fun _ => false) from hs) with rfl | rfl <;>
        simp [tailCuts]
  have hne : (fun _ : ι => true) ≠ (fun _ : ι => false) := by
    intro h
    have := congrFun h i₀
    contradiction
  have hc : (tailCuts f ∩ tailCuts (reverseSlope ∘ f)).ncard = 2 := by
    rw [hi, Set.ncard_pair hne]
  rw [he]
  have hsum := Set.ncard_union_add_ncard_inter (tailCuts f) (tailCuts (reverseSlope ∘ f))
  rw [hc, ncard_tail hf, ncard_tail hr] at hsum
  omega

private lemma fullLine_symm (p q : Point) : fullLine p q = fullLine q p := by
  ext r
  change _ * _ = _ * _ ↔ _ * _ = _ * _
  constructor <;> intro h <;> linear_combination -h

private lemma left_mem_fullLine (p q : Point) : p ∈ fullLine p q := by
  simp [fullLine]

private lemma right_mem_fullLine (p q : Point) : q ∈ fullLine p q := by
  rw [fullLine_symm]
  exact left_mem_fullLine _ _

private lemma mem_fullLine_param {p q r : Point} (hpq : p ≠ q) :
    r ∈ fullLine p q ↔ ∃ t : ℝ, r = p + t • (q - p) := by
  change (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) ↔ _
  constructor
  · intro h
    by_cases hx : q.1 - p.1 = 0
    · have hy : q.2 - p.2 ≠ 0 := by
        intro hy
        exact hpq (Prod.ext (by linarith) (by linarith))
      have hr : r.1 - p.1 = 0 := by
        rw [hx, zero_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hy
      refine ⟨(r.2 - p.2) / (q.2 - p.2), Prod.ext ?_ ?_⟩
      · simp [hx]
        linarith
      · simp [div_mul_cancel₀ _ hy]
    · let t := (r.1 - p.1) / (q.1 - p.1)
      have ht : t * (q.1 - p.1) = r.1 - p.1 := div_mul_cancel₀ _ hx
      refine ⟨t, Prod.ext ?_ ?_⟩
      · change r.1 = p.1 + t * (q.1 - p.1)
        linarith
      · change r.2 = p.2 + t * (q.2 - p.2)
        apply mul_left_cancel₀ hx
        linear_combination h - (q.2 - p.2) * ht
  · rintro ⟨t, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    ring

/-- Barycentric coordinates scaled so that their sum is the side subdivision count. -/
private def coord (n : ℕ) (p : Point) (i : Fin 3) : ℝ :=
  ![(n : ℝ) - p.1 - p.2, p.1, p.2] i

private def vertex (n : ℕ) (i : Fin 3) : Point :=
  (![0, (n : ℝ), 0] i, ![0, 0, (n : ℝ)] i)

private def sidePoint (n : ℕ) (i : Fin 3) (t : Fin (n - 1)) : Point :=
  ![((t.val : ℝ) + 1, (n : ℝ) - ((t.val : ℝ) + 1)),
    (0, (t.val : ℝ) + 1), ((t.val : ℝ) + 1, 0)] i

private abbrev Site (n : ℕ) := Fin 3 ⊕ (Fin 3 × Fin (n - 1))

private def site (n : ℕ) : Site n → Point
  | .inl i => vertex n i
  | .inr (i, t) => sidePoint n i t

private lemma vertex_coords (n : ℕ) (i j : Fin 3) :
    coord n (vertex n i) j = if j = i then (n : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coord, vertex, Fin.isValue]

private lemma sidePoint_val_bounds {n : ℕ} (t : Fin (n - 1)) :
    0 < (t.val : ℝ) + 1 ∧ (t.val : ℝ) + 1 < (n : ℝ) := by
  have ht := t.isLt
  have h : t.val + 1 < n := by omega
  constructor
  · positivity
  · exact_mod_cast h

private lemma sidePoint_coords {n : ℕ} (i j : Fin 3) (t : Fin (n - 1)) :
    if j = i then coord n (sidePoint n i t) j = 0
    else 0 < coord n (sidePoint n i t) j := by
  have h := sidePoint_val_bounds t
  fin_cases i <;> fin_cases j <;> simp [coord, sidePoint, Fin.isValue] <;> linarith [h.1, h.2]

private lemma sidePoint_zero {n : ℕ} (i j : Fin 3) (t : Fin (n - 1)) :
    coord n (sidePoint n i t) j = 0 ↔ j = i := by
  have h := sidePoint_coords i j t
  by_cases hji : j = i
  · simp [hji] at h ⊢
    exact h
  · simp [hji] at h ⊢
    exact h.ne'

private lemma sidePoint_injective (n : ℕ) (i : Fin 3) :
    Function.Injective (sidePoint n i) := by
  intro t u h
  have he : (t.val : ℝ) + 1 = (u.val : ℝ) + 1 := by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  apply Fin.ext
  exact_mod_cast (show (t.val : ℝ) = (u.val : ℝ) by linarith)

private lemma next_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private lemma next_next_ne (i : Fin 3) : i + 1 + 1 ≠ i := by
  fin_cases i <;> decide

private lemma vertex_ne_sidePoint {n : ℕ} (i j : Fin 3) (t : Fin (n - 1)) :
    vertex n i ≠ sidePoint n j t := by
  intro h
  have hz (v : Fin 3) (hv : v ≠ i) : v = j := by
    apply (sidePoint_zero j v t).mp
    rw [← h, vertex_coords, if_neg hv]
  exact next_ne (i + 1) ((hz _ (next_next_ne i)).trans (hz _ (next_ne i)).symm)

private lemma site_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (site n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro a b h
  rcases a with i | ⟨i, t⟩ <;> rcases b with j | ⟨j, u⟩
  · have h' := congrArg (fun p => coord n p i) h
    by_cases hij : i = j
    · simp [hij]
    · simp [site, vertex_coords, hij] at h'
      linarith
  · exact (vertex_ne_sidePoint i j u h).elim
  · exact (vertex_ne_sidePoint j i t h.symm).elim
  · change sidePoint n i t = sidePoint n j u at h
    have hij := (sidePoint_zero j i u).mp (h ▸ (sidePoint_zero i i t).2 rfl)
    subst j
    rw [sidePoint_injective n i h]

private lemma boundary_eq_range {n : ℕ} (hn : 1 ≤ n) :
    boundaryPoints n = Set.range (site n) := by
  ext p
  constructor
  · rintro ⟨t, ht⟩
    by_cases h₀ : t.val = 0
    · rcases ht with h | h | h
      · exact ⟨.inl 0, by simpa [site, vertex, h₀] using h.symm⟩
      · exact ⟨.inl 0, by simpa [site, vertex, h₀] using h.symm⟩
      · exact ⟨.inl 2, by simpa [site, vertex, h₀] using h.symm⟩
    by_cases hn' : t.val = n
    · rcases ht with h | h | h
      · exact ⟨.inl 1, by simpa [site, vertex, hn'] using h.symm⟩
      · exact ⟨.inl 2, by simpa [site, vertex, hn'] using h.symm⟩
      · exact ⟨.inl 1, by simpa [site, vertex, hn'] using h.symm⟩
    have ht' := t.isLt
    let u : Fin (n - 1) := ⟨t.val - 1, by omega⟩
    have hu : (u.val : ℝ) + 1 = (t.val : ℝ) := by
      exact_mod_cast (show u.val + 1 = t.val by dsimp [u]; omega)
    rcases ht with h | h | h
    · exact ⟨.inr (2, u), by simpa [site, sidePoint, hu] using h.symm⟩
    · exact ⟨.inr (1, u), by simpa [site, sidePoint, hu] using h.symm⟩
    · exact ⟨.inr (0, u), by simpa [site, sidePoint, hu] using h.symm⟩
  · rintro ⟨a, rfl⟩
    rcases a with i | ⟨i, t⟩
    · fin_cases i
      · exact ⟨0, Or.inl (by simp [site, vertex])⟩
      · exact ⟨⟨n, by omega⟩, Or.inl (by simp [site, vertex])⟩
      · exact ⟨⟨n, by omega⟩, Or.inr (Or.inl (by simp [site, vertex]))⟩
    · have h := t.isLt
      let u : Fin (n + 1) := ⟨t.val + 1, by omega⟩
      fin_cases i
      · exact ⟨u, Or.inr (Or.inr (by simp [site, sidePoint, Fin.isValue, u]))⟩
      · exact ⟨u, Or.inr (Or.inl (by simp [site, sidePoint, u]))⟩
      · exact ⟨u, Or.inl (by simp [site, sidePoint, u])⟩

private lemma boundary_coords {n : ℕ} {p : Point} (hp : p ∈ boundaryPoints n) :
    (∀ i, 0 ≤ coord n p i) ∧ ∃ i, coord n p i = 0 := by
  rcases hp with ⟨t, h | h | h⟩ <;> subst p
  all_goals
    have hNat := Nat.le_of_lt_succ t.isLt
    have ht : (t.val : ℝ) ≤ n := by exact_mod_cast hNat
    have h₀ : (0 : ℝ) ≤ t.val := by positivity
    constructor
    · intro i
      fin_cases i <;> simp [coord, Fin.isValue]
      all_goals exact hNat
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, by simp [coord]⟩

private lemma coord_param (n : ℕ) (p q : Point) (t : ℝ) (i : Fin 3) :
    coord n (p + t • (q - p)) i = (1 - t) * coord n p i + t * coord n q i := by
  fin_cases i <;> simp [coord, Fin.isValue] <;> ring

/-- A line between two boundary points with no common side meets the boundary only there. -/
private lemma boundary_line_endpoints {n : ℕ} {p q r : Point}
    (hp : p ∈ boundaryPoints n) (hq : q ∈ boundaryPoints n) (hr : r ∈ boundaryPoints n)
    (hpq : p ≠ q) (hsep : ∀ i, coord n p i ≠ 0 ∨ coord n q i ≠ 0) (hl : r ∈ fullLine p q) :
    r = p ∨ r = q := by
  obtain ⟨t, rfl⟩ := (mem_fullLine_param hpq).mp hl
  obtain ⟨hp₀, i, hi⟩ := boundary_coords hp
  obtain ⟨hq₀, j, hj⟩ := boundary_coords hq
  obtain ⟨hr₀, k, hk⟩ := boundary_coords hr
  have hi' : 0 < coord n q i := lt_of_le_of_ne (hq₀ i)
    ((hsep i).resolve_left (not_not_intro hi)).symm
  have hj' : 0 < coord n p j := lt_of_le_of_ne (hp₀ j)
    ((hsep j).resolve_right (not_not_intro hj)).symm
  have h₁ := hr₀ i
  have h₂ := hr₀ j
  rw [coord_param, hi, mul_zero, zero_add] at h₁
  rw [coord_param, hj, mul_zero, add_zero] at h₂
  have ht₀ := nonneg_of_mul_nonneg_left h₁ hi'
  have ht₁ := nonneg_of_mul_nonneg_left h₂ hj'
  rcases eq_or_lt_of_le ht₀ with he | he
  · left
    simp [← he]
  rcases eq_or_lt_of_le ht₁ with hf | hf
  · have : t = 1 := by linarith
    right
    simp [this]
  exfalso
  rw [coord_param] at hk
  rcases hsep k with hc | hc
  · have hpos := mul_pos hf (lt_of_le_of_ne (hp₀ k) hc.symm)
    have hnon := mul_nonneg ht₀ (hq₀ k)
    linarith
  · have hpos := mul_pos he (lt_of_le_of_ne (hq₀ k) hc.symm)
    have hnon := mul_nonneg ht₁ (hp₀ k)
    linarith

private def sideLine (n : ℕ) (i : Fin 3) : Set Point := {p | coord n p i = 0}

private lemma fullLine_eq_side {n : ℕ} {p q : Point} {i : Fin 3}
    (hne : p ≠ q) (hp : p ∈ sideLine n i) (hq : q ∈ sideLine n i) :
    fullLine p q = sideLine n i := by
  ext r
  constructor
  · intro hr
    obtain ⟨t, rfl⟩ := (mem_fullLine_param hne).mp hr
    change coord n p i = 0 at hp
    change coord n q i = 0 at hq
    change coord n _ i = 0
    rw [coord_param, hp, hq]
    ring
  · intro hr
    change (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)
    fin_cases i
    · change (n : ℝ) - p.1 - p.2 = 0 at hp
      change (n : ℝ) - q.1 - q.2 = 0 at hq
      change (n : ℝ) - r.1 - r.2 = 0 at hr
      have hp' : p.2 = n - p.1 := by linarith
      have hq' : q.2 = n - q.1 := by linarith
      have hr' : r.2 = n - r.1 := by linarith
      rw [hp', hq', hr']
      ring
    · change p.1 = 0 at hp
      change q.1 = 0 at hq
      change r.1 = 0 at hr
      simp [hp, hq, hr]
    · change p.2 = 0 at hp
      change q.2 = 0 at hq
      change r.2 = 0 at hr
      simp [hp, hq, hr]

private def lines (n : ℕ) : Set (Set Point) :=
  {L | ∃ p ∈ boundaryPoints n, ∃ q ∈ boundaryPoints n, p ≠ q ∧ L = fullLine p q}

private lemma cycle_pair {i j : Fin 3} (h : i ≠ j) : j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

private lemma sideLine_mem {n : ℕ} (hn : 1 ≤ n) (i : Fin 3) : sideLine n i ∈ lines n := by
  let a := i + 1
  let b := i + 1 + 1
  have ha : a ≠ i := next_ne i
  have hb : b ≠ i := next_next_ne i
  have hab : a ≠ b := (next_ne a).symm
  have hp : vertex n a ∈ boundaryPoints n := by
    rw [boundary_eq_range hn]
    exact ⟨.inl a, rfl⟩
  have hq : vertex n b ∈ boundaryPoints n := by
    rw [boundary_eq_range hn]
    exact ⟨.inl b, rfl⟩
  have h : vertex n a ≠ vertex n b := by
    intro he
    exact hab (Sum.inl.inj (site_injective hn (show site n (.inl a) = site n (.inl b) from he)))
  refine ⟨_, hp, _, hq, h, (fullLine_eq_side h ?_ ?_).symm⟩
  · change coord n (vertex n a) i = 0
    simp [vertex_coords, ha.symm]
  · change coord n (vertex n b) i = 0
    simp [vertex_coords, hb.symm]

/-- Codes for vertex-to-opposite-side chords and cyclic pairs of open sides. -/
private abbrev Chord (n : ℕ) :=
  (Fin 3 × Fin (n - 1)) ⊕ (Fin 3 × Fin (n - 1) × Fin (n - 1))

private def firstSite {n : ℕ} : Chord n → Site n
  | .inl (i, _) => .inl i
  | .inr (i, t, _) => .inr (i, t)

private def secondSite {n : ℕ} : Chord n → Site n
  | .inl (i, t) => .inr (i, t)
  | .inr (i, _, u) => .inr (i + 1, u)

private def chordLine {n : ℕ} (c : Chord n) : Set Point :=
  fullLine (site n (firstSite c)) (site n (secondSite c))

private lemma chord_ne {n : ℕ} (hn : 1 ≤ n) (c : Chord n) :
    site n (firstSite c) ≠ site n (secondSite c) := by
  intro h
  have he := site_injective hn h
  rcases c with ⟨i, t⟩ | ⟨i, t, u⟩
  · cases he
  · exact (next_ne i).symm (congrArg Prod.fst (Sum.inr.inj he))

private lemma chord_separate {n : ℕ} (hn : 1 ≤ n) (c : Chord n) (i : Fin 3) :
    coord n (site n (firstSite c)) i ≠ 0 ∨ coord n (site n (secondSite c)) i ≠ 0 := by
  rcases c with ⟨j, t⟩ | ⟨j, t, u⟩
  · by_cases h : i = j
    · left
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      simpa [firstSite, site, vertex_coords, h] using hn'
    · right
      exact fun he => h ((sidePoint_zero j i t).mp he)
  · by_cases h : i = j
    · right
      exact fun he => (next_ne j).symm (h.symm.trans ((sidePoint_zero (j + 1) i u).mp he))
    · left
      exact fun he => h ((sidePoint_zero j i t).mp he)

private lemma chordLine_mem {n : ℕ} (hn : 1 ≤ n) (c : Chord n) : chordLine c ∈ lines n :=
  ⟨_, (boundary_eq_range hn).symm ▸ mem_range_self (firstSite c),
    _, (boundary_eq_range hn).symm ▸ mem_range_self (secondSite c), chord_ne hn c, rfl⟩

private lemma chordLine_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (@chordLine n) := by
  intro c d h
  have ends (a : Site n) (ha : site n a ∈ chordLine c) : a = firstSite c ∨ a = secondSite c := by
    have H := boundary_eq_range hn
    have hb (b : Site n) : site n b ∈ boundaryPoints n := H.symm ▸ mem_range_self b
    exact (boundary_line_endpoints (hb _) (hb _) (hb _) (chord_ne hn c)
      (chord_separate hn c) ha).imp (fun h => site_injective hn h) (fun h => site_injective hn h)
  have h₁ := ends (firstSite d) (h.symm ▸ left_mem_fullLine _ _)
  have h₂ := ends (secondSite d) (h.symm ▸ right_mem_fullLine _ _)
  have hne : firstSite d ≠ secondSite d := fun he => chord_ne hn d (congrArg (site n) he)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (hne (h₁.trans h₂.symm)).elim
  · rcases c with ⟨i, t⟩ | ⟨i, t, u⟩ <;> rcases d with ⟨j, v⟩ | ⟨j, v, w⟩
    all_goals
      simp [firstSite, secondSite] at h₁ h₂
    · rcases h₂ with ⟨rfl, rfl⟩
      rfl
    · rcases h₁ with ⟨rfl, rfl⟩
      rcases h₂ with ⟨_, rfl⟩
      rfl
  · rcases c with ⟨i, t⟩ | ⟨i, t, u⟩ <;> rcases d with ⟨j, v⟩ | ⟨j, v, w⟩
    all_goals
      simp [firstSite, secondSite] at h₁ h₂
    have he : i + 1 + 1 = i := by rw [← h₁.1, h₂.1]
    exact (next_next_ne i he).elim
  · exact (hne (h₁.trans h₂.symm)).elim

private def lineCode {n : ℕ} : Fin 3 ⊕ Chord n → Set Point
  | .inl i => sideLine n i
  | .inr c => chordLine c

private lemma lineCode_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (@lineCode n) := by
  have hd (c : Chord n) (i : Fin 3) : chordLine c ≠ sideLine n i := by
    intro he
    have hp : site n (firstSite c) ∈ chordLine c := left_mem_fullLine _ _
    have hq : site n (secondSite c) ∈ chordLine c := right_mem_fullLine _ _
    rw [he] at hp hq
    exact (chord_separate hn c i).elim (fun h => h hp) (fun h => h hq)
  intro a b h
  rcases a with i | c <;> rcases b with j | d
  · change sideLine n i = sideLine n j at h
    congr 1
    by_contra hij
    have hj : vertex n i ∈ sideLine n j := by
      change coord n (vertex n i) j = 0
      simp [vertex_coords, Ne.symm hij]
    rw [← h] at hj
    change coord n (vertex n i) i = 0 at hj
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp [vertex_coords, hn'.ne'] at hj
  · exact (hd d i h.symm).elim
  · exact (hd c j h).elim
  · exact congrArg Sum.inr (chordLine_injective hn h)

private lemma lines_eq_range {n : ℕ} (hn : 1 ≤ n) : lines n = range (@lineCode n) := by
  ext L
  constructor
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    by_cases h : ∃ i : Fin 3, p ∈ sideLine n i ∧ q ∈ sideLine n i
    · obtain ⟨i, hi, hi'⟩ := h
      exact ⟨.inl i, (fullLine_eq_side hpq hi hi').symm⟩
    rw [boundary_eq_range hn] at hp hq
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    rcases a with i | ⟨i, t⟩ <;> rcases b with j | ⟨j, u⟩
    · exfalso
      have hk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;> decide
      obtain ⟨k, hki, hkj⟩ := hk
      apply h
      refine ⟨k, ?_, ?_⟩ <;> simp [sideLine, site, vertex_coords, hki, hkj]
    · have he : i = j := by
        by_contra hij
        apply h
        refine ⟨j, ?_, (sidePoint_zero j j u).2 rfl⟩
        simp [sideLine, site, vertex_coords, Ne.symm hij]
      subst j
      exact ⟨.inr (.inl (i, u)), rfl⟩
    · have he : i = j := by
        by_contra hij
        apply h
        refine ⟨i, (sidePoint_zero i i t).2 rfl, ?_⟩
        simp [sideLine, site, vertex_coords, hij]
      subst j
      rw [fullLine_symm]
      exact ⟨.inr (.inl (i, t)), rfl⟩
    · have he : i ≠ j := by
        rintro rfl
        exact h ⟨i, (sidePoint_zero i i t).2 rfl, (sidePoint_zero i i u).2 rfl⟩
      rcases cycle_pair he with rfl | rfl
      · exact ⟨.inr (.inr (i, t, u)), rfl⟩
      · rw [fullLine_symm]
        exact ⟨.inr (.inr (j, u, t)), rfl⟩
  · rintro ⟨a, rfl⟩
    rcases a with i | c
    · exact sideLine_mem hn i
    · exact chordLine_mem hn c

private lemma lines_ncard {n : ℕ} (hn : 1 ≤ n) :
    (lines n).ncard = 3 * (n ^ 2 + 1 - n) := by
  rw [lines_eq_range hn, Set.ncard_range_of_injective (lineCode_injective hn),
    Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one, show (m + 1) ^ 2 + 1 = (m ^ 2 + m + 1) + (m + 1) by ring,
    Nat.add_sub_cancel]
  ring

private lemma transverse_abscissa {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℝ, ∀ p ∈ boundaryPoints n, ∀ q ∈ boundaryPoints n,
      p ≠ q → abscissa k q - abscissa k p ≠ 0 := by
  let bad (a : Site n × Site n) :=
    ((site n a.1).1 - (site n a.2).1) / ((site n a.2).2 - (site n a.1).2)
  obtain ⟨B, hB⟩ := (Set.finite_range bad).bddAbove
  refine ⟨B + 1, ?_⟩
  intro p hp q hq hne he
  by_cases hy : q.2 - p.2 = 0
  · have h₂ : p.2 = q.2 := by linarith
    simp only [abscissa, h₂, add_sub_add_right_eq_sub] at he
    exact hne (Prod.ext (by linarith) h₂)
  · have h : B + 1 = (p.1 - q.1) / (q.2 - p.2) := by
      apply (eq_div_iff hy).2
      dsimp [abscissa] at he
      linear_combination he
    rw [boundary_eq_range hn] at hp hq
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    have := hB (Set.mem_range_self (a, b))
    change bad (a, b) ≤ B at this
    change B + 1 = bad (a, b) at h
    linarith

private def graph (k : ℝ) (g : ℝ × ℝ) : Set Point :=
  {p | p.2 = eval g (abscissa k p)}

private lemma exists_graph {n : ℕ} {k : ℝ}
    (hk : ∀ p ∈ boundaryPoints n, ∀ q ∈ boundaryPoints n,
      p ≠ q → abscissa k q - abscissa k p ≠ 0)
    (L : {L // L ∈ lines n}) : ∃ g, L.val = graph k g := by
  obtain ⟨p, hp, q, hq, hne, hL⟩ := L.property
  let D := abscissa k q - abscissa k p
  have hD : D ≠ 0 := hk p hp q hq hne
  let m := (q.2 - p.2) / D
  have hm : m * D = q.2 - p.2 := div_mul_cancel₀ _ hD
  refine ⟨(m, p.2 - m * abscissa k p), ?_⟩
  rw [hL]
  ext r
  change (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1) ↔
    r.2 = m * abscissa k r + (p.2 - m * abscissa k p)
  let X := abscissa k r - abscissa k p
  have hdet :
      D * (r.2 - p.2) - (q.2 - p.2) * X =
        (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := by
    dsimp [D, X, abscissa]
    ring
  have hgraph : r.2 = m * abscissa k r + (p.2 - m * abscissa k p) ↔
      r.2 - p.2 = m * X := by
    dsimp [X]
    constructor <;> intro h <;> linear_combination h
  rw [hgraph, ← sub_eq_zero, ← hdet]
  constructor
  · intro h
    apply mul_left_cancel₀ hD
    linear_combination h - X * hm
  · intro h
    linear_combination D * h + X * hm

private lemma clear_eq_complement {n : ℕ} {k : ℝ} {f : {L // L ∈ lines n} → ℝ × ℝ}
    (hf : ∀ L, L.val = graph k (f L)) : complementOfLines n = clear k f := by
  ext p
  constructor
  · intro hp L hpL
    obtain ⟨a, ha, b, hb, hne, he⟩ := L.property
    apply hp
    refine ⟨a, ha, b, hb, hne, ?_⟩
    rw [← he, hf L]
    exact hpL
  · rintro hp ⟨a, ha, b, hb, hne, hpL⟩
    let L : {L // L ∈ lines n} := ⟨fullLine a b, ⟨a, ha, b, hb, hne, rfl⟩⟩
    apply hp L
    change p ∈ graph k (f L)
    rw [← hf L]
    exact hpL

private lemma slopes_differ {n : ℕ} (hn : 1 ≤ n) {k : ℝ}
    {f : {L // L ∈ lines n} → ℝ × ℝ}
    (hf : ∀ L, L.val = graph k (f L)) : ∃ i j, (f i).1 ≠ (f j).1 := by
  let i : {L // L ∈ lines n} := ⟨sideLine n 1, sideLine_mem hn 1⟩
  let j : {L // L ∈ lines n} := ⟨sideLine n 2, sideLine_mem hn 2⟩
  have intercept (L : {L // L ∈ lines n}) (h : (0 : Point) ∈ L.val) : (f L).2 = 0 := by
    rw [hf L] at h
    change (0 : ℝ) = eval (f L) (abscissa k (0 : Point)) at h
    simpa [eval, abscissa, eq_comm] using h
  have hi := intercept i (by rfl)
  have hj := intercept j (by rfl)
  refine ⟨i, j, fun he => ?_⟩
  have he' : f i = f j := Prod.ext he (hi.trans hj.symm)
  have h : i.val = j.val := by rw [hf i, hf j, he']
  have hp : ((0, 1) : Point) ∈ i.val := by rfl
  rw [h] at hp
  change (1 : ℝ) = 0 at hp
  exact one_ne_zero hp

private lemma cell_injOn {ι : Type*} (k : ℝ) (f : ι → ℝ × ℝ) :
    Set.InjOn (cell k f) {s | (cell k f s).Nonempty} := by
  rintro s ⟨p, hp⟩ t _ h
  exact (cell_sign hp).symm.trans (cell_sign (h ▸ hp))

private lemma regions_eq_cells {ι : Type*} [Finite ι] {n : ℕ} {k : ℝ} {f : ι → ℝ × ℝ}
    (he : complementOfLines n = clear k f) :
    regions n = cell k f '' {s | (cell k f s).Nonempty} := by
  ext C
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [he] at hp ⊢
    exact ⟨sign k f p, ⟨p, mem_cell_sign hp⟩, (component_eq_cell hp).symm⟩
  · rintro ⟨s, ⟨p, hp⟩, rfl⟩
    refine ⟨p, he.symm ▸ cell_clear hp, ?_⟩
    rw [he, component_eq_cell (cell_clear hp), cell_sign hp]

private lemma region_difference {ι : Type*} [Fintype ι] {n : ℕ} {k : ℝ} {f : ι → ℝ × ℝ}
    (he : complementOfLines n = clear k f) (hf : Function.Injective f)
    (hn : ∃ i j, (f i).1 ≠ (f j).1) :
    totalRegions n = boundedRegions n + 2 * Fintype.card ι := by
  let U := {s | ¬ Bornology.IsBounded (cell k f s)}
  let B := {C | C ∈ regions n ∧ Bornology.IsBounded C}
  have hnon {s : ι → Bool} (hs : s ∈ U) : (cell k f s).Nonempty := by
    by_contra h
    exact hs (by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact Bornology.isBounded_empty)
  have hr := regions_eq_cells he
  have hsub : B ⊆ regions n := fun _ h => h.1
  have hfin : (regions n).Finite := by
    rw [hr]
    exact (Set.toFinite _).image _
  have hu : regions n \ B = cell k f '' U := by
    ext C
    constructor
    · rintro ⟨hC, hB⟩
      have hC' := hr ▸ hC
      obtain ⟨s, _, rfl⟩ := hC'
      exact ⟨s, fun hb => hB ⟨hC, hb⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hr.symm ▸ mem_image_of_mem _ (hnon hs), fun h => hs h.2⟩
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  rw [hu, ((cell_injOn k f).mono (fun _ hs => hnon hs)).ncard_image,
    show U.ncard = 2 * Fintype.card ι from ncard_unbounded_sigs k hf hn, add_comm] at hcard
  exact hcard.symm

private lemma total_eq_bounded {n : ℕ} (hn : 1 ≤ n) :
    totalRegions n = boundedRegions n + 6 * (n ^ 2 + 1 - n) := by
  classical
  have hfin : (lines n).Finite := by rw [lines_eq_range hn]; exact Set.finite_range _
  let : Fintype {L // L ∈ lines n} := hfin.fintype
  obtain ⟨k, hk⟩ := transverse_abscissa hn
  let f (L : {L // L ∈ lines n}) := Classical.choose (exists_graph hk L)
  have hf (L : {L // L ∈ lines n}) : L.val = graph k (f L) :=
    Classical.choose_spec (exists_graph hk L)
  have hinj : Function.Injective f := by
    intro L M h
    apply Subtype.ext
    rw [hf L, hf M, h]
  rw [region_difference (clear_eq_complement hf) hinj (slopes_differ hn hf)]
  have hc : Fintype.card {L // L ∈ lines n} = (lines n).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc, lines_ncard hn]
  ring

end

end OMA.A343755

theorem OMA.solution : type_of% @OMA.S_oeis_a343755.main := by
  constructor
  · exact fun _ hn => OMA.A343755.total_eq_bounded hn
  · intro n hn
    rw [OMA.A343755.total_eq_bounded (by omega : 1 ≤ n)]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [OMA.S_oeis_a343755.baseValue666, Nat.succ_sub_one,
      show (m + 1) ^ 2 + 1 = (m ^ 2 + m + 1) + (m + 1) by ring, Nat.add_sub_cancel]
