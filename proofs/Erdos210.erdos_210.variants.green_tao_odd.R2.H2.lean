import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2

-- Problem: Step H2 of Erdős Problem 210 — green tao odd (reduction R2)
-- Credit: @goncalomsdias (retargeting) and @julianibarz (the proof: it is the proof of the
-- sibling step Erdos210.erdos_210.variants.green_tao_odd.R1.H2, PR #126525, CI green). R2.H2 has
-- the same conclusion as R1.H2 with one extra hypothesis, which is not needed. Only the import,
-- the `open` of `unique_core` (identical statement in R2) and the final theorem changed.

/-! The balanced ordinary-line bound via upper and lower envelopes. -/

open Finset Filter EuclideanGeometry
open scoped Classical Topology

open OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2 (unique_core)

namespace GreenTaoOdd

abbrev Point := ℝ²
abbrev Secant := AffineSubspace ℝ Point

structure Coordinates where
  x : Point → ℝ
  y : Point → ℝ
  injective : Function.Injective fun p => (x p, y p)
  x_lineMap : ∀ (p q : Point) (t : ℝ), x (AffineMap.lineMap p q t) = t * (x q - x p) + x p
  y_lineMap : ∀ (p q : Point) (t : ℝ), y (AffineMap.lineMap p q t) = t * (y q - y p) + y p

lemma mem_line_iff (C : Coordinates) {p q r : Point} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ (C.x q - C.x p) * (C.y r - C.y p) =
      (C.y q - C.y p) * (C.x r - C.x p) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [C.x_lineMap, C.y_lineMap]
    ring
  · intro h
    by_cases hx : C.x q - C.x p = 0
    · have hxp := sub_eq_zero.mp hx
      have hy : C.y q - C.y p ≠ 0 := by
        intro h'
        exact hpq (C.injective (Prod.ext hxp.symm (sub_eq_zero.mp h').symm))
      refine ⟨(C.y r - C.y p) / (C.y q - C.y p), C.injective (Prod.ext ?_ ?_)⟩
      · dsimp only
        rw [C.x_lineMap, hx, mul_zero, zero_add]
        rw [hx, zero_mul, eq_comm, mul_eq_zero] at h
        exact (sub_eq_zero.mp (h.resolve_left hy)).symm
      · dsimp only
        rw [C.y_lineMap, div_mul_cancel₀ _ hy, sub_add_cancel]
    · refine ⟨(C.x r - C.x p) / (C.x q - C.x p), C.injective (Prod.ext ?_ ?_)⟩
      · dsimp only
        rw [C.x_lineMap, div_mul_cancel₀ _ hx, sub_add_cancel]
      · dsimp only
        rw [C.y_lineMap]
        have hmul :
            (C.x r - C.x p) / (C.x q - C.x p) * (C.y q - C.y p) * (C.x q - C.x p) =
              (C.y r - C.y p) * (C.x q - C.x p) := calc
          _ = ((C.x r - C.x p) / (C.x q - C.x p) * (C.x q - C.x p)) *
              (C.y q - C.y p) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hx]; linarith only [h]
        have h' := mul_right_cancel₀ hx hmul
        linarith only [h']

lemma coordinates_on_line {a b : Point} (hab : a ≠ b) :
    ∃ C : Coordinates, C.x a = 0 ∧ C.x b = 0 := by
  classical
  have ex : ∃ i : Fin 2, b i ≠ a i := by
    by_contra! h
    exact hab (by ext i; exact (h i).symm)
  obtain ⟨i, hi⟩ := ex
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij (k : Fin 2) : k = i ∨ k = j := by
    fin_cases i <;> fin_cases k <;> simp [j]
  let m := (b j - a j) / (b i - a i)
  let x (p : Point) := p j - a j - m * (p i - a i)
  let y (p : Point) := p i
  have hxy : Function.Injective (fun p => (x p, y p)) := by
    intro p q he
    have hy : p i = q i := congrArg Prod.snd he
    have hx : x p = x q := congrArg Prod.fst he
    unfold x at hx
    ext k
    rcases hij k with rfl | rfl
    · exact hy
    · rw [hy] at hx
      linarith
  have coord (p q : Point) (t : ℝ) (k : Fin 2) :
      (AffineMap.lineMap p q t) k = t * (q k - p k) + p k := by
    rw [AffineMap.lineMap_apply_module']
    rfl
  have hx' (p q : Point) (t : ℝ) :
      x (AffineMap.lineMap p q t) = t * (x q - x p) + x p := by
    simp only [x, coord]
    ring
  refine ⟨⟨x, y, hxy, hx', fun p q t => coord p q t i⟩, ?_, ?_⟩
  · change x a = 0
    simp [x]
  · change x b = 0
    simp only [x, m, div_mul_cancel₀ _ (sub_ne_zero.mpr hi), sub_self]

lemma on_line_iff_x_zero (C : Coordinates) {a b r : Point} (hab : a ≠ b)
    (ha : C.x a = 0) (hb : C.x b = 0) :
    r ∈ line[ℝ, a, b] ↔ C.x r = 0 := by
  have hY : C.y b - C.y a ≠ 0 := by
    intro he
    exact hab (C.injective (Prod.ext (ha.trans hb.symm) (sub_eq_zero.mp he).symm))
  rw [mem_line_iff C hab, ha, hb, sub_self, zero_mul, sub_zero, eq_comm, mul_eq_zero]
  simp [hY]

noncomputable def graphSlope (C : Coordinates) (p : Point) : ℝ := -(C.x p)⁻¹

noncomputable def graphIntercept (C : Coordinates) (p : Point) : ℝ := C.y p / C.x p

lemma graph_inj (C : Coordinates) (T : Finset Point) (hT : ∀ p ∈ T, C.x p ≠ 0) :
    Set.InjOn (fun p => (graphSlope C p, graphIntercept C p)) (T : Set Point) := by
  intro p hp q hq he
  have hx : C.x p = C.x q := inv_injective (neg_inj.mp (congrArg Prod.fst he))
  have hy : graphIntercept C p = graphIntercept C q := congrArg Prod.snd he
  unfold graphIntercept at hy
  rw [← hx, div_left_inj' (hT p hp)] at hy
  exact C.injective (Prod.ext hx hy)

lemma graph_eval (C : Coordinates) (p : Point) (t : ℝ) :
    graphSlope C p * t + graphIntercept C p = (C.y p - t) / C.x p := by
  unfold graphSlope graphIntercept
  rw [neg_mul, ← div_eq_inv_mul, sub_div]
  ring

lemma graph_agree_of_mixed (C : Coordinates) {p a q : Point}
    (hp : C.x p ≠ 0) (hq : C.x q ≠ 0) (ha : C.x a = 0)
    (hl : q ∈ line[ℝ, p, a]) :
    graphSlope C q * C.y a + graphIntercept C q =
      graphSlope C p * C.y a + graphIntercept C p := by
  have hne : p ≠ a := fun e => hp (e ▸ ha)
  have he := (mem_line_iff C hne).mp hl
  rw [ha] at he
  rw [graph_eval, graph_eval, div_eq_div_iff hq hp]
  linarith only [he]

lemma graph_fiber (C : Coordinates) {p q : Point} (hpx : C.x p ≠ C.x q) :
    ∃ t v : ℝ, ∀ r ∈ line[ℝ, p, q], C.x r ≠ 0 →
      graphSlope C r * t + graphIntercept C r = v := by
  let v := (C.y q - C.y p) / (C.x q - C.x p)
  let t := C.y p - v * C.x p
  have hv : v * (C.x q - C.x p) = C.y q - C.y p :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hpx.symm)
  refine ⟨t, v, ?_⟩
  intro r hr hx
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [graph_eval, div_eq_iff hx, ← hu, C.x_lineMap, C.y_lineMap]
  dsimp only [t]
  linear_combination -u * hv

lemma graph_parallel (C : Coordinates) {p q : Point} (hpx : C.x p = C.x q)
    {r : Point} (hr : r ∈ line[ℝ, p, q]) :
    graphSlope C r = graphSlope C p := by
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [graphSlope, graphSlope, ← hu, C.x_lineMap, ← hpx, sub_self, mul_zero, zero_add]

end GreenTaoOdd

namespace GreenTaoOdd

variable {P A : Type*} [DecidableEq P]

def value (slope intercept : P → ℝ) (p : P) (t : ℝ) : ℝ :=
  slope p * t + intercept p

def strictTop (T : Finset P) (F : P → ℝ → ℝ) (t : ℝ) (p : P) : Prop :=
  ∀ q ∈ T, q ≠ p → F q t < F p t

noncomputable def upper (T : Finset P) (F : P → ℝ → ℝ) : Finset P :=
  T.filter fun p => ∃ t, strictTop T F t p

def neg (F : P → ℝ → ℝ) (p : P) (t : ℝ) : ℝ := - F p t

noncomputable def exposed (T : Finset P) (F : P → ℝ → ℝ) : Finset P :=
  upper T F ∪ upper T (neg F)

lemma exposed_subset (T : Finset P) (F : P → ℝ → ℝ) : exposed T F ⊆ T := by
  intro p hp
  rcases mem_union.mp hp with h | h <;> exact (mem_filter.mp h).1

/-- At most two exposed functions belong to an affine one-parameter family. -/
lemma exposed_card_le_two (T : Finset P) (F : P → ℝ → ℝ)
    (S : Finset P) (hS : S ⊆ T) (g : P → ℝ)
    (ha : ∀ t, ∃ m b : ℝ, ∀ p ∈ S, F p t = m * g p + b) :
    (S.filter (· ∈ exposed T F)).card ≤ 2 := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := S.exists_min_image g hn
    obtain ⟨q, hq, hmax⟩ := S.exists_max_image g hn
    have hsub : S.filter (· ∈ exposed T F) ⊆ {p, q} := by
      intro r hr
      obtain ⟨hrS, hrH⟩ := mem_filter.mp hr
      by_contra hrnot
      have hrp : r ≠ p := fun e => hrnot (by simp [e])
      have hrq : r ≠ q := fun e => hrnot (by simp [e])
      have hmin' := hmin r hrS
      have hmax' := hmax r hrS
      rcases mem_union.mp hrH with ht | ht
      · obtain ⟨t, ht⟩ := (mem_filter.mp ht).2
        obtain ⟨m, b, hf⟩ := ha t
        by_cases hm : 0 ≤ m
        · have hlt := ht q (hS hq) hrq.symm
          rw [hf q hq, hf r hrS] at hlt
          linarith [mul_le_mul_of_nonneg_left hmax' hm]
        · have hlt := ht p (hS hp) hrp.symm
          rw [hf p hp, hf r hrS] at hlt
          linarith [mul_le_mul_of_nonpos_left hmin' (le_of_not_ge hm)]
      · obtain ⟨t, ht⟩ := (mem_filter.mp ht).2
        obtain ⟨m, b, hf⟩ := ha t
        by_cases hm : 0 ≤ m
        · have hlt := ht p (hS hp) hrp.symm
          change -F p t < -F r t at hlt
          rw [hf p hp, hf r hrS] at hlt
          linarith [mul_le_mul_of_nonneg_left hmin' hm]
        · have hlt := ht q (hS hq) hrq.symm
          change -F q t < -F r t at hlt
          rw [hf q hq, hf r hrS] at hlt
          linarith [mul_le_mul_of_nonpos_left hmax' (le_of_not_ge hm)]
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

lemma eventually_top (T : Finset P) (slope intercept : P → ℝ)
    (hinj : Set.InjOn (fun p => (slope p, intercept p)) (T : Set P))
    (hT : T.Nonempty) :
    ∃ p ∈ T, ∀ᶠ t in atTop, strictTop T (value slope intercept) t p := by
  classical
  obtain ⟨p₀, p₀T, hmax⟩ := T.exists_max_image slope hT
  let K := T.filter (fun p => slope p = slope p₀)
  obtain ⟨p, hpK, hmax'⟩ := K.exists_max_image intercept ⟨p₀, mem_filter.mpr ⟨p₀T, rfl⟩⟩
  obtain ⟨hpT, hp⟩ := mem_filter.mp hpK
  refine ⟨p, hpT, (T.eventually_all).mpr ?_⟩
  intro q hq
  by_cases heq : q = p
  · simp [heq]
  · have hle : slope q ≤ slope p := hp ▸ hmax q hq
    rcases eq_or_lt_of_le hle with he | hl
    · have hqK : q ∈ K := mem_filter.mpr ⟨hq, he.trans hp⟩
      have hne : intercept q ≠ intercept p := fun h => heq (hinj hq hpT (Prod.ext he h))
      exact Eventually.of_forall (fun t _ => by
        change slope q * t + intercept q < slope p * t + intercept p
        rw [he]
        linarith only [lt_of_le_of_ne (hmax' q hqK) hne])
    · filter_upwards [eventually_gt_atTop ((intercept q - intercept p) /
        (slope p - slope q))] with t ht _
      have hmul := (div_lt_iff₀ (sub_pos.mpr hl)).mp ht
      change slope q * t + intercept q < slope p * t + intercept p
      linarith

/-- At a tie the function active just to its left can never be maximal again. -/
lemma top_left (T : Finset P) (slope intercept : P → ℝ)
    (hinj : Set.InjOn (fun p => (slope p, intercept p)) (T : Set P))
    (hT : T.Nonempty) (t : ℝ)
    (ht : ¬ ∃ p ∈ T, strictTop T (value slope intercept) t p) :
    ∃ p ∈ upper T (value slope intercept),
      (∀ q ∈ T, value slope intercept q t ≤ value slope intercept p t) ∧
      ∀ x > t, ¬ (∀ q ∈ T, value slope intercept q x ≤ value slope intercept p x) := by
  classical
  let F := value slope intercept
  obtain ⟨p₀, p₀T, hm⟩ := T.exists_max_image (fun p => F p t) hT
  let M := T.filter (fun p => F p t = F p₀ t)
  obtain ⟨p, hpM, hs⟩ := M.exists_min_image slope ⟨p₀, mem_filter.mpr ⟨p₀T, rfl⟩⟩
  obtain ⟨hpT, hpTop⟩ := mem_filter.mp hpM
  have htop (q : P) (hq : q ∈ T) : F q t ≤ F p t := hpTop ▸ hm q hq
  have hsl (q : P) (hq : q ∈ T) (hne : q ≠ p) (hv : F q t = F p t) : slope p < slope q := by
    have hqM : q ∈ M := mem_filter.mpr ⟨hq, hv.trans hpTop⟩
    refine lt_of_le_of_ne (hs q hqM) (fun he => hne (hinj hq hpT (Prod.ext he.symm ?_)))
    change slope q * t + intercept q = slope p * t + intercept p at hv
    rw [he] at hv
    linarith
  have hevent : ∀ᶠ x in 𝓝[<] t, strictTop T F x p := by
    apply (T.eventually_all).mpr
    intro q hq
    by_cases hne : q = p
    · simp [hne]
    rcases eq_or_lt_of_le (htop q hq) with he | hl
    · have hsl' := hsl q hq hne he
      filter_upwards [self_mem_nhdsWithin (s := Set.Iio t) (a := t)] with x hx _
      have hmul := mul_pos (sub_pos.mpr hsl') (sub_pos.mpr (Set.mem_Iio.mp hx))
      change slope q * t + intercept q = slope p * t + intercept p at he
      change slope q * x + intercept q < slope p * x + intercept p
      linarith
    · have hcont (r : P) : Continuous (F r) := by
        change Continuous (fun x => slope r * x + intercept r)
        fun_prop
      filter_upwards [((hcont q).continuousAt.eventually_lt (hcont p).continuousAt hl).filter_mono
        (nhdsWithin_le_nhds (s := Set.Iio t))] with x hx _
      exact hx
  obtain ⟨x, hx⟩ := hevent.exists
  refine ⟨p, mem_filter.mpr ⟨hpT, x, hx⟩, htop, ?_⟩
  have hex : ∃ q ∈ T, q ≠ p ∧ F q t = F p t := by
    by_contra h
    apply ht
    refine ⟨p, hpT, fun q hq hne => lt_of_le_of_ne (htop q hq) ?_⟩
    exact fun e => h ⟨q, hq, hne, e⟩
  obtain ⟨q, hq, hne, he⟩ := hex
  have hs' := hsl q hq hne he
  intro y hy hp
  have hpy := hp q hq
  have hmul := mul_pos (sub_pos.mpr hs') (sub_pos.mpr hy)
  change slope q * y + intercept q ≤ slope p * y + intercept p at hpy
  change slope q * t + intercept q = slope p * t + intercept p at he
  linarith

lemma bad_upper_bound (T : Finset P) (slope intercept : P → ℝ)
    (hinj : Set.InjOn (fun p => (slope p, intercept p)) (T : Set P))
    (hT : T.Nonempty) (D : Finset A) (time : A → ℝ)
    (htime : Set.InjOn time (D : Set A)) :
    (D.filter (fun a => ¬ ∃ p ∈ T, strictTop T (value slope intercept) (time a) p)).card + 1
      ≤ (upper T (value slope intercept)).card := by
  classical
  let F := value slope intercept
  let Bad := D.filter (fun a => ¬ ∃ p ∈ T, strictTop T F (time a) p)
  let H := upper T F
  obtain ⟨p₀, hp₀T, he⟩ := eventually_top T slope intercept hinj hT
  obtain ⟨bound, hb⟩ := eventually_atTop.mp he
  have hp₀H : p₀ ∈ H := mem_filter.mpr ⟨hp₀T, bound, hb bound le_rfl⟩
  let prop (a : A) (p : P) := p ∈ H ∧
    (∀ q ∈ T, F q (time a) ≤ F p (time a)) ∧
    ∀ x > time a, ¬ (∀ q ∈ T, F q x ≤ F p x)
  have ex (a : A) (ha : a ∈ Bad) : ∃ p, prop a p :=
    top_left T slope intercept hinj hT (time a) (mem_filter.mp ha).2
  let pick (a : A) (ha : a ∈ Bad) := Classical.choose (ex a ha)
  have hprop (a : A) (ha : a ∈ Bad) : prop a (pick a ha) := Classical.choose_spec (ex a ha)
  let f (a : A) := if ha : a ∈ Bad then pick a ha else p₀
  have hcard : Bad.card ≤ (H.erase p₀).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      have ha' : a ∈ Bad := ha
      have hpa := hprop a ha'
      have hne : pick a ha' ≠ p₀ := by
        intro e
        have hle := hb (max bound (time a + 1)) (le_max_left _ _)
        have hlt : time a < max bound (time a + 1) := by
          linarith [le_max_right bound (time a + 1)]
        apply hpa.2.2 _ hlt
        intro q hq
        by_cases hq' : q = p₀
        · simp [hq', e]
        · exact (hle q hq hq').le.trans_eq (by rw [e])
      change f a ∈ H.erase p₀
      simpa only [f, dif_pos ha'] using (mem_erase.mpr ⟨hne, hpa.1⟩ : pick a ha' ∈ H.erase p₀)
    · intro a ha b hb heq
      have ha' : a ∈ Bad := ha
      have hb' : b ∈ Bad := hb
      change f a = f b at heq
      simp only [f, dif_pos ha', dif_pos hb'] at heq
      apply htime (mem_filter.mp ha').1 (mem_filter.mp hb').1
      rcases lt_trichotomy (time a) (time b) with h | h | h
      · exact ((hprop a ha').2.2 _ h (heq.symm ▸ (hprop b hb').2.1)).elim
      · exact h
      · exact ((hprop b hb').2.2 _ h (heq ▸ (hprop a ha').2.1)).elim
  change Bad.card + 1 ≤ H.card
  rw [card_erase_of_mem hp₀H] at hcard
  have hpos := card_pos.mpr ⟨p₀, hp₀H⟩
  omega

/-- A function exposed on both envelopes has one of the two extreme slopes. -/
lemma overlap_upper_bound (T : Finset P) (slope intercept : P → ℝ)
    (hT : 2 ≤ T.card) :
    (upper T (value slope intercept) ∩ upper T (neg (value slope intercept))).card ≤ 2 := by
  classical
  let F := value slope intercept
  let pos := T.filter fun p => ∀ q ∈ T, q ≠ p → slope q < slope p
  let negs := T.filter fun p => ∀ q ∈ T, q ≠ p → slope p < slope q
  have hpos : pos.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hne
    exact (lt_asymm ((mem_filter.mp hp).2 q (mem_filter.mp hq).1 (Ne.symm hne))
      ((mem_filter.mp hq).2 p (mem_filter.mp hp).1 hne))
  have hneg : negs.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra hne
    exact (lt_asymm ((mem_filter.mp hp).2 q (mem_filter.mp hq).1 (Ne.symm hne))
      ((mem_filter.mp hq).2 p (mem_filter.mp hp).1 hne))
  have hsub : upper T F ∩ upper T (neg F) ⊆ pos ∪ negs := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_inter.mp hp
    obtain ⟨hpT, x, hpx⟩ := mem_filter.mp hp₁
    obtain ⟨_, y, hpy⟩ := mem_filter.mp hp₂
    have hxy (q : P) (hq : q ∈ T) (hne : q ≠ p) :
        0 < (slope p - slope q) * (x - y) := by
      have hx := hpx q hq hne
      have hy := hpy q hq hne
      change slope q * x + intercept q < slope p * x + intercept p at hx
      change -(slope q * y + intercept q) < -(slope p * y + intercept p) at hy
      linarith
    rcases lt_trichotomy y x with hl | hl | hl
    · apply mem_union.mpr
      left
      refine mem_filter.mpr ⟨hpT, fun q hq hne => sub_pos.mp ?_⟩
      exact pos_of_mul_pos_left (hxy q hq hne) (sub_nonneg.mpr hl.le)
    · have hpos' : (T.erase p).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem hpT]
        omega
      obtain ⟨q, hq⟩ := hpos'
      have h := hxy q (mem_erase.mp hq).2 (mem_erase.mp hq).1
      rw [hl, sub_self, mul_zero] at h
      exact (lt_irrefl _ h).elim
    · apply mem_union.mpr
      right
      refine mem_filter.mpr ⟨hpT, fun q hq hne => sub_neg.mp ?_⟩
      exact neg_of_mul_pos_left (hxy q hq hne) (sub_nonpos.mpr hl.le)
  calc
    _ ≤ (pos ∪ negs).card := card_le_card hsub
    _ ≤ pos.card + negs.card := card_union_le _ _
    _ ≤ 2 := by omega

/-- Each chosen parameter has two extrema, with at most one tied extremum per exposed point overall. -/
lemma support_count (T : Finset P) (slope intercept : P → ℝ)
    (hinj : Set.InjOn (fun p => (slope p, intercept p)) (T : Set P))
    (hT : 2 ≤ T.card) (D : Finset A) (time : A → ℝ)
    (htime : Set.InjOn time (D : Set A)) :
    let F := value slope intercept
    let G := (T ×ˢ D).filter (fun z =>
      strictTop T F (time z.2) z.1 ∨ strictTop T (neg F) (time z.2) z.1)
    2 * D.card ≤ G.card + (exposed T F).card := by
  classical
  let F := value slope intercept
  let st (z : P × A) := strictTop T F (time z.2) z.1
  let sb (z : P × A) := strictTop T (neg F) (time z.2) z.1
  let Tops := (T ×ˢ D).filter st
  let Bots := (T ×ˢ D).filter sb
  let GoodTop := D.filter (fun a => ∃ p ∈ T, strictTop T F (time a) p)
  let GoodBot := D.filter (fun a => ∃ p ∈ T, strictTop T (neg F) (time a) p)
  let BadTop := D.filter (fun a => ¬ ∃ p ∈ T, strictTop T F (time a) p)
  let BadBot := D.filter (fun a => ¬ ∃ p ∈ T, strictTop T (neg F) (time a) p)
  have hT' := card_pos.mp (by omega : 0 < T.card)
  have hbt : BadTop.card + 1 ≤ (upper T F).card :=
    bad_upper_bound T slope intercept hinj hT' D time htime
  have hneg : value (fun p => - slope p) (fun p => - intercept p) = neg F := by
    funext p t
    dsimp [value, F, neg]
    ring
  have hinj' : Set.InjOn (fun p => (-slope p, -intercept p)) (T : Set P) := by
    intro p hp q hq he
    apply hinj hp hq
    exact Prod.ext (neg_inj.mp (congrArg Prod.fst he)) (neg_inj.mp (congrArg Prod.snd he))
  have hbb := bad_upper_bound T (fun p => -slope p) (fun p => -intercept p) hinj' hT' D time htime
  rw [hneg] at hbb
  change BadBot.card + 1 ≤ (upper T (neg F)).card at hbb
  have ht : GoodTop.card + BadTop.card = D.card := card_filter_add_card_filter_not _
  have hb : GoodBot.card + BadBot.card = D.card := card_filter_add_card_filter_not _
  have image_eq (predicate : P → A → Prop) :
      ((T ×ˢ D).filter (fun z => predicate z.1 z.2)).image Prod.snd =
        D.filter (fun a => ∃ p ∈ T, predicate p a) := by
    ext a
    constructor
    · intro ha
      obtain ⟨⟨p, b⟩, h, rfl⟩ := mem_image.mp ha
      obtain ⟨hm, hpred⟩ := mem_filter.mp h
      obtain ⟨hp, hd⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨hd, p, hp, hpred⟩
    · intro ha
      obtain ⟨hd, p, hp, hpred⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨(p, a), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hd⟩, hpred⟩, rfl⟩
  have heT : Tops.image Prod.snd = GoodTop := image_eq (fun p a => strictTop T F (time a) p)
  have heB : Bots.image Prod.snd = GoodBot := image_eq (fun p a => strictTop T (neg F) (time a) p)
  have hcT : GoodTop.card ≤ Tops.card := heT ▸ card_image_le
  have hcB : GoodBot.card ≤ Bots.card := heB ▸ card_image_le
  have hd : Disjoint Tops Bots := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hm, ht'⟩ := mem_filter.mp hz
    have hb' := (mem_filter.mp hz').2
    have hzT := (mem_product.mp hm).1
    have hn : (T.erase z.1).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hzT]
      omega
    obtain ⟨q, hq⟩ := hn
    obtain ⟨hne, hqT⟩ := mem_erase.mp hq
    have hh := ht' q hqT hne
    have hh' := hb' q hqT hne
    change -F q (time z.2) < -F z.1 (time z.2) at hh'
    linarith
  have hG : (T ×ˢ D).filter (fun z => st z ∨ sb z) = Tops ∪ Bots := by
    ext z
    simp [Tops, Bots, and_or_left]
  have hU := card_union_add_card_inter (upper T F) (upper T (neg F))
  have hI := overlap_upper_bound T slope intercept hT
  change 2 * D.card ≤ ((T ×ˢ D).filter (fun z => st z ∨ sb z)).card + (exposed T F).card
  rw [hG, card_union_of_disjoint hd]
  change (exposed T F).card + _ = _ at hU
  change (upper T F ∩ upper T (neg F)).card ≤ 2 at hI
  omega

end GreenTaoOdd

namespace GreenTaoOdd

noncomputable def secant (x : Point × Point) : Secant := line[ℝ, x.1, x.2]

noncomputable def offSecants (T : Finset Point) : Finset Secant := T.offDiag.image secant

def meets (A : Finset Point) (l : Secant) : Prop := ∃ a ∈ A, a ∈ l

noncomputable def onSecant (T : Finset Point) (l : Secant) : Finset Point :=
  T.filter (· ∈ l)

def blocked (T : Finset Point) (p a : Point) : Prop :=
  ∃ q ∈ T.erase p, q ∈ line[ℝ, p, a]

noncomputable def clearCenters (A T : Finset Point) (p : Point) : Finset Point :=
  A.filter fun a => ¬ blocked T p a

noncomputable def mixedPairs (A T H : Finset Point) : Finset (Point × Point) :=
  (H ×ˢ A).filter fun x => ¬ blocked T x.1 x.2

noncomputable def offOrdinary (A T : Finset Point) : Finset Secant :=
  (offSecants T).filter fun l => (onSecant T l).card = 2 ∧ ¬ meets A l

noncomputable def weight (A T : Finset Point) (l : Secant) : ℕ :=
  (onSecant T l).card - 1 - if meets A l then 1 else 0

lemma offSecant_two {T : Finset Point} {l : Secant} (hl : l ∈ offSecants T) :
    2 ≤ (onSecant T l).card := by
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hl
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
  have hpair : ({p, q} : Finset Point) ⊆ onSecant T (secant (p,q)) := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ _ _⟩
    · obtain rfl := mem_singleton.mp hr
      exact mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ _ _⟩
  simpa [hne] using card_le_card hpair

lemma card_mixedPairs (A T H : Finset Point) :
    (mixedPairs A T H).card = ∑ p ∈ H, (clearCenters A T p).card := by
  classical
  let f (p : Point) : Finset (Point × Point) := (clearCenters A T p).image (fun a => (p, a))
  have hdisj : (H : Set Point).PairwiseDisjoint f := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    obtain ⟨b, hb, he⟩ := mem_image.mp hy
    exact hpq (congrArg Prod.fst he).symm
  have he : mixedPairs A T H = H.biUnion f := by
    ext x
    rcases x with ⟨p, a⟩
    constructor
    · intro hx
      obtain ⟨hm, hc⟩ := mem_filter.mp hx
      obtain ⟨hp, ha⟩ := mem_product.mp hm
      exact mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hc⟩, rfl⟩⟩
    · intro hx
      obtain ⟨q, hq, h⟩ := mem_biUnion.mp hx
      obtain ⟨b, hb, he'⟩ := mem_image.mp h
      cases he'
      have hb' := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hq, hb'.1⟩, hb'.2⟩
  rw [he, card_biUnion hdisj]
  apply sum_congr rfl
  intro p hp
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

/-- Count the off-line partners and chosen centers in the pencil through one point. -/
lemma pencil_count (A T : Finset Point) (L : Secant)
    (hA : ∀ a ∈ A, a ∈ L) (hT : ∀ p ∈ T, p ∉ L)
    (hsize : A.card = T.card - 1) (p : Point) (hp : p ∈ T) :
    (clearCenters A T p).card = ∑ l ∈ (offSecants T).filter (fun l => p ∈ l), weight A T l := by
  classical
  let Q := (offSecants T).filter (fun l => p ∈ l)
  let D := A.filter (blocked T p)
  let B := Q.filter (meets A)
  let f (q : Point) := line[ℝ,p,q]
  let c (l : Secant) := onSecant T l
  have hmap (q : Point) (hq : q ∈ T.erase p) : f q ∈ Q := by
    obtain ⟨hqp, hqT⟩ := mem_erase.mp hq
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(p,q), mem_offDiag.mpr ⟨hp,hqT,hqp.symm⟩,rfl⟩,
      left_mem_affineSpan_pair ℝ p q⟩
  have hfiber (l : Secant) (hl : l ∈ Q) : (T.erase p).filter (fun q => f q = l) =
      (c l).erase p := by
    ext q
    constructor
    · intro hq
      obtain ⟨hq, hl'⟩ := mem_filter.mp hq
      obtain ⟨hne, hqT⟩ := mem_erase.mp hq
      exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hqT, hl' ▸ right_mem_affineSpan_pair ℝ p q⟩⟩
    · intro hq
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      obtain ⟨hqT, hqL⟩ := mem_filter.mp hq
      obtain ⟨hql, hpL⟩ := mem_filter.mp hl
      obtain ⟨r, hr, hl'⟩ := mem_image.mp hql
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hqT⟩, by
        rw [← hl'] at hpL hqL ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne.symm⟩
  have hsum : ∑ l ∈ Q, ((c l).card - 1) = T.card - 1 := by
    have hfilter : (T.erase p).filter (fun q => f q ∈ Q) = T.erase p :=
      filter_true_of_mem hmap
    have h := sum_card_fiberwise_eq_card_filter (T.erase p) Q f
    rw [hfilter, card_erase_of_mem hp] at h
    rw [← h]
    apply sum_congr rfl
    intro l hl
    rw [hfiber l hl]
    have hp' : p ∈ c l := mem_filter.mpr ⟨hp,(mem_filter.mp hl).2⟩
    exact (card_erase_of_mem hp').symm
  have himage : D.image f = B := by
    ext l
    constructor
    · intro hl
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
      obtain ⟨haA, q, hq, hqL⟩ := mem_filter.mp ha
      have he : f q = f a := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p a) hqL (mem_erase.mp hq).1.symm
      exact mem_filter.mpr ⟨he ▸ hmap q hq, a, haA, right_mem_affineSpan_pair ℝ p a⟩
    · intro hl
      obtain ⟨hlQ, a, ha, haL⟩ := mem_filter.mp hl
      obtain ⟨hlT,hpL⟩ := mem_filter.mp hlQ
      obtain ⟨⟨u,v⟩, huv, hline⟩ := mem_image.mp hlT
      obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp huv
      have hpa : p ≠ a := fun e => hT p hp (e ▸ hA a ha)
      have hfa : f a = l := by
        rw [← hline] at hpL haL ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL haL hpa
      have ex : ∃ q ∈ T.erase p, q ∈ l := by
        by_cases e : u = p
        · exact ⟨v, mem_erase.mpr ⟨fun e' => hne (e.trans e'.symm), hv⟩,
            hline ▸ right_mem_affineSpan_pair ℝ u v⟩
        · exact ⟨u, mem_erase.mpr ⟨e,hu⟩, hline ▸ left_mem_affineSpan_pair ℝ u v⟩
      obtain ⟨q,hq,hqL⟩ := ex
      have hqF : q ∈ f a := hfa.symm ▸ hqL
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,q,hq,hqF⟩,hfa⟩
  have hB : B.card = D.card := by
    rw [← himage]
    apply card_image_of_injOn
    intro a ha b hb he
    have ha' := (mem_filter.mp (show a ∈ D from ha)).1
    have hb' := (mem_filter.mp (show b ∈ D from hb)).1
    exact (unique_core L (hT p hp) (hA a ha') (hA b hb')
      (show b ∈ f a from he.symm ▸ right_mem_affineSpan_pair ℝ p b)).symm
  have hD : D.card + (clearCenters A T p).card = A.card :=
    card_filter_add_card_filter_not _
  have hw : ∑ l ∈ Q, (weight A T l + if meets A l then 1 else 0) =
      ∑ l ∈ Q, ((c l).card - 1) := by
    apply sum_congr rfl
    intro l hl
    have ht := offSecant_two (mem_filter.mp hl).1
    change 2 ≤ (c l).card at ht
    change (c l).card - 1 - (if meets A l then 1 else 0) +
      (if meets A l then 1 else 0) = (c l).card - 1
    have hle : (if meets A l then 1 else 0) ≤ (c l).card - 1 := by
      split <;> omega
    exact Nat.sub_add_cancel hle
  rw [sum_add_distrib, ← card_filter, hsum] at hw
  change (∑ l ∈ Q, weight A T l) + B.card = T.card - 1 at hw
  change (clearCenters A T p).card = ∑ l ∈ Q, weight A T l
  omega

/-- Sum the pencil counts by secants instead of by points. -/
lemma mixed_weight (A T H : Finset Point) (L : Secant)
    (hA : ∀ a ∈ A, a ∈ L) (hT : ∀ p ∈ T, p ∉ L)
    (hsize : A.card = T.card - 1) (hH : H ⊆ T) :
    (mixedPairs A T H).card = ∑ l ∈ offSecants T, (onSecant H l).card * weight A T l := by
  classical
  rw [card_mixedPairs]
  calc
    _ = ∑ p ∈ H, ∑ l ∈ (offSecants T).filter (fun l => p ∈ l), weight A T l := by
      apply sum_congr rfl
      intro p hp
      exact pencil_count A T L hA hT hsize p (hH hp)
    _ = ∑ p ∈ H, ∑ l ∈ offSecants T, if p ∈ l then weight A T l else 0 := by
      simp only [Finset.sum_filter]
    _ = ∑ l ∈ offSecants T, ∑ p ∈ H, if p ∈ l then weight A T l else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l _
      rw [← sum_filter]
      simp [onSecant, Nat.mul_comm]

lemma ordinary_of_exact_pair {s : Finset Point} (p q : Point)
    (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q)
    (h : ∀ r ∈ s, r ∈ line[ℝ, p, q] → r = p ∨ r = q) :
    secant (p, q) ∈ ordinaryLines s := by
  apply mem_ordinaryLines.mpr
  refine ⟨⟨p, hp, q, hq, hne, rfl⟩, card_eq_two.mpr ⟨p, q, hne, ?_⟩⟩
  ext r
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · exact fun ⟨hr, hl⟩ => h r hr hl
  · rintro (rfl | rfl)
    · exact ⟨hp, left_mem_affineSpan_pair ℝ _ _⟩
    · exact ⟨hq, right_mem_affineSpan_pair ℝ _ _⟩

lemma ordinary_count (s : Finset Point) (L : Secant) :
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    (mixedPairs A T T).card + (offOrdinary A T).card ≤ (ordinaryLines s).card := by
  classical
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  let M := mixedPairs A T T
  let U := offOrdinary A T
  have onL (p : Point) (hp : p ∈ A) : p ∈ s ∧ p ∈ L := mem_filter.mp hp
  have offL (p : Point) (hp : p ∈ T) : p ∈ s ∧ p ∉ L := mem_filter.mp hp
  have separate {x : Point × Point} (hx : x ∈ M) :
      x.1 ∈ T ∧ x.2 ∈ A ∧ ¬ blocked T x.1 x.2 := by
    obtain ⟨hm, h⟩ := mem_filter.mp hx
    exact ⟨(mem_product.mp hm).1, (mem_product.mp hm).2,h⟩
  have hi : (M.image secant).card = M.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    obtain ⟨xT, xA, hgood⟩ := separate (show x ∈ M from hx)
    obtain ⟨yT, yA, _⟩ := separate (show y ∈ M from hy)
    have hy₁ : y.1 ∈ secant x := eq.symm ▸ left_mem_affineSpan_pair ℝ y.1 y.2
    have hy₂ : y.2 ∈ secant x := eq.symm ▸ right_mem_affineSpan_pair ℝ y.1 y.2
    have e₁ : x.1 = y.1 := by
      by_contra he
      exact hgood ⟨y.1, mem_erase.mpr ⟨Ne.symm he,yT⟩,hy₁⟩
    have e₂ := unique_core L (offL _ xT).2 (onL _ xA).2 (onL _ yA).2 hy₂
    exact Prod.ext e₁ e₂.symm
  have hM : M.image secant ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨hT,hA,hn⟩ := separate hx
    have hne : x.1 ≠ x.2 := fun e => (offL _ hT).2 (e ▸ (onL _ hA).2)
    apply ordinary_of_exact_pair x.1 x.2 (offL _ hT).1 (onL _ hA).1 hne
    intro r hr hl
    by_cases h : r ∈ L
    · exact Or.inr (unique_core L (offL _ hT).2 (onL _ hA).2 h hl)
    · left
      by_contra e
      exact hn ⟨r, mem_erase.mpr ⟨e,mem_filter.mpr ⟨hr,h⟩⟩,hl⟩
  have hU : U ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨hlT, hcard, hnone⟩ := mem_filter.mp hl
    obtain ⟨⟨p,q⟩,hpq,he⟩ := mem_image.mp hlT
    obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hpq
    have hfilter : s.filter (· ∈ l) = onSecant T l := by
      ext r
      constructor
      · intro hr
        obtain ⟨hr,hrL⟩ := mem_filter.mp hr
        have hnot : r ∉ L := fun h => hnone ⟨r,mem_filter.mpr ⟨hr,h⟩,hrL⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hnot⟩,hrL⟩
      · intro hr
        obtain ⟨hr,hrL⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨(offL r hr).1,hrL⟩
    exact mem_ordinaryLines.mpr ⟨⟨p,(offL _ hp).1,q,(offL _ hq).1,hne,he⟩,hfilter.symm ▸ hcard⟩
  have hd : Disjoint (M.image secant) U := by
    apply disjoint_left.mpr
    intro l hl hl'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp hl').2.2
      ⟨x.2,(separate hx).2.1,right_mem_affineSpan_pair ℝ x.1 x.2⟩
  change M.card + U.card ≤ _
  rw [← hi, ← card_union_of_disjoint hd]
  exact card_le_card (union_subset hM hU)

/-- Charge weighted exposed incidences to other points or to ordinary off-line secants. -/
lemma bound_from_exposed (s : Finset Point) (L : Secant)
    (hbalance : s.card = 2 * (s.filter (· ∈ L)).card + 1)
    (H : Finset Point) (hH : H ⊆ s.filter (· ∉ L))
    (hsec : ∀ l ∈ offSecants (s.filter (· ∉ L)), (onSecant H l).card ≤ 2)
    (hsupport : 2 * (s.filter (· ∈ L)).card ≤
      (mixedPairs (s.filter (· ∈ L)) (s.filter (· ∉ L)) H).card + H.card) :
    3 * (s.card / 4) ≤ (ordinaryLines s).card := by
  classical
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  let K := T \ H
  let Q := offSecants T
  let U := offOrdinary A T
  let cH (l : Secant) := (onSecant H l).card
  let cK (l : Secant) := (onSecant K l).card
  let cT (l : Secant) := (onSecant T l).card
  let w (l : Secant) := weight A T l
  let XH := (mixedPairs A T H).card
  let XK := (mixedPairs A T K).card
  have hA (a : Point) (ha : a ∈ A) : a ∈ L := (mem_filter.mp ha).2
  have hT (p : Point) (hp : p ∈ T) : p ∉ L := (mem_filter.mp hp).2
  have hsize : A.card = T.card - 1 := by
    have h := card_filter_add_card_filter_not (s := s) (· ∈ L)
    change A.card + T.card = s.card at h
    change s.card = 2 * A.card + 1 at hbalance
    omega
  have hHT : H ⊆ T := hH
  have hTK : K ⊆ T := sdiff_subset
  have hd : Disjoint H K := disjoint_sdiff
  have hHTK : H ∪ K = T := union_sdiff_of_subset hHT
  have hpart : H.card + K.card = T.card := by
    rw [← card_union_of_disjoint hd,hHTK]
  have hlinePart (l : Secant) : cH l + cK l = cT l := by
    have hU : onSecant H l ∪ onSecant K l = onSecant T l := by
      simp only [onSecant, ← filter_union, hHTK]
    have hD : Disjoint (onSecant H l) (onSecant K l) :=
      hd.mono (filter_subset _ _) (filter_subset _ _)
    rw [show cH l + cK l = (onSecant H l ∪ onSecant K l).card from
      (card_union_of_disjoint hD).symm, hU]
  have hOH : XH = ∑ l ∈ Q, cH l * w l := mixed_weight A T H L hA hT hsize hHT
  have hOK : XK = ∑ l ∈ Q, cK l * w l := mixed_weight A T K L hA hT hsize hTK
  have htot : XH + XK + U.card ≤ (ordinaryLines s).card := by
    have hmix : XH + XK = (mixedPairs A T T).card := by
      simp only [XH, XK, card_mixedPairs, ← sum_union hd, hHTK]
    rw [hmix]
    exact ordinary_count s L
  have hcharge : XH ≤ 2 * (XK + U.card) := by
    rw [hOH,hOK]
    have hU : U.card = ∑ l ∈ Q, if cT l = 2 ∧ ¬ meets A l then 1 else 0 := card_filter _ _
    rw [hU, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro l hl
    have hmin : 2 ≤ cT l := offSecant_two hl
    have hle : cH l ≤ 2 := hsec l hl
    have hpart' := hlinePart l
    by_cases hi : 0 < cK l
    · have hg : cH l ≤ 2 * cK l := by omega
      calc
        _ ≤ (2 * cK l) * w l := Nat.mul_le_mul_right _ hg
        _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · have hz : cK l = 0 := by omega
      have hc : cT l = 2 := by omega
      by_cases hm : meets A l
      · have hw : w l = 0 := by simp [w, weight, show (onSecant T l).card = 2 from hc, hm]
        simp [hw]
      · have hw : w l = 1 := by simp [w, weight, show (onSecant T l).card = 2 from hc, hm]
        simpa [hc,hi,hz,hw,hm] using hle
  have hX : 2 * A.card ≤ XH + H.card := hsupport
  change s.card = 2 * A.card + 1 at hbalance
  by_cases hKn : 0 < K.card
  · omega
  · have hzero : K.card = 0 := by omega
    have hEven : XH = 2 * U.card := by
      rw [hOH, show U.card = ∑ l ∈ Q, if cT l = 2 ∧ ¬ meets A l then 1 else 0 from card_filter _ _,
        mul_sum]
      apply sum_congr rfl
      intro l hl
      have hk : cK l = 0 := by
        have ht : cK l ≤ K.card := card_le_card (filter_subset _ _)
        exact Nat.eq_zero_of_le_zero (ht.trans (le_of_eq hzero))
      have hh := hsec l hl
      change cH l ≤ 2 at hh
      have ht : 2 ≤ cT l := offSecant_two hl
      have hpart' := hlinePart l
      have hct : cT l = 2 := by omega
      have hch : cH l = 2 := by omega
      by_cases hm : meets A l
      · have hw : w l = 0 := by simp [w,weight,show (onSecant T l).card = 2 from hct,hm]
        simp [hch, hct, hw, hm]
      · have hw : w l = 1 := by simp [w,weight,show (onSecant T l).card = 2 from hct,hm]
        simp [hch, hct, hw, hm]
    omega

end GreenTaoOdd

namespace GreenTaoOdd

/-- The two envelopes produce the exposed subset and its ordinary mixed lines. -/
lemma exposed_for_line (s : Finset Point) (a b : Point) (hab : a ≠ b)
    (hTsize : 2 ≤ (s.filter (· ∉ line[ℝ,a,b])).card) :
    let L := line[ℝ,a,b]
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    ∃ H ⊆ T, (∀ l ∈ offSecants T, (onSecant H l).card ≤ 2) ∧
      2 * A.card ≤ (mixedPairs A T H).card + H.card := by
  classical
  let L := line[ℝ,a,b]
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  obtain ⟨C, ha, hb⟩ := coordinates_on_line hab
  have offX (p : Point) (hp : p ∈ T) : C.x p ≠ 0 :=
    fun e => (mem_filter.mp hp).2 ((on_line_iff_x_zero C hab ha hb).mpr e)
  have onX (p : Point) (hp : p ∈ A) : C.x p = 0 :=
    (on_line_iff_x_zero C hab ha hb).mp (mem_filter.mp hp).2
  have htime : Set.InjOn C.y (A : Set Point) := by
    intro p hp q hq e
    exact C.injective (Prod.ext ((onX p hp).trans (onX q hq).symm) e)
  let F := value (graphSlope C) (graphIntercept C)
  let H := exposed T F
  have hH : H ⊆ T := exposed_subset T F
  refine ⟨H, hH, ?_, ?_⟩
  · intro l hl
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hl
    let S := onSecant T (secant (p,q))
    have hS : S ⊆ T := filter_subset _ _
    have heq : S.filter (· ∈ H) = onSecant H (secant (p,q)) := by
      ext x
      change x ∈ S.filter (· ∈ H) ↔ x ∈ H.filter (· ∈ secant (p,q))
      simp only [S, onSecant, mem_filter]
      exact ⟨fun ⟨⟨_, hl⟩, hh⟩ => ⟨hh, hl⟩, fun ⟨hh, hl⟩ => ⟨⟨hH hh, hl⟩, hh⟩⟩
    rw [← heq]
    change (S.filter (· ∈ exposed T F)).card ≤ 2
    by_cases hpx : C.x p = C.x q
    · refine exposed_card_le_two T F S hS (graphIntercept C) ?_
      intro t
      refine ⟨1, graphSlope C p * t, fun r hr => ?_⟩
      have h := graph_parallel C hpx (mem_filter.mp hr).2
      change graphSlope C r * t + graphIntercept C r = _
      rw [h]
      ring
    · obtain ⟨t, v, ht⟩ := graph_fiber C hpx
      refine exposed_card_le_two T F S hS (graphSlope C) ?_
      intro x
      refine ⟨x - t, v, fun r hr => ?_⟩
      have h := ht r (mem_filter.mp hr).2 (offX r (hS hr))
      change graphSlope C r * x + graphIntercept C r = _
      linear_combination h
  · let G := (T ×ˢ A).filter (fun z =>
      strictTop T F (C.y z.2) z.1 ∨ strictTop T (neg F) (C.y z.2) z.1)
    have hbound : 2 * A.card ≤ G.card + H.card :=
      support_count T (graphSlope C) (graphIntercept C) (graph_inj C T offX) hTsize A C.y htime
    have hGood : G ⊆ mixedPairs A T H := by
      intro z hz
      obtain ⟨hm, h⟩ := mem_filter.mp hz
      obtain ⟨hp, hA⟩ := mem_product.mp hm
      have hex : z.1 ∈ H := by
        apply mem_union.mpr
        rcases h with h | h
        · exact Or.inl (mem_filter.mpr ⟨hp, C.y z.2, h⟩)
        · exact Or.inr (mem_filter.mpr ⟨hp, C.y z.2, h⟩)
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨hex, hA⟩, ?_⟩
      intro he
      obtain ⟨q, hq, hl⟩ := he
      obtain ⟨hne, hqT⟩ := mem_erase.mp hq
      have hv : F q (C.y z.2) = F z.1 (C.y z.2) :=
        graph_agree_of_mixed C (offX z.1 hp) (offX q hqT) (onX z.2 hA) hl
      rcases h with h | h
      · exact (ne_of_lt (h q hqT hne)) hv
      · exact (ne_of_lt (h q hqT hne)) (congrArg Neg.neg hv)
    exact hbound.trans (Nat.add_le_add_right (card_le_card hGood) _)

end GreenTaoOdd

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2.H2 := by
  classical
  refine ⟨5, ?_⟩
  intro s a b hlarge _ hbalance _
  have hab : a ≠ b := by
    intro h
    subst b
    have hcard : (s.filter (· ∈ line[ℝ,a,a])).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      have he : ({a,a} : Set GreenTaoOdd.Point) = {a} := by simp
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      change p ∈ affineSpan ℝ {a,a} at hp'
      change q ∈ affineSpan ℝ {a,a} at hq'
      rw [he, AffineSubspace.mem_affineSpan_singleton] at hp' hq'
      exact hp'.trans hq'.symm
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (· ∈ line[ℝ,a,b])
  have hTsize : 2 ≤ (s.filter (· ∉ line[ℝ,a,b])).card := by omega
  obtain ⟨H, hH, hsec, hsupport⟩ := GreenTaoOdd.exposed_for_line s a b hab hTsize
  exact GreenTaoOdd.bound_from_exposed s (line[ℝ,a,b]) hbalance H hH hsec hsupport
