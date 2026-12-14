import OMAStatements.S_mo_239512

/- Crux. For every n : ℕ, t : stdSimplex ℝ (Fin (n + 1)), r : [0,1],
and strictly increasing a : Fin (n + 1) → ℕ, put
L(S) = max ({0} ∪ {t i | i ∉ S}) and U(S) = min {t i | i ∈ S}
for every nonempty S ⊆ Fin (n + 1). There are two weighted lists.
The first uses (i,0,a i) of weight max 0 (t i - r) for every i, and
(max S,2|S|,a (max S)+|S|) of weight max 0 (min r (U(S)) - L(S))
for every nonempty S. The second replaces the terms (i,0,a i) by
(max S,2|S|-1,|S|-1) of weight max 0 (U(S) - max r (L(S))).
In each list the total weight is positive and, after deleting zero weights
and sorting by the first two coordinates, the third coordinates strictly
increase. For every m n : ℕ, order embedding φ : Fin (m + 1) ↪o Fin (n + 1),
u : stdSimplex ℝ (Fin (m + 1)), r : [0,1], and strictly increasing
a : Fin (n + 1) → ℕ, applying φ to the first coordinates of either list for
u and a ∘ φ gives the corresponding list for the zero extension of u and a,
with the same weights, after deleting zero weights. -/

open OMA.S_mo_239512
open scoped BigOperators
open Set

namespace OMA

universe u v

private abbrev Plain (D : TopologicalCategory.{u}) :=
  FatRealization (Nerve D) (fun φ => nerveRestrict D φ.toOrderHom)

private abbrev Labeled (D : TopologicalCategory.{u}) :=
  FatRealization (UnwoundNerve D) (unwoundRestrict D)

private abbrev Interval := unitInterval

private lemma restrict_comp (D : TopologicalCategory.{u}) {l m n : ℕ}
    (f : Ordinal m →o Ordinal n) (g : Ordinal l →o Ordinal m) (x : Nerve D n) :
    nerveRestrict D g (nerveRestrict D f x) = nerveRestrict D (f.comp g) x := rfl

private lemma continuous_restrict (D : TopologicalCategory.{u}) {m n : ℕ}
    (f : Ordinal m →o Ordinal n) : Continuous (nerveRestrict D f) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_pi fun i => (continuous_apply (f i)).comp
      (continuous_fst.comp continuous_subtype_val)
  · exact continuous_pi fun i =>
      (continuous_apply (⟨(f i.1.1, f i.1.2), f.monotone i.2⟩ : OrdinalArrow n)).comp
        (continuous_snd.comp continuous_subtype_val)

private def forgetLabels (D : TopologicalCategory.{u}) : C(Labeled D, Plain D) where
  toFun := Quot.lift
    (fun c : RealizationCells (UnwoundNerve D) => Quot.mk _ ⟨c.1, c.2.1.1, c.2.2⟩)
    (by
      intro a b h
      cases h with
      | face φ x t => exact Quot.sound (FaceRelation.face φ x.1 t))
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun _ =>
    continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_fst.fst.prodMk continuous_snd)))

private abbrev Layer (n : ℕ) := {s : Finset (Ordinal n) // s.Nonempty}

private noncomputable instance (n : ℕ) : Fintype (Layer n) :=
  Fintype.ofFinite _

private def upper {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ) : ℝ :=
  s.val.inf' s.property t

private noncomputable def lower {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => if i ∈ s.val then 0 else t i)

private lemma coordinate_le_lower {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ)
    {i : Ordinal n} (hi : i ∉ s.val) : t i ≤ lower s t := by
  unfold lower
  simpa only [if_neg hi] using
    (Finset.le_sup' (fun j => if j ∈ s.val then 0 else t j) (Finset.mem_univ i))

private lemma upper_le_coordinate {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ)
    {i : Ordinal n} (hi : i ∈ s.val) : upper s t ≤ t i :=
  Finset.inf'_le t hi

private lemma lower_nonnegative {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ) :
    0 ≤ lower s t := by
  obtain ⟨i, hi⟩ := s.property
  unfold lower
  simpa only [if_pos hi] using
    (Finset.le_sup' (fun j => if j ∈ s.val then 0 else t j) (Finset.mem_univ i))

private lemma continuous_upper {n : ℕ} (s : Layer n) :
    Continuous (upper s) :=
  Continuous.finset_inf'_apply s.property fun i _ => continuous_apply i

private lemma continuous_lower {n : ℕ} (s : Layer n) :
    Continuous (lower s) := by
  unfold lower
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro i _
  by_cases h : i ∈ s.val
  · simpa [h] using (continuous_const : Continuous fun _ : Ordinal n → ℝ => (0 : ℝ))
  · simpa [h] using (continuous_apply i : Continuous fun t : Ordinal n → ℝ => t i)

private lemma layers_nested {n : ℕ} {s q : Layer n} {t : Ordinal n → ℝ}
    (hs : lower s t < upper s t) (hq : lower q t < upper q t) :
    s.val ⊆ q.val ∨ q.val ⊆ s.val := by
  by_contra! h
  obtain ⟨i, his, hiq⟩ := Finset.not_subset.mp h.1
  obtain ⟨j, hjq, hjs⟩ := Finset.not_subset.mp h.2
  have hi₁ := upper_le_coordinate s t his
  have hi₂ := coordinate_le_lower q t hiq
  have hj₁ := upper_le_coordinate q t hjq
  have hj₂ := coordinate_le_lower s t hjs
  linarith

private noncomputable def lowWeight {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ) (r : ℝ) :=
  max 0 (upper s t - max r (lower s t))

private noncomputable def highWeight {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ) (r : ℝ) :=
  max 0 (min r (upper s t) - lower s t)

private lemma low_subset_high {n : ℕ} {s q : Layer n} {t : Ordinal n → ℝ} {r : ℝ}
    (hs : 0 < lowWeight s t r) (hq : 0 < highWeight q t r) :
    s.val ⊆ q.val := by
  have hs' : r < upper s t := by
    unfold lowWeight at hs
    have := (lt_max_iff.mp hs).resolve_left (lt_irrefl 0)
    linarith [le_max_left r (lower s t)]
  have hq' : lower q t < r := by
    unfold highWeight at hq
    have := (lt_max_iff.mp hq).resolve_left (lt_irrefl 0)
    linarith [min_le_left r (upper q t)]
  intro i hi
  by_contra hn
  linarith [upper_le_coordinate s t hi, coordinate_le_lower q t hn]

private lemma above_mem_high {n : ℕ} {s : Layer n} {t : Ordinal n → ℝ} {r : ℝ}
    {i : Ordinal n} (hi : r < t i) (hs : 0 < highWeight s t r) : i ∈ s.val := by
  unfold highWeight at hs
  have := (lt_max_iff.mp hs).resolve_left (lt_irrefl 0)
  by_contra hn
  linarith [coordinate_le_lower s t hn, min_le_left r (upper s t)]

private def Key (n : ℕ) := Ordinal n ×ₗ (Fin (n + 2) ×ₗ Fin 2)
  deriving Fintype, LinearOrder

private def anchor {n : ℕ} (k : Key n) : Ordinal n := (ofLex k).1

private def slot {n : ℕ} (k : Key n) : Fin (n + 2) := (ofLex (ofLex k).2).1

private def phase {n : ℕ} (k : Key n) : Fin 2 := (ofLex (ofLex k).2).2

private lemma anchor_monotone {n : ℕ} : Monotone (@anchor n) := by
  intro i j h
  change toLex (ofLex i) ≤ toLex (ofLex j) at h
  rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

private def baseKey {n : ℕ} (i : Ordinal n) : Key n := toLex (i, toLex (0, 0))

private def layerKey {n : ℕ} (s : Layer n) (p : Fin 2) : Key n :=
  toLex (s.val.max' s.property,
    toLex (⟨s.val.card, Nat.lt_succ_of_le (by simpa using s.val.card_le_univ)⟩, p))

private def keyLabel {n : ℕ} (a : Ordinal n → ℕ) (k : Key n) : ℕ :=
  if slot k = 0 then a (anchor k)
  else if phase k = 0 then (slot k).val - 1
  else a (anchor k) + (slot k).val

private noncomputable def rawWeight {n : ℕ} (base : Bool)
    (t : Ordinal n → ℝ) (r : ℝ) (k : Key n) : ℝ :=
  (if base then
    ∑ i : Ordinal n, if baseKey i = k then max 0 (t i - r) else 0
   else
    ∑ s : Layer n, if layerKey s 0 = k then lowWeight s t r else 0) +
  ∑ s : Layer n, if layerKey s 1 = k then highWeight s t r else 0

private lemma rawWeight_nonnegative {n : ℕ} (base : Bool)
    (t : Ordinal n → ℝ) (r : ℝ) (k : Key n) : 0 ≤ rawWeight base t r k := by
  classical
  unfold rawWeight
  apply add_nonneg
  · cases base <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply Finset.sum_nonneg
      intro i _
      split <;> first | exact le_max_left _ _ | exact le_rfl
  · apply Finset.sum_nonneg
    intro i _
    split <;> first | exact le_max_left _ _ | exact le_rfl

private lemma continuous_rawWeight {n : ℕ} (base : Bool) (k : Key n) :
    Continuous (fun p : (Ordinal n → ℝ) × ℝ => rawWeight base p.1 p.2 k) := by
  classical
  unfold rawWeight
  apply Continuous.add
  · cases base <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      apply continuous_finset_sum
      intro i _
      split
      · first
        | exact continuous_const.max (((continuous_upper i).comp continuous_fst).sub
            (continuous_snd.max ((continuous_lower i).comp continuous_fst)))
        | exact continuous_const.max (((continuous_apply i).comp continuous_fst).sub continuous_snd)
      · exact continuous_const
  · apply continuous_finset_sum
    intro i _
    split
    · exact continuous_const.max ((continuous_snd.min
          ((continuous_upper i).comp continuous_fst)).sub
          ((continuous_lower i).comp continuous_fst))
    · exact continuous_const

private lemma total_positive {n : ℕ} (base : Bool)
    (t : stdSimplex ℝ (Ordinal n)) (r : Interval) :
    0 < ∑ k : Key n, rawWeight base t.val r.val k := by
  classical
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Ordinal n)), t.val i ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [t.property.2]; exact one_ne_zero)
  have hip : 0 < t.val i := lt_of_le_of_ne (t.property.1 i) (Ne.symm hi)
  let s : Layer n := ⟨Finset.univ.filter (fun j => 0 < t.val j),
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩⟩⟩
  have hl : lower s t.val = 0 := by
    apply le_antisymm _ (lower_nonnegative _ _)
    apply (Finset.sup'_le_iff _ _).2
    intro j _
    split
    · exact le_rfl
    · rename_i hj
      exact le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hu : 0 < upper s t.val := by
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' s.property t.val
    unfold upper
    rw [he]
    exact (Finset.mem_filter.mp hj).2
  have hsum : ∀ (k : Key n), 0 ≤ rawWeight base t.val r.val k :=
    rawWeight_nonnegative base t.val r.val
  apply Finset.sum_pos' (fun k _ => hsum k)
  rcases lt_or_eq_of_le r.property.1 with hr | hr
  · refine ⟨layerKey s 1, Finset.mem_univ _, ?_⟩
    unfold rawWeight
    refine add_pos_of_nonneg_of_pos ?_ ?_
    · cases base <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        exact Finset.sum_nonneg (fun j _ => by
          split <;> first | exact le_max_left _ _ | exact le_rfl)
    · apply Finset.sum_pos' (fun j _ => by
        split <;> first | exact le_max_left _ _ | exact le_rfl)
      refine ⟨s, Finset.mem_univ _, ?_⟩
      simpa [highWeight, hl] using (lt_min hr hu)
  · cases base
    · refine ⟨layerKey s 0, Finset.mem_univ _, ?_⟩
      unfold rawWeight
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply add_pos_of_pos_of_nonneg
      · apply Finset.sum_pos' (fun j _ => by
          split <;> first | exact le_max_left _ _ | exact le_rfl)
        refine ⟨s, Finset.mem_univ _, ?_⟩
        simpa [lowWeight, hl, ← hr] using hu
      · exact Finset.sum_nonneg (fun j _ => by
          split <;> first | exact le_max_left _ _ | exact le_rfl)
    · refine ⟨baseKey i, Finset.mem_univ _, ?_⟩
      unfold rawWeight
      simp only [↓reduceIte]
      apply add_pos_of_pos_of_nonneg
      · apply Finset.sum_pos' (fun j _ => by
          split <;> first | exact le_max_left _ _ | exact le_rfl)
        refine ⟨i, Finset.mem_univ _, ?_⟩
        simpa [← hr] using hip
      · exact Finset.sum_nonneg (fun j _ => by
          split <;> first | exact le_max_left _ _ | exact le_rfl)

private noncomputable def weights {n : ℕ} (base : Bool)
    (t : stdSimplex ℝ (Ordinal n)) (r : Interval) : stdSimplex ℝ (Key n) :=
  ⟨fun k => rawWeight base t.val r.val k / ∑ j, rawWeight base t.val r.val j,
    fun k => div_nonneg (rawWeight_nonnegative _ _ _ _) (total_positive _ _ _).le,
    by
      rw [← Finset.sum_div]
      exact div_self (total_positive _ _ _).ne'⟩

set_option maxHeartbeats 1000000 in
private lemma continuous_weights {n : ℕ} (base : Bool) :
    Continuous (fun p : stdSimplex ℝ (Ordinal n) × Interval => weights base p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  have h (j : Key n) : Continuous
      (fun p : stdSimplex ℝ (Ordinal n) × Interval => rawWeight base p.1.val p.2.val j) :=
    (continuous_rawWeight base j).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact (h k).div (continuous_finset_sum _ fun j _ => h j)
    (fun p => (total_positive base p.1 p.2).ne')

private lemma base_label {n : ℕ} (a : Ordinal n → ℕ) (i : Ordinal n) :
    keyLabel a (baseKey i) = a i := rfl

private lemma low_label {n : ℕ} (a : Ordinal n → ℕ) (s : Layer n) :
    keyLabel a (layerKey s 0) = s.val.card - 1 := by
  have hn : slot (layerKey s 0) ≠ 0 := by
    intro h
    exact s.property.card_pos.ne' (congrArg Fin.val h)
  rw [keyLabel, if_neg hn]
  rfl

private lemma high_label {n : ℕ} (a : Ordinal n → ℕ) (s : Layer n) :
    keyLabel a (layerKey s 1) = a (s.val.max' s.property) + s.val.card := by
  have hn : slot (layerKey s 1) ≠ 0 := by
    intro h
    exact s.property.card_pos.ne' (congrArg Fin.val h)
  rw [keyLabel, if_neg hn]
  rfl

private lemma low_gap {n : ℕ} {s : Layer n} {t : Ordinal n → ℝ} {r : ℝ}
    (h : 0 < lowWeight s t r) : lower s t < upper s t := by
  have hg := (lt_max_iff.mp h).resolve_left (lt_irrefl 0)
  linarith [le_max_right r (lower s t)]

private lemma high_gap {n : ℕ} {s : Layer n} {t : Ordinal n → ℝ} {r : ℝ}
    (h : 0 < highWeight s t r) : lower s t < upper s t := by
  have hg := (lt_max_iff.mp h).resolve_left (lt_irrefl 0)
  linarith [min_le_right r (upper s t)]

private lemma max_mono {n : ℕ} {s q : Layer n} (h : s.val ⊆ q.val) :
    s.val.max' s.property ≤ q.val.max' q.property :=
  Finset.le_max' _ _ (h (Finset.max'_mem _ _))

private lemma layer_lt {n : ℕ} {s q : Layer n} {p p' : Fin 2}
    (h : s.val ⊆ q.val) (hc : s.val.card < q.val.card ∨
      s.val.card = q.val.card ∧ p < p') : layerKey s p < layerKey q p' := by
  unfold layerKey
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_or_eq_of_le (max_mono h) with hm | hm
  · exact Or.inl hm
  · refine Or.inr ⟨hm, Prod.Lex.toLex_lt_toLex.mpr ?_⟩
    rcases hc with hc | ⟨hc, hp⟩
    · exact Or.inl hc
    · exact Or.inr ⟨Fin.ext hc, hp⟩

private lemma layer_card_lt {n : ℕ} {s q : Layer n} {p : Fin 2}
    (hsq : s.val ⊆ q.val ∨ q.val ⊆ s.val) (h : layerKey s p < layerKey q p) :
    s.val ⊆ q.val ∧ s.val.card < q.val.card := by
  have hne : s.val ≠ q.val := by
    intro he
    have : s = q := Subtype.ext he
    subst q
    exact lt_irrefl _ h
  rcases hsq with hsq | hqs
  · exact ⟨hsq, Finset.card_lt_card (lt_of_le_of_ne hsq hne)⟩
  · exact (not_lt_of_gt h (layer_lt hqs
      (Or.inl (Finset.card_lt_card (lt_of_le_of_ne hqs hne.symm))))).elim

private lemma base_lt_layer {n : ℕ} {s : Layer n} {i : Ordinal n} {p : Fin 2}
    (hi : i ∈ s.val) : baseKey i < layerKey s p := by
  unfold baseKey layerKey
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_or_eq_of_le (Finset.le_max' _ _ hi) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, Prod.Lex.toLex_lt_toLex.mpr (Or.inl s.property.card_pos)⟩

private lemma low_lt_high {n : ℕ} {s q : Layer n}
    (hsq : s.val ⊆ q.val) : layerKey s 0 < layerKey q 1 := by
  apply layer_lt hsq
  rcases lt_or_eq_of_le (Finset.card_le_card hsq) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by decide⟩

private lemma sum_slot_pos {α β : Type} [Fintype α] [DecidableEq β]
    (key : α → β) (k : β) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (0 < ∑ i, if key i = k then w i else 0) ↔ ∃ i, key i = k ∧ 0 < w i := by
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => by split <;> simp [hw])]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, h⟩
    by_cases hi : key i = k
    · exact ⟨i, hi, by simpa only [if_pos hi] using h⟩
    · simp [hi] at h
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by simpa only [if_pos hi] using h⟩

private inductive Active {n : ℕ} (base : Bool) (t : Ordinal n → ℝ) (r : ℝ) :
    Key n → Prop
  | original (i : Ordinal n) (hb : base = true) (hi : r < t i) :
      Active base t r (baseKey i)
  | low (s : Layer n) (hb : base = false) (hs : 0 < lowWeight s t r) :
      Active base t r (layerKey s 0)
  | high (s : Layer n) (hs : 0 < highWeight s t r) :
      Active base t r (layerKey s 1)

private lemma active_of_positive {n : ℕ} {base : Bool} {t : Ordinal n → ℝ}
    {r : ℝ} {k : Key n} (h : 0 < rawWeight base t r k) : Active base t r k := by
  unfold rawWeight at h
  by_cases hh : 0 < ∑ s : Layer n, if layerKey s 1 = k then highWeight s t r else 0
  · obtain ⟨s, rfl, hs⟩ := (sum_slot_pos (fun s : Layer n => layerKey s 1) k _
      (fun _ => le_max_left _ _)).1 hh
    exact .high s hs
  · have hl : 0 < (if base then
        ∑ i : Ordinal n, if baseKey i = k then max 0 (t i - r) else 0
      else ∑ s : Layer n, if layerKey s 0 = k then lowWeight s t r else 0) := by
      push_neg at hh
      linarith
    cases base
    · simp only [Bool.false_eq_true, ↓reduceIte] at hl
      obtain ⟨s, rfl, hs⟩ := (sum_slot_pos (fun s : Layer n => layerKey s 0) k _
        (fun _ => le_max_left _ _)).1 hl
      exact .low s rfl hs
    · simp only [↓reduceIte] at hl
      obtain ⟨i, rfl, hi⟩ := (sum_slot_pos baseKey k _
        (fun _ => le_max_left _ _)).1 hl
      exact .original i rfl (sub_pos.mp ((lt_max_iff.mp hi).resolve_left (lt_irrefl _)))

private lemma weights_active {n : ℕ} {base : Bool} {t : stdSimplex ℝ (Ordinal n)}
    {r : Interval} {k : Key n} (h : (weights base t r).val k ≠ 0) :
    Active base t.val r.val k := by
  apply active_of_positive
  exact lt_of_le_of_ne (rawWeight_nonnegative _ _ _ _) (Ne.symm (fun hz => h (by
    change rawWeight base t.val r.val k / _ = 0
    rw [hz, zero_div])))

private lemma weights_labels {n : ℕ} (base : Bool) (t : stdSimplex ℝ (Ordinal n))
    (r : Interval) (a : Ordinal n → ℕ) (ha : StrictMono a) :
    StrictMonoOn (keyLabel a) {k | (weights base t r).val k ≠ 0} := by
  intro i hi j hj hij
  have hi' := weights_active (show (weights base t r).val i ≠ 0 from hi)
  have hj' := weights_active (show (weights base t r).val j ≠ 0 from hj)
  cases hi' with
  | original i hib hit =>
    cases hj' with
    | original j _ _ =>
      rw [base_label, base_label]
      apply ha
      exact (Prod.Lex.toLex_lt_toLex.mp hij).resolve_right (fun h => lt_irrefl _ h.2)
    | low s hjb hst => cases hib.symm.trans hjb
    | high s hst =>
      rw [base_label, high_label]
      have his := above_mem_high hit hst
      have hm := ha.monotone (Finset.le_max' _ _ his)
      have hc := s.property.card_pos
      omega
  | low s hib hst =>
    cases hj' with
    | original j hjb hjt => cases hib.symm.trans hjb
    | low q _ hqt =>
      obtain ⟨_, hc⟩ := layer_card_lt (layers_nested (low_gap hst) (low_gap hqt)) hij
      have := s.property.card_pos
      rw [low_label, low_label]
      omega
    | high q hqt =>
      have hc := Finset.card_le_card (low_subset_high hst hqt)
      have := s.property.card_pos
      rw [low_label, high_label]
      omega
  | high s hst =>
    cases hj' with
    | original j _ hjt => exact (not_lt_of_gt hij (base_lt_layer (above_mem_high hjt hst))).elim
    | low q _ hqt => exact (not_lt_of_gt hij (low_lt_high (low_subset_high hqt hst))).elim
    | high q hqt =>
      obtain ⟨hsub, hc⟩ := layer_card_lt (layers_nested (high_gap hst) (high_gap hqt)) hij
      have hm := ha.monotone (max_mono hsub)
      rw [high_label, high_label]
      omega

section Assemble

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

private noncomputable def support (w : ι → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter (fun i => w i ≠ 0)

private lemma mem_support (w : ι → ℝ) (i : ι) :
    i ∈ support w ↔ w i ≠ 0 := by
  classical
  simp [support]

private lemma support_nonempty (w : stdSimplex ℝ ι) : (support w.val).Nonempty := by
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset ι), w.val i ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [w.property.2]; exact one_ne_zero)
  exact ⟨i, (mem_support _ _).2 hi⟩

private abbrev dimension (s : Finset ι) := s.card - 1

private noncomputable def enumerate (s : Finset ι) (hs : s.Nonempty) :
    Ordinal (dimension s) ≃o s :=
  s.orderIsoOfFin (by unfold dimension; have := hs.card_pos; omega)

private noncomputable def onVertices {n : ℕ} (v : ι → Ordinal n) (hv : Monotone v)
    (s : Finset ι) (hs : s.Nonempty) : Ordinal (dimension s) →o Ordinal n :=
  ⟨fun i => v (enumerate s hs i), fun _ _ h => hv ((enumerate s hs).monotone h)⟩

private noncomputable def subWeights (w : stdSimplex ℝ ι) (s : Finset ι)
    (hs : s.Nonempty) (hw : support w.val ⊆ s) : stdSimplex ℝ (Ordinal (dimension s)) :=
  ⟨fun i => w.val (enumerate s hs i), fun i => w.property.1 _, by
    change (∑ i, w.val ((enumerate s hs).toEquiv i)) = 1
    rw [Fintype.sum_equiv (enumerate s hs).toEquiv _ (fun i : s => w.val i) (fun _ => rfl)]
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) w.val, ← w.property.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      not_not.mp (fun h => hi (hw ((mem_support _ _).2 h)))⟩

private noncomputable def emit {n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (v : ι → Ordinal n) (hv : Monotone v) (a : ι → ℕ)
    (w : stdSimplex ℝ ι) (s : Finset ι) (hs : s.Nonempty)
    (ha : StrictMonoOn a (↑s : Set ι)) (hw : support w.val ⊆ s) : Labeled D :=
  Quot.mk _ ⟨dimension s,
    (nerveRestrict D (onVertices v hv s hs) x,
      ⟨fun j => a (enumerate s hs j), fun i j h =>
        ha (enumerate s hs i).property (enumerate s hs j).property
          ((enumerate s hs).strictMono h)⟩),
    subWeights w s hs hw⟩

private noncomputable def assemble {n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (v : ι → Ordinal n) (hv : Monotone v) (a : ι → ℕ)
    (w : stdSimplex ℝ ι) (ha : StrictMonoOn a {i | w.val i ≠ 0}) : Labeled D :=
  emit D x v hv a w (support w.val) (support_nonempty w)
    (fun i hi j hj h => ha ((mem_support _ _).1 hi) ((mem_support _ _).1 hj) h) (fun _ h => h)

private lemma map_coord {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : ι → κ) (hf : Function.Injective f) (w : stdSimplex ℝ ι) (i : ι) :
    (stdSimplex.map f w).val (f i) = w.val i := by
  classical
  change (FunOnFinite.linearMap ℝ ℝ f w.val) (f i) = _
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_single_of_mem i (by simp)
  intro j hj hji
  exact (hji (hf (Finset.mem_filter.mp hj).2)).elim

private lemma map_coord_zero {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : ι → κ) (w : stdSimplex ℝ ι) (j : κ) (hj : j ∉ Set.range f) :
    (stdSimplex.map f w).val j = 0 := by
  classical
  change (FunOnFinite.linearMap ℝ ℝ f w.val) j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => (hj ⟨i, (Finset.mem_filter.mp hi).2⟩).elim

private noncomputable def inducedFace {s : Finset ι} {q : Finset κ}
    (hs : s.Nonempty) (hq : q.Nonempty) (e : s ↪o q) :
    Ordinal (dimension s) ↪o Ordinal (dimension q) :=
  (enumerate s hs).toOrderEmbedding.trans (e.trans (enumerate q hq).symm.toOrderEmbedding)

private lemma inducedFace_apply {s : Finset ι} {q : Finset κ}
    (hs : s.Nonempty) (hq : q.Nonempty) (e : s ↪o q) (i : Ordinal (dimension s)) :
    enumerate q hq (inducedFace hs hq e i) = e (enumerate s hs i) := by
  change (enumerate q hq) ((enumerate q hq).symm _) = _
  exact (enumerate q hq).apply_symm_apply _

private lemma subWeights_face (w : stdSimplex ℝ ι) (z : stdSimplex ℝ κ)
    {s : Finset ι} {q : Finset κ} (hs : s.Nonempty) (hq : q.Nonempty)
    (hw : support w.val ⊆ s) (hz : support z.val ⊆ q) (e : s ↪o q)
    (he : ∀ i : s, w.val i = z.val (e i))
    (he₀ : ∀ j : q, j ∉ Set.range e → z.val j = 0) :
    stdSimplex.map (inducedFace hs hq e) (subWeights w s hs hw) =
      subWeights z q hq hz := by
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ Set.range (inducedFace hs hq e)
  · obtain ⟨i, rfl⟩ := hj
    rw [map_coord _ (inducedFace hs hq e).injective]
    change w.val (enumerate s hs i) = z.val (enumerate q hq (inducedFace hs hq e i))
    rw [inducedFace_apply, he]
  · rw [map_coord_zero _ _ _ hj]
    symm
    apply he₀
    rintro ⟨i, hi⟩
    apply hj
    refine ⟨(enumerate s hs).symm i, (enumerate q hq).injective ?_⟩
    rw [inducedFace_apply, OrderIso.apply_symm_apply, hi]

private lemma emit_face {m n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (f : Ordinal m →o Ordinal n) (v : ι → Ordinal m) (v' : κ → Ordinal n)
    (hv : Monotone v) (hv' : Monotone v') (a : ι → ℕ) (a' : κ → ℕ)
    (w : stdSimplex ℝ ι) (z : stdSimplex ℝ κ)
    {s : Finset ι} {q : Finset κ} (hs : s.Nonempty) (hq : q.Nonempty)
    (ha : StrictMonoOn a (↑s : Set ι)) (ha' : StrictMonoOn a' (↑q : Set κ))
    (hw : support w.val ⊆ s) (hz : support z.val ⊆ q) (e : s ↪o q)
    (hev : ∀ i : s, f (v i) = v' (e i)) (hea : ∀ i : s, a i = a' (e i))
    (hew : ∀ i : s, w.val i = z.val (e i))
    (he₀ : ∀ j : q, j ∉ Set.range e → z.val j = 0) :
    emit D (nerveRestrict D f x) v hv a w s hs ha hw =
      emit D x v' hv' a' z q hq ha' hz := by
  let φ := inducedFace hs hq e
  have hφ : (onVertices v' hv' q hq).comp φ.toOrderHom =
      f.comp (onVertices v hv s hs) := by
    apply OrderHom.ext
    funext i
    change v' (enumerate q hq (inducedFace hs hq e i)) = f (v (enumerate s hs i))
    rw [inducedFace_apply, hev]
  have hl : (fun i => a' (enumerate q hq (φ i))) = fun i => a (enumerate s hs i) := by
    funext i
    rw [inducedFace_apply, hea]
  let y : UnwoundNerve D (dimension q) :=
    (nerveRestrict D (onVertices v' hv' q hq) x,
      ⟨fun i => a' (enumerate q hq i), fun i j hij =>
        ha' (enumerate q hq i).property (enumerate q hq j).property
          ((enumerate q hq).strictMono hij)⟩)
  have hy : unwoundRestrict D φ y =
      (nerveRestrict D (onVertices v hv s hs) (nerveRestrict D f x),
        ⟨fun i => a (enumerate s hs i), fun i j hij =>
          ha (enumerate s hs i).property (enumerate s hs j).property
            ((enumerate s hs).strictMono hij)⟩) := by
    apply Prod.ext
    · change nerveRestrict D φ.toOrderHom
        (nerveRestrict D (onVertices v' hv' q hq) x) = _
      rw [restrict_comp, restrict_comp, hφ]
    · exact Subtype.ext hl
  unfold emit
  rw [← subWeights_face w z hs hq hw hz e hew he₀, ← hy]
  exact Quot.sound (FaceRelation.face φ y (subWeights w s hs hw))

private lemma assemble_eq_emit {n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (v : ι → Ordinal n) (hv : Monotone v) (a : ι → ℕ) (w : stdSimplex ℝ ι)
    (ha : StrictMonoOn a {i | w.val i ≠ 0}) (s : Finset ι) (hs : s.Nonempty)
    (has : StrictMonoOn a (↑s : Set ι)) (hw : support w.val ⊆ s) :
    assemble D x v hv a w ha = emit D x v hv a w s hs has hw := by
  let e : support w.val ↪o s := OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val, hw i.property⟩) (fun _ _ h => h)
  unfold assemble
  exact emit_face D x (OrderHom.id) v v hv hv a a w w _ _ _ _ _ _ e
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun j hj => by
      by_contra h
      exact hj ⟨⟨j.val, (mem_support _ _).2 h⟩, Subtype.ext rfl⟩)

private lemma continuous_assemble {P : Type*} [TopologicalSpace P] {n : ℕ}
    (D : TopologicalCategory.{u}) (x : P → Nerve D n) (hx : Continuous x)
    (v : ι → Ordinal n) (hv : Monotone v) (a : ι → ℕ)
    (w : P → stdSimplex ℝ ι) (hw : Continuous w)
    (ha : ∀ p, StrictMonoOn a {i | (w p).val i ≠ 0}) :
    Continuous (fun p => assemble D (x p) v hv a (w p) (ha p)) := by
  classical
  let S := {s : Finset ι // s.Nonempty ∧ StrictMonoOn a (↑s : Set ι)}
  let U (s : S) : Set P := {p | support (w p).val ⊆ s.val}
  have hclosed (s : S) : IsClosed (U s) := by
    have hU : U s = ⋂ i : {j : ι // j ∉ s.val}, {p | (w p).val i.val = 0} := by
      ext p
      simp only [U, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hp i
        by_contra hn
        exact i.property (hp ((mem_support _ _).2 hn))
      · intro hp i hi
        by_contra hn
        exact (mem_support _ _).1 hi (hp ⟨i, hn⟩)
    rw [hU]
    exact isClosed_iInter (fun i => isClosed_eq
      ((continuous_apply i.val).comp (continuous_subtype_val.comp hw)) continuous_const)
  have hlocal (s : S) : Continuous (fun p : U s =>
      assemble D (x p.val) v hv a (w p.val) (ha p.val)) := by
    have he : (fun p : U s => assemble D (x p.val) v hv a (w p.val) (ha p.val)) =
        fun p : U s => emit D (x p.val) v hv a (w p.val)
          s.val s.property.1 s.property.2 p.property := by
      funext p
      exact assemble_eq_emit D _ _ _ _ _ _ _ _ _ _
    rw [he]
    apply continuous_quot_mk.comp (continuous_sigmaMk.comp _)
    apply Continuous.prodMk
    · exact ((continuous_restrict D _).comp (hx.comp continuous_subtype_val)).prodMk
        continuous_const
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (continuous_apply _).comp
        (continuous_subtype_val.comp (hw.comp continuous_subtype_val))
  rw [continuous_iff_isClosed]
  intro C hC
  have he : (fun p => assemble D (x p) v hv a (w p) (ha p)) ⁻¹' C =
      ⋃ s : S, Subtype.val '' ((fun p : U s =>
        assemble D (x p.val) v hv a (w p.val) (ha p.val)) ⁻¹' C) := by
    ext p
    constructor
    · intro hp
      let s : S := ⟨support (w p).val, support_nonempty _, fun i hi j hj h =>
        ha p ((mem_support _ _).1 hi) ((mem_support _ _).1 hj) h⟩
      exact Set.mem_iUnion.mpr ⟨s, ⟨⟨p, fun _ h => h⟩, hp, rfl⟩⟩
    · intro hp
      obtain ⟨s, q, hq, rfl⟩ := Set.mem_iUnion.mp hp
      exact hq
  rw [he]
  exact isClosed_iUnion_of_finite fun s =>
    ((hclosed s).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).1
      (hC.preimage (hlocal s))

end Assemble

private lemma sum_embedding {α β : Type} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : α → ℝ) (g : β → ℝ)
    (he : ∀ i, g (e i) = f i) (h₀ : ∀ j, j ∉ Set.range e → g j = 0) :
    (∑ j, g j) = ∑ i, f i := by
  classical
  calc
    (∑ j, g j) = ∑ j ∈ Finset.univ.map e, g j :=
      (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj =>
        h₀ j (by simpa using hj))).symm
    _ = ∑ i, f i := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun i _ => he i)

private def pushLayer {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) : Layer m ↪ Layer n where
  toFun s := ⟨s.val.map φ.toEmbedding, s.property.map⟩
  inj' := by
    intro s q h
    apply Subtype.ext
    exact Finset.map_injective φ.toEmbedding (congrArg Subtype.val h)

private lemma pushLayer_max {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (s : Layer m) :
    (pushLayer φ s).val.max' (pushLayer φ s).property = φ (s.val.max' s.property) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact φ.monotone (Finset.le_max' _ _ hi)
  · exact Finset.le_max' _ _ (Finset.mem_map.mpr
      ⟨_, Finset.max'_mem _ _, rfl⟩)

private lemma pushLayer_range {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (s : Layer n)
    (h : ∀ j ∈ s.val, j ∈ Set.range φ) : s ∈ Set.range (pushLayer φ) := by
  classical
  let a : Finset (Ordinal m) := Finset.univ.filter (fun i => φ i ∈ s.val)
  obtain ⟨j, hj⟩ := s.property
  obtain ⟨i, rfl⟩ := h j hj
  refine ⟨⟨a, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩, Subtype.ext ?_⟩
  ext k
  change k ∈ a.map φ.toEmbedding ↔ k ∈ s.val
  simp only [Finset.mem_map, a, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hk
    obtain ⟨j, rfl⟩ := h k hk
    exact ⟨j, hk, rfl⟩

private lemma upper_push {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (s : Layer m)
    (t : stdSimplex ℝ (Ordinal m)) :
    upper (pushLayer φ s) (stdSimplex.map φ t).val = upper s t.val := by
  have hf : ((stdSimplex.map φ t).val ∘ φ.toEmbedding) = t.val := by
    funext i
    exact map_coord φ φ.injective t i
  calc
    upper (pushLayer φ s) (stdSimplex.map φ t).val =
        (s.val.map φ.toEmbedding).inf' s.property.map (stdSimplex.map φ t).val := rfl
    _ = s.val.inf' s.property ((stdSimplex.map φ t).val ∘ φ.toEmbedding) :=
      Finset.inf'_map _ _
    _ = upper s t.val := by rw [hf]; rfl

private lemma lower_push {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (s : Layer m)
    (t : stdSimplex ℝ (Ordinal m)) :
    lower (pushLayer φ s) (stdSimplex.map φ t).val = lower s t.val := by
  let T := stdSimplex.map φ t
  change lower (pushLayer φ s) T.val = _
  apply le_antisymm
  · apply (Finset.sup'_le_iff _ _).2
    intro j _
    split
    · exact lower_nonnegative _ _
    · rename_i hj
      by_cases hr : j ∈ Set.range φ
      · obtain ⟨i, rfl⟩ := hr
        rw [map_coord φ φ.injective]
        exact coordinate_le_lower _ _ (fun hi => hj (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
      · rw [map_coord_zero φ t j hr]
        exact lower_nonnegative _ _
  · apply (Finset.sup'_le_iff _ _).2
    intro i _
    split
    · exact lower_nonnegative _ _
    · rename_i hi
      rw [← map_coord φ φ.injective t i]
      apply coordinate_le_lower
      intro hj
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hj
      exact hi (φ.injective he ▸ hj)

private lemma pushed_gap_range {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (s : Layer n)
    (t : stdSimplex ℝ (Ordinal m))
    (h : lower s (stdSimplex.map φ t).val < upper s (stdSimplex.map φ t).val) :
    s ∈ Set.range (pushLayer φ) := by
  apply pushLayer_range
  intro j hj
  by_contra hn
  have h₀ := map_coord_zero φ t j hn
  linarith [lower_nonnegative s (stdSimplex.map φ t).val,
    upper_le_coordinate s (stdSimplex.map φ t).val hj]

private lemma face_dimension {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) : m ≤ n := by
  have h := Fintype.card_le_of_injective φ φ.injective
  simpa using h

private def pushKey {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) : Key m ↪o Key n :=
  OrderEmbedding.ofStrictMono
    (fun k => toLex (φ (anchor k),
      toLex (⟨(slot k).val, Nat.lt_of_lt_of_le (slot k).isLt (by
        have := face_dimension φ
        omega)⟩, phase k))) (by
    intro i j h
    change toLex (ofLex i) < toLex (ofLex j) at h
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h, hh⟩
    · exact Or.inl (φ.strictMono h)
    · refine Or.inr ⟨congrArg φ h, Prod.Lex.toLex_lt_toLex.mpr ?_⟩
      change toLex (ofLex (ofLex i).2) < toLex (ofLex (ofLex j).2) at hh
      rcases Prod.Lex.toLex_lt_toLex.mp hh with hh | ⟨hh, hp⟩
      · exact Or.inl hh
      · have hh' : (slot i).val = (slot j).val :=
          congrArg (fun v : Fin (m + 2) => v.val) hh
        exact Or.inr ⟨Fin.ext hh', hp⟩)

private lemma push_baseKey {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (i : Ordinal m) :
    pushKey φ (baseKey i) = baseKey (φ i) := rfl

private lemma push_layerKey {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (s : Layer m)
    (p : Fin 2) : pushKey φ (layerKey s p) = layerKey (pushLayer φ s) p := by
  change toLex (φ (s.val.max' s.property), toLex ((⟨s.val.card, _⟩ : Fin (n + 2)), p)) =
    toLex ((pushLayer φ s).val.max' (pushLayer φ s).property,
      toLex ((⟨(pushLayer φ s).val.card, _⟩ : Fin (n + 2)), p))
  apply congrArg toLex
  apply Prod.ext
  · exact (pushLayer_max φ s).symm
  · apply congrArg toLex
    apply Prod.ext
    · exact Fin.ext (Finset.card_map (f := φ.toEmbedding)).symm
    · rfl

private lemma keyLabel_push {m n : ℕ} (φ : Ordinal m ↪o Ordinal n)
    (a : Ordinal n → ℕ) (k : Key m) :
    keyLabel (a ∘ φ) k = keyLabel a (pushKey φ k) := by
  unfold keyLabel
  have hs : slot (pushKey φ k) = 0 ↔ slot k = 0 := by
    simp only [Fin.ext_iff]
    rfl
  simp only [hs]
  rfl

private lemma sum_slot_push {α β K J : Type} [Fintype α] [Fintype β] [DecidableEq J]
    (e : α ↪ β) (E : K → J) (key : α → K) (key' : β → J) (w : α → ℝ) (w' : β → ℝ)
    (hk : ∀ i, key' (e i) = E (key i)) (hw : ∀ i, w' (e i) = w i)
    (h₀ : ∀ j, j ∉ Set.range e → w' j = 0) (k : J) :
    (∑ j, if key' j = k then w' j else 0) = ∑ i, if E (key i) = k then w i else 0 := by
  apply sum_embedding e
  · intro i
    rw [hk, hw]
  · intro j hj
    simp [h₀ j hj]

private lemma raw_push {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (base : Bool)
    (t : stdSimplex ℝ (Ordinal m)) (r : Interval) (k : Key n) :
    rawWeight base (stdSimplex.map φ t).val r.val k =
      (if base then
        ∑ i : Ordinal m, if pushKey φ (baseKey i) = k then max 0 (t.val i - r.val) else 0
       else
        ∑ s : Layer m, if pushKey φ (layerKey s 0) = k then lowWeight s t.val r.val else 0) +
      ∑ s : Layer m, if pushKey φ (layerKey s 1) = k then highWeight s t.val r.val else 0 := by
  let T := stdSimplex.map φ t
  have hhigh (s : Layer n) (hs : s ∉ Set.range (pushLayer φ)) :
      highWeight s T.val r.val = 0 :=
    le_antisymm (le_of_not_gt fun hp => hs (pushed_gap_range φ s t (high_gap hp)))
      (le_max_left _ _)
  have hlow (s : Layer n) (hs : s ∉ Set.range (pushLayer φ)) :
      lowWeight s T.val r.val = 0 :=
    le_antisymm (le_of_not_gt fun hp => hs (pushed_gap_range φ s t (low_gap hp)))
      (le_max_left _ _)
  have h₁ := sum_slot_push (pushLayer φ) (pushKey φ) (fun s => layerKey s 1)
    (fun s => layerKey s 1) (fun s => highWeight s t.val r.val)
    (fun s => highWeight s T.val r.val) (fun s => (push_layerKey φ s 1).symm)
    (fun s => by rw [highWeight, upper_push, lower_push]; rfl) hhigh k
  unfold rawWeight
  rw [h₁]
  congr 1
  cases base
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact sum_slot_push (pushLayer φ) (pushKey φ) (fun s => layerKey s 0)
      (fun s => layerKey s 0) (fun s => lowWeight s t.val r.val)
      (fun s => lowWeight s T.val r.val) (fun s => (push_layerKey φ s 0).symm)
      (fun s => by rw [lowWeight, upper_push, lower_push]; rfl) hlow k
  · simp only [↓reduceIte]
    exact sum_slot_push φ.toEmbedding (pushKey φ) baseKey baseKey
      (fun i => max 0 (t.val i - r.val)) (fun i => max 0 (T.val i - r.val))
      (fun i => (push_baseKey φ i).symm) (fun i => by
        change max 0 ((stdSimplex.map φ t).val (φ i) - r.val) = _
        rw [map_coord φ φ.injective])
      (fun i hi => by
        change max 0 ((stdSimplex.map φ t).val i - r.val) = 0
        rw [map_coord_zero φ t i hi]
        exact max_eq_left (by linarith [r.property.1])) k

private lemma raw_push_image {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (base : Bool)
    (t : stdSimplex ℝ (Ordinal m)) (r : Interval) (k : Key m) :
    rawWeight base (stdSimplex.map φ t).val r.val (pushKey φ k) =
      rawWeight base t.val r.val k := by
  rw [raw_push]
  simp only [(pushKey φ).injective.eq_iff, rawWeight]

private lemma raw_push_zero {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (base : Bool)
    (t : stdSimplex ℝ (Ordinal m)) (r : Interval) (k : Key n)
    (hk : k ∉ Set.range (pushKey φ)) :
    rawWeight base (stdSimplex.map φ t).val r.val k = 0 := by
  have h (j) : pushKey φ j ≠ k := fun he => hk ⟨j, he⟩
  rw [raw_push]
  simp [h]

private lemma weights_push {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (base : Bool)
    (t : stdSimplex ℝ (Ordinal m)) (r : Interval) :
    weights base (stdSimplex.map φ t) r = stdSimplex.map (pushKey φ) (weights base t r) := by
  have hs := sum_embedding (pushKey φ).toEmbedding (rawWeight base t.val r.val)
    (rawWeight base (stdSimplex.map φ t).val r.val)
    (raw_push_image φ base t r) (raw_push_zero φ base t r)
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ Set.range (pushKey φ)
  · obtain ⟨j, rfl⟩ := hk
    rw [map_coord _ (pushKey φ).injective]
    change rawWeight base _ _ _ / _ = rawWeight base _ _ _ / _
    rw [raw_push_image, hs]
  · rw [map_coord_zero _ _ _ hk]
    change rawWeight base _ _ _ / _ = _
    rw [raw_push_zero φ base t r k hk, zero_div]

private lemma assemble_push {ι κ : Type} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] {m n : ℕ}
    (D : TopologicalCategory.{u}) (x : Nerve D n) (f : Ordinal m →o Ordinal n)
    (v : ι → Ordinal m) (v' : κ → Ordinal n) (hv : Monotone v) (hv' : Monotone v')
    (a : ι → ℕ) (a' : κ → ℕ) (w : stdSimplex ℝ ι) (z : stdSimplex ℝ κ)
    (ha : StrictMonoOn a {i | w.val i ≠ 0}) (ha' : StrictMonoOn a' {i | z.val i ≠ 0})
    (e : ι ↪o κ) (he : z = stdSimplex.map e w)
    (hev : ∀ i, f (v i) = v' (e i)) (hea : ∀ i, a i = a' (e i)) :
    assemble D (nerveRestrict D f x) v hv a w ha =
      assemble D x v' hv' a' z ha' := by
  subst z
  let E : support w.val ↪o support (stdSimplex.map e w).val :=
    OrderEmbedding.ofStrictMono
      (fun i => ⟨e i.val, (mem_support _ _).2 (by
        rw [map_coord _ e.injective]
        exact (mem_support _ _).1 i.property)⟩)
      (fun _ _ h => e.strictMono h)
  unfold assemble
  apply emit_face D x f v v' hv hv' a a' w (stdSimplex.map e w) _ _ _ _ _ _ E
  · exact fun i => hev i
  · exact fun i => hea i
  · exact fun i => (map_coord _ e.injective w i).symm
  · intro j hj
    apply map_coord_zero
    rintro ⟨i, hi⟩
    apply hj
    refine ⟨⟨i, (mem_support _ _).2 ?_⟩, Subtype.ext hi⟩
    have hn := (mem_support _ _).1 j.property
    rw [← hi, map_coord _ e.injective] at hn
    exact hn

private lemma assemble_original {n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (a : IncreasingLabels n) (t : stdSimplex ℝ (Ordinal n)) :
    assemble D x id monotone_id a.val t (a.property.strictMonoOn _) =
      Quot.mk _ ⟨n, (x, a), t⟩ := by
  let s := support t.val
  let hs := support_nonempty t
  let φ : Ordinal (dimension s) ↪o Ordinal n :=
    OrderEmbedding.ofStrictMono (fun i => (enumerate s hs i).val)
      (fun _ _ h => (enumerate s hs).strictMono h)
  let t' := subWeights t s hs (fun _ h => h)
  have ht : stdSimplex.map φ t' = t := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · have he : φ ((enumerate s hs).symm ⟨i, hi⟩) = i :=
        congrArg Subtype.val ((enumerate s hs).apply_symm_apply ⟨i, hi⟩)
      rw [← he, map_coord _ φ.injective]
      rfl
    · have he : i ∉ Set.range φ := by
        rintro ⟨j, rfl⟩
        exact hi (enumerate s hs j).property
      rw [map_coord_zero _ _ _ he]
      exact (not_not.mp (fun h => hi ((mem_support _ _).2 h))).symm
  have he := Quot.sound (FaceRelation.face (X := UnwoundNerve D)
    (restrict := unwoundRestrict D) φ (x, a) t')
  rw [ht] at he
  exact he

private lemma assembled_labels {ι : Type} [Fintype ι] [LinearOrder ι] {n : ℕ}
    (D : TopologicalCategory.{u}) (x : Nerve D n) (v : ι → Ordinal n) (hv : Monotone v)
    (a b : ι → ℕ) (w : stdSimplex ℝ ι)
    (ha : StrictMonoOn a {i | w.val i ≠ 0}) (hb : StrictMonoOn b {i | w.val i ≠ 0})
    (h : ∀ i, w.val i ≠ 0 → a i = b i) :
    assemble D x v hv a w ha = assemble D x v hv b w hb := by
  let s := support w.val
  let hs := support_nonempty w
  unfold assemble emit
  apply congrArg (fun l : IncreasingLabels (dimension s) =>
    (Quot.mk _ ⟨dimension s, (nerveRestrict D (onVertices v hv s hs) x, l),
      subWeights w s hs (fun _ h => h)⟩ : Labeled D))
  apply Subtype.ext
  funext j
  exact h _ ((mem_support _ _).1 (enumerate s hs j).property)

private lemma high_zero {n : ℕ} (s : Layer n) (t : Ordinal n → ℝ) :
    highWeight s t 0 = 0 :=
  max_eq_left (by linarith [min_le_left 0 (upper s t), lower_nonnegative s t])

private lemma coordinate_le_one {n : ℕ} (t : stdSimplex ℝ (Ordinal n)) (i : Ordinal n) :
    t.val i ≤ 1 := by
  have h := Finset.single_le_sum (f := t.val) (fun j _ => t.property.1 j) (Finset.mem_univ i)
  rwa [t.property.2] at h

private lemma low_one {n : ℕ} (s : Layer n) (t : stdSimplex ℝ (Ordinal n)) :
    lowWeight s t.val 1 = 0 := by
  obtain ⟨i, hi⟩ := s.property
  have ht := coordinate_le_one t i
  exact max_eq_left (by linarith [upper_le_coordinate s t.val hi, le_max_left 1 (lower s t.val)])

private def baseEmbedding (n : ℕ) : Ordinal n ↪o Key n :=
  OrderEmbedding.ofStrictMono baseKey (fun _ _ h =>
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private lemma weights_at_start {n : ℕ} (t : stdSimplex ℝ (Ordinal n)) :
    weights true t 0 = stdSimplex.map (baseEmbedding n) t := by
  have he (k : Key n) : rawWeight true t.val 0 k =
      (stdSimplex.map (baseEmbedding n) t).val k := by
    classical
    change rawWeight true t.val 0 k = (FunOnFinite.linearMap ℝ ℝ (baseEmbedding n) t.val) k
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    unfold rawWeight
    simp only [↓reduceIte, high_zero, ite_self, Finset.sum_const_zero, add_zero, sub_zero]
    exact Finset.sum_congr rfl (fun i _ => by
      change (if baseKey i = k then max 0 (t.val i) else 0) =
        (if baseKey i = k then t.val i else 0)
      rw [max_eq_right (t.property.1 i)])
  have ht : (∑ k : Key n, rawWeight true t.val 0 k) = 1 := by
    simp_rw [he]
    exact (stdSimplex.map (baseEmbedding n) t).property.2
  apply Subtype.ext
  funext k
  change rawWeight true t.val 0 k / (∑ j, rawWeight true t.val 0 j) = _
  rw [ht, div_one, he]

private lemma weights_at_meet {n : ℕ} (t : stdSimplex ℝ (Ordinal n)) :
    weights true t 1 = weights false t 1 := by
  have he (k : Key n) : rawWeight true t.val 1 k = rawWeight false t.val 1 k := by
    have ht (i : Ordinal n) : max 0 (t.val i - 1) = 0 :=
      max_eq_left (sub_nonpos.mpr (coordinate_le_one t i))
    simp only [rawWeight, Bool.false_eq_true, ↓reduceIte, ht, low_one, ite_self,
      Finset.sum_const_zero]
  apply Subtype.ext
  funext k
  change rawWeight true t.val 1 k / (∑ j, rawWeight true t.val 1 j) =
    rawWeight false t.val 1 k / (∑ j, rawWeight false t.val 1 j)
  simp_rw [he]

private def canonicalLabels (n : ℕ) : IncreasingLabels n := ⟨Fin.val, fun _ _ h => h⟩

private noncomputable def prismCell {n : ℕ} (D : TopologicalCategory.{u}) (base : Bool)
    (x : Nerve D n) (a : IncreasingLabels n) (t : stdSimplex ℝ (Ordinal n))
    (r : Interval) : Labeled D :=
  assemble D x anchor anchor_monotone (keyLabel a.val) (weights base t r)
    (weights_labels base t r a.val a.property)

private lemma prism_face {m n : ℕ} (D : TopologicalCategory.{u}) (base : Bool)
    (φ : Ordinal m ↪o Ordinal n) (x : Nerve D n) (a : IncreasingLabels n)
    (t : stdSimplex ℝ (Ordinal m)) (r : Interval) :
    prismCell D base (nerveRestrict D φ.toOrderHom x)
      ⟨a.val ∘ φ, a.property.comp φ.strictMono⟩ t r =
      prismCell D base x a (stdSimplex.map φ t) r := by
  unfold prismCell
  exact assemble_push D x φ.toOrderHom anchor anchor anchor_monotone anchor_monotone
    _ _ _ _ _ _ (pushKey φ) (weights_push φ base t r) (fun _ => rfl) (keyLabel_push φ a.val)

private lemma prism_forget {n : ℕ} (D : TopologicalCategory.{u}) (base : Bool)
    (x : Nerve D n) (a b : IncreasingLabels n) (t : stdSimplex ℝ (Ordinal n))
    (r : Interval) :
    forgetLabels D (prismCell D base x a t r) = forgetLabels D (prismCell D base x b t r) :=
  rfl

private lemma prism_start {n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (a : IncreasingLabels n) (t : stdSimplex ℝ (Ordinal n)) :
    prismCell D true x a t 0 = Quot.mk _ ⟨n, (x, a), t⟩ := by
  rw [← assemble_original D x a t]
  unfold prismCell
  symm
  exact assemble_push D x OrderHom.id id anchor monotone_id anchor_monotone _ _ _ _ _ _
    (baseEmbedding n) (weights_at_start t) (fun _ => rfl) (fun i => (base_label a.val i).symm)

private lemma prism_meet {n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (a : IncreasingLabels n) (t : stdSimplex ℝ (Ordinal n)) :
    prismCell D true x a t 1 = prismCell D false x a t 1 := by
  unfold prismCell
  have h (w z : stdSimplex ℝ (Key n)) (hw : w = z)
      (ha : StrictMonoOn (keyLabel a.val) {k | w.val k ≠ 0})
      (hb : StrictMonoOn (keyLabel a.val) {k | z.val k ≠ 0}) :
      assemble D x anchor anchor_monotone (keyLabel a.val) w ha =
        assemble D x anchor anchor_monotone (keyLabel a.val) z hb := by
    subst z
    rfl
  exact h _ _ (weights_at_meet t) _ _

private lemma prism_inverse_labels {n : ℕ} (D : TopologicalCategory.{u}) (x : Nerve D n)
    (a b : IncreasingLabels n) (t : stdSimplex ℝ (Ordinal n)) :
    prismCell D false x a t 0 = prismCell D false x b t 0 := by
  unfold prismCell
  apply assembled_labels
  intro k hk
  cases weights_active hk with
  | original _ hb _ => cases hb
  | low s _ _ => rw [low_label, low_label]
  | high s h =>
    change 0 < highWeight s t.val 0 at h
    rw [high_zero] at h
    exact (lt_irrefl (0 : ℝ) h).elim

private lemma prism_continuous {P : Type*} [TopologicalSpace P] {n : ℕ}
    (D : TopologicalCategory.{u}) (base : Bool)
    (x : P → Nerve D n) (a : IncreasingLabels n) (t : P → stdSimplex ℝ (Ordinal n))
    (r : P → Interval) (hx : Continuous x) (ht : Continuous t) (hr : Continuous r) :
    Continuous (fun p => prismCell D base (x p) a (t p) (r p)) :=
  continuous_assemble D x hx anchor anchor_monotone (keyLabel a.val) _
    ((continuous_weights base).comp (ht.prodMk hr)) (fun p =>
      weights_labels base (t p) (r p) a.val a.property)

private instance (n : ℕ) : DiscreteTopology (IncreasingLabels n) := ⟨rfl⟩

private lemma prism_continuous_labels {P : Type*} [TopologicalSpace P] {n : ℕ}
    (D : TopologicalCategory.{u}) (base : Bool)
    (x : P → Nerve D n) (a : P → IncreasingLabels n) (t : P → stdSimplex ℝ (Ordinal n))
    (r : P → Interval) (hx : Continuous x) (ha : Continuous a)
    (ht : Continuous t) (hr : Continuous r) :
    Continuous (fun p => prismCell D base (x p) (a p) (t p) (r p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have he : ∀ᶠ q in nhds p, a q = a p :=
    ((isOpen_discrete ({a p} : Set (IncreasingLabels n))).preimage ha).mem_nhds (by simp)
  exact (prism_continuous D base x (a p) t r hx ht hr).continuousAt.congr
    (he.mono (fun q hq => by
      change prismCell D base (x q) (a p) (t q) (r q) =
        prismCell D base (x q) (a q) (t q) (r q)
      rw [hq]))

private noncomputable def inverseMap (D : TopologicalCategory.{u}) : C(Plain D, Labeled D) where
  toFun := Quot.lift (fun c : RealizationCells (Nerve D) =>
    prismCell D false c.2.1 (canonicalLabels c.1) c.2.2 0) (by
      intro a b h
      cases h with
      | @face m n φ x t =>
        let a := canonicalLabels n
        let a' : IncreasingLabels m := ⟨a.val ∘ φ, a.property.comp φ.strictMono⟩
        exact (prism_inverse_labels D _ _ a' t).trans (prism_face D false φ x a t 0))
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun n =>
    prism_continuous D false _ (canonicalLabels n) _ _
      continuous_fst continuous_snd continuous_const)

private noncomputable def descendPrism {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]
    {Y : Type v} [TopologicalSpace Y]
    (restrict : ∀ {m n : ℕ}, (Ordinal m ↪o Ordinal n) → X n → X m)
    (G : ∀ n, X n → stdSimplex ℝ (Ordinal n) → Interval → Y)
    (hG : ∀ {m n : ℕ} (φ : Ordinal m ↪o Ordinal n) (x : X n)
      (t : stdSimplex ℝ (Ordinal m)) (r : Interval),
      G m (restrict φ x) t r = G n x (stdSimplex.map φ t) r)
    (hC : ∀ n, Continuous (fun p : (X n × stdSimplex ℝ (Ordinal n)) × Interval =>
      G n p.1.1 p.1.2 p.2)) :
    C(Interval × FatRealization X restrict, Y) where
  toFun p := Quot.lift (fun c : RealizationCells X => G c.1 c.2.1 c.2.2 p.1)
    (by
      intro a b h
      cases h with
      | face φ x t => exact hG φ x t p.1) p.2
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    let e : Interval × RealizationCells X ≃ₜ
        Σ n, (X n × stdSimplex ℝ (Ordinal n)) × Interval :=
      (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
    let F (z : Σ n, (X n × stdSimplex ℝ (Ordinal n)) × Interval) : Y :=
      G z.1 z.2.1.1 z.2.1.2 z.2.2
    have hF : Continuous F := continuous_sigma (fun n => hC n)
    exact hF.comp e.continuous

private noncomputable def leftPrism (D : TopologicalCategory.{u}) (base : Bool) :
    C(Interval × Labeled D, Labeled D) :=
  descendPrism (unwoundRestrict D) (fun _ x t r => prismCell D base x.1 x.2 t r)
    (fun φ x t r => prism_face D base φ x.1 x.2 t r)
    (fun _ => prism_continuous_labels D base _ _ _ _
      continuous_fst.fst.fst continuous_fst.fst.snd continuous_fst.snd continuous_snd)

private noncomputable def rightPrism (D : TopologicalCategory.{u}) (base : Bool) :
    C(Interval × Plain D, Plain D) := by
  refine descendPrism (fun φ => nerveRestrict D φ.toOrderHom)
    (fun n x t r => forgetLabels D (prismCell D base x (canonicalLabels n) t r)) ?_ ?_
  · intro m n φ x t r
    let a := canonicalLabels n
    let a' : IncreasingLabels m := ⟨a.val ∘ φ, a.property.comp φ.strictMono⟩
    exact (prism_forget D base _ _ a' t r).trans
      (congrArg (forgetLabels D) (prism_face D base φ x a t r))
  · intro n
    exact (forgetLabels D).continuous.comp (prism_continuous D base _ (canonicalLabels n) _ _
      continuous_fst.fst continuous_fst.snd continuous_snd)

private lemma homotopic_join {X : Type u} [TopologicalSpace X]
    (A B : C(Interval × X, X)) (f g : C(X, X))
    (hA : ∀ x, A (0, x) = f x) (hB : ∀ x, B (0, x) = g x)
    (hAB : ∀ x, B (1, x) = A (1, x)) : f.Homotopic g := by
  let k : C(X, X) := ⟨fun x => A (1, x), A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h₁ : f.Homotopic k := ⟨⟨A, hA, fun _ => rfl⟩⟩
  have h₂ : g.Homotopic k := ⟨⟨B, hB, hAB⟩⟩
  exact h₁.trans h₂.symm

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_239512.main := by
  intro D
  refine ⟨⟨forgetLabels D, inverseMap D, ?_, ?_⟩⟩
  · apply homotopic_join (leftPrism D false) (leftPrism D true)
    · intro q
      refine Quot.inductionOn q ?_
      rintro ⟨n, ⟨x, a⟩, t⟩
      exact prism_inverse_labels D x a (canonicalLabels n) t
    · intro q
      refine Quot.inductionOn q ?_
      rintro ⟨n, ⟨x, a⟩, t⟩
      exact prism_start D x a t
    · intro q
      refine Quot.inductionOn q ?_
      rintro ⟨n, ⟨x, a⟩, t⟩
      exact prism_meet D x a t
  · apply homotopic_join (rightPrism D false) (rightPrism D true)
    · intro q
      refine Quot.inductionOn q ?_
      intro c
      rfl
    · intro q
      refine Quot.inductionOn q ?_
      rintro ⟨n, x, t⟩
      exact congrArg (forgetLabels D) (prism_start D x (canonicalLabels n) t)
    · intro q
      refine Quot.inductionOn q ?_
      rintro ⟨n, x, t⟩
      exact congrArg (forgetLabels D) (prism_meet D x (canonicalLabels n) t)
