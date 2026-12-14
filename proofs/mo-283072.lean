import OMAStatements.S_mo_283072

open CategoryTheory CategoryTheory.MonoidalCategory
open Filter Set
open scoped Topology BigOperators

namespace OMA.ContinuousWordProof
open OMA.S_mo_283072

variable {X : Type} [Fintype X] {linear : Bool}

private theorem left_wall (p : Word X linear) (t : ℝ) (h : t ≤ 0) :
    p.val.path t = 0 := p.property.2.1 t h

private theorem right_wall (p : Word X linear) (t : ℝ) (h : (p.val.time : ℝ) ≤ t) :
    p.val.path t = p.val.path p.val.time := p.property.2.2.1 t h

private theorem empty_ok : Admissible linear (Curve.empty X) := by
  refine ⟨continuous_const, ?_, ?_, ?_, ⟨∅, ?_, ?_⟩⟩
  · simp [Curve.empty]
  · simp [Curve.empty]
  · simp [Curve.empty]
  · intro t ht
    have hlo := ht.1
    have hhi := ht.2
    simp only [Curve.empty, NNReal.coe_zero] at hhi
    exact (not_lt_of_ge hlo.le hhi).elim
  · intro _ a b ha hab hb
    simp only [Curve.empty, NNReal.coe_zero] at hb
    linarith

private abbrev emptyWord : Word X linear := ⟨Curve.empty X, empty_ok⟩

private theorem join_left (p q : Word X linear) {t : ℝ} (ht : t ≤ p.val.time) :
    (p.val.join q.val).path t = p.val.path t := by
  simp [Curve.join, ht]

private theorem join_right (p q : Word X linear) {t : ℝ} (ht : (p.val.time : ℝ) ≤ t) :
    (p.val.join q.val).path t = p.val.path p.val.time + q.val.path (t - p.val.time) := by
  rcases ht.eq_or_lt with he | hl
  · subst t
    simp [Curve.join, left_wall q 0 le_rfl]
  · simp [Curve.join, not_le.mpr hl]

private theorem join_ok (p q : Word X linear) : Admissible linear (p.val.join q.val) := by
  classical
  have hp : 0 ≤ (p.val.time : ℝ) := p.val.time.property
  have hq : 0 ≤ (q.val.time : ℝ) := q.val.time.property
  have htime : ((p.val.join q.val).time : ℝ) = p.val.time + q.val.time := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun t : ℝ => if t ≤ (p.val.time : ℝ) then p.val.path t else
      p.val.path p.val.time + q.val.path (t - p.val.time))
    apply Continuous.if (p := fun t => t ≤ (p.val.time : ℝ)) _ p.property.1
      (continuous_const.add (q.property.1.comp (continuous_id.sub continuous_const)))
    intro t ht
    change t ∈ frontier (Iic (p.val.time : ℝ)) at ht
    rw [frontier_Iic, mem_singleton_iff] at ht
    subst t
    change p.val.path p.val.time =
      p.val.path p.val.time + q.val.path ((p.val.time : ℝ) - p.val.time)
    rw [sub_self, left_wall q 0 le_rfl, add_zero]
  · intro t ht
    rw [join_left p q (ht.trans hp), left_wall p t ht]
  · intro t ht
    rw [htime] at ht
    rw [join_right p q (by linarith), join_right p q (by rw [htime]; linarith)]
    rw [htime, add_sub_cancel_left, right_wall q _ (by linarith)]
  · intro t x
    by_cases ht : t ≤ (p.val.time : ℝ)
    · rw [join_left p q ht]
      exact p.property.2.2.2.1 t x
    · rw [join_right p q (le_of_not_ge ht)]
      exact add_nonneg (p.property.2.2.2.1 _ x) (q.property.2.2.2.1 _ x)
  · obtain ⟨cp, hdp, hap⟩ := p.property.2.2.2.2
    obtain ⟨cq, hdq, haq⟩ := q.property.2.2.2.2
    let shift : ℝ → ℝ := fun t => (p.val.time : ℝ) + t
    let cuts := insert (p.val.time : ℝ) (cp ∪ cq.image shift)
    refine ⟨cuts, ?_, ?_⟩
    · intro t ht hcut
      have hne : t ≠ (p.val.time : ℝ) := fun h => hcut (by simp [cuts, h])
      have ht₂ := ht.2
      rw [htime] at ht₂
      rcases lt_or_gt_of_ne hne with hl | hr
      · obtain ⟨v, hv, hd⟩ := hdp t ⟨ht.1, hl⟩
          (fun hc => hcut (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)))
        refine ⟨v, hv, hd.congr_of_eventuallyEq ?_⟩
        filter_upwards [gt_mem_nhds hl] with s hs
        exact join_left p q hs.le
      · have hn : t - (p.val.time : ℝ) ∉ cq := by
          intro hc
          apply hcut
          refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨_, hc, by dsimp [shift]; ring⟩
        obtain ⟨v, hv, hd⟩ := hdq _ ⟨by linarith, by linarith⟩ hn
        have htrans : HasDerivAt (fun s : ℝ => s - (p.val.time : ℝ)) 1 t := by
          simpa using (hasDerivAt_id t).sub_const (p.val.time : ℝ)
        have hcomp :
            HasDerivAt (fun s : ℝ => p.val.path p.val.time +
              q.val.path (s - p.val.time)) v t := by
          have hc : HasDerivAt (q.val.path ∘ fun s : ℝ => s - p.val.time) v t := by
            simpa only [one_smul] using hd.scomp t htrans
          exact hc.const_add (p.val.path p.val.time)
        refine ⟨v, hv, hcomp.congr_of_eventuallyEq ?_⟩
        filter_upwards [lt_mem_nhds hr] with s hs
        exact join_right p q hs.le
    · intro hlinear a b ha hab hb hn
      rw [htime] at hb
      have hside : ¬ (a < p.val.time ∧ (p.val.time : ℝ) < b) :=
        hn _ (by simp [cuts])
      by_cases hl : b ≤ (p.val.time : ℝ)
      · obtain ⟨v, hv⟩ := hap hlinear a b ha hab hl
          (fun c hc => hn c (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)))
        refine ⟨v, fun t ht => ?_⟩
        rw [join_left p q (ht.2.trans hl), join_left p q (hab.le.trans hl), hv t ht]
      · have hr : (p.val.time : ℝ) ≤ a := by
          by_contra! ha'
          exact hside ⟨ha', lt_of_not_ge hl⟩
        obtain ⟨v, hv⟩ := haq hlinear (a - p.val.time) (b - p.val.time)
          (by linarith) (by linarith) (by linarith) (by
            intro c hc hm
            apply hn (shift c) (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hc, rfl⟩)))
            change a - (p.val.time : ℝ) < c ∧ c < b - (p.val.time : ℝ) at hm
            change a < (p.val.time : ℝ) + c ∧ (p.val.time : ℝ) + c < b
            exact ⟨by linarith [hm.1], by linarith [hm.2]⟩)
        refine ⟨v, fun t ht => ?_⟩
        rw [join_right p q (hr.trans ht.1), join_right p q hr,
          hv (t - p.val.time) ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩]
        rw [show t - (p.val.time : ℝ) - (a - (p.val.time : ℝ)) = t - a by ring, add_assoc]

private noncomputable abbrev joinWord (p q : Word X linear) : Word X linear :=
  ⟨p.val.join q.val, join_ok p q⟩

omit [Fintype X] in
private theorem curve_eq {p q : Curve X} (ht : p.time = q.time) (hf : p.path = q.path) :
    p = q := by
  cases p
  cases q
  cases ht
  cases hf
  rfl

private theorem word_ext (p q : Word X linear) (h : p.val.time = q.val.time)
    (hp : ∀ t ∈ Icc 0 (p.val.time : ℝ), p.val.path t = q.val.path t) : p = q := by
  apply Subtype.ext
  apply curve_eq h
  funext t
  by_cases h0 : t ≤ 0
  · rw [left_wall p t h0, left_wall q t h0]
  by_cases hT : t ≤ (p.val.time : ℝ)
  · exact hp t ⟨le_of_not_ge h0, hT⟩
  · have ht : (p.val.time : ℝ) ≤ t := le_of_not_ge hT
    have hlast := hp (p.val.time : ℝ) ⟨p.val.time.property, le_rfl⟩
    rw [right_wall p t ht, right_wall q t (by simpa only [← h] using ht)]
    simpa only [← h] using hlast

private theorem join_end (p q : Word X linear) :
    (p.val.join q.val).path (p.val.join q.val).time =
      p.val.path p.val.time + q.val.path q.val.time := by
  have htime : ((p.val.join q.val).time : ℝ) = p.val.time + q.val.time := rfl
  rw [htime, join_right p q (by have := q.val.time.property; linarith)]
  rw [add_sub_cancel_left]

private theorem empty_join (p : Word X linear) : joinWord emptyWord p = p := by
  apply word_ext _ _ (zero_add p.val.time)
  intro t ht
  change ((Curve.empty X).join p.val).path t = p.val.path t
  rw [join_right (emptyWord : Word X linear) p ht.1]
  simp [Curve.empty]

private theorem join_empty (p : Word X linear) : joinWord p emptyWord = p := by
  apply word_ext _ _ (add_zero p.val.time)
  intro t ht
  exact join_left p emptyWord (by simpa [joinWord, Curve.join, emptyWord, Curve.empty] using ht.2)

private theorem join_assoc (p q r : Word X linear) :
    joinWord (joinWord p q) r = joinWord p (joinWord q r) := by
  apply word_ext _ _ (add_assoc p.val.time q.val.time r.val.time)
  intro t _
  have htime : (((joinWord p q).val.time : ℝ)) = p.val.time + q.val.time := rfl
  have hq : 0 ≤ (q.val.time : ℝ) := q.val.time.property
  change ((joinWord p q).val.join r.val).path t = (p.val.join (joinWord q r).val).path t
  by_cases ht : t ≤ (p.val.time : ℝ)
  · rw [join_left (joinWord p q) r (by rw [htime]; linarith), join_left p (joinWord q r) ht]
    exact join_left p q ht
  · have hpt : (p.val.time : ℝ) ≤ t := le_of_not_ge ht
    by_cases hqt : t ≤ (p.val.time : ℝ) + q.val.time
    · rw [join_left (joinWord p q) r (by rw [htime]; exact hqt),
        join_right p (joinWord q r) hpt, join_right p q hpt,
        join_left q r (by linarith)]
    · rw [join_right (joinWord p q) r (by rw [htime]; linarith),
        join_right p (joinWord q r) hpt, join_end p q,
        join_right q r (by linarith), htime]
      rw [show t - ((p.val.time : ℝ) + q.val.time) =
        t - (p.val.time : ℝ) - q.val.time by ring, add_assoc]

private theorem extend_interval (p : Curve X) (hp : IntervalAdmissible linear p) :
    ∃ q : Word X linear, q.val.time = p.time ∧
      ∀ t ∈ Icc 0 (p.time : ℝ), q.val.path t = p.path t := by
  let clamp : ℝ → ℝ := fun t => max 0 (min (p.time : ℝ) t)
  have hT : 0 ≤ (p.time : ℝ) := p.time.property
  have hm (t : ℝ) : clamp t ∈ Icc 0 (p.time : ℝ) :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hfix (t : ℝ) (ht : t ∈ Icc 0 (p.time : ℝ)) : clamp t = t := by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let q : Curve X := ⟨p.time, p.path ∘ clamp⟩
  have hpath (t : ℝ) (ht : t ∈ Icc 0 (p.time : ℝ)) : q.path t = p.path t :=
    congrArg p.path (hfix t ht)
  refine ⟨⟨q, ?_⟩, rfl, hpath⟩
  refine ⟨hp.1.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hm,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    change p.path (clamp t) = 0
    rw [show clamp t = 0 by
      exact max_eq_left (le_trans (min_le_right _ _) ht), hp.2.1]
  · intro t ht
    change (p.time : ℝ) ≤ t at ht
    change p.path (clamp t) = p.path (clamp p.time)
    rw [hfix _ ⟨hT, le_rfl⟩]
    congr 1
    exact show clamp t = (p.time : ℝ) by simp [clamp, min_eq_left ht]
  · intro t x
    exact hp.2.2.1 (clamp t) (hm t) x
  · obtain ⟨cuts, hd, ha⟩ := hp.2.2.2
    refine ⟨cuts, ?_, ?_⟩
    · intro t ht hcut
      obtain ⟨v, hv, hderiv⟩ := hd t ht hcut
      have hN : Icc 0 (p.time : ℝ) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      refine ⟨v, hv, (hderiv.hasDerivAt hN).congr_of_eventuallyEq ?_⟩
      filter_upwards [hN] with s hs
      exact hpath s hs
    · intro hlinear a b ha0 hab hb hcuts
      obtain ⟨v, hv⟩ := ha hlinear a b ha0 hab hb hcuts
      refine ⟨v, fun t ht => ?_⟩
      rw [hpath t ⟨ha0.trans ht.1, ht.2.trans hb⟩,
        hpath a ⟨ha0, hab.le.trans hb⟩, hv t ht]

private theorem restrict_interval (p : Word X linear) : IntervalAdmissible linear p.val := by
  refine ⟨p.property.1.continuousOn, left_wall p 0 le_rfl,
    fun t _ x => p.property.2.2.2.1 t x, ?_⟩
  obtain ⟨cuts, hd, ha⟩ := p.property.2.2.2.2
  exact ⟨cuts, fun t ht hc => by
    obtain ⟨v, hv, hderiv⟩ := hd t ht hc
    exact ⟨v, hv, hderiv.hasDerivWithinAt⟩, ha⟩


private noncomputable def wordMonoid : Monoid (Word X linear) where
  one := emptyWord
  mul := joinWord
  one_mul := empty_join
  mul_one := join_empty
  mul_assoc := join_assoc

private theorem clamp_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) :
    max a (min b (a + t)) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

omit [Fintype X] in
private theorem slice_time (f : ℝ → Space X) {a b : ℝ} (h : a ≤ b) :
    ((slice f a b h).time : ℝ) = b - a := rfl

omit [Fintype X] in
private theorem slice_apply (f : ℝ → Space X) {a b : ℝ} (h : a ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 (b - a)) :
    (slice f a b h).path t = f (a + t) - f a := by
  change f (max a (min b (a + t))) - f a = _
  rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]

private theorem good_restrict {f : ℝ → Space X} {a b c d : ℝ}
    (h : GoodOn linear f a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    GoodOn linear f c d := by
  refine ⟨fun t ht => h.1 t ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩, ?_⟩
  intro hl
  obtain ⟨v, hv⟩ := h.2 hl
  refine ⟨v, fun t ht => ?_⟩
  rw [hv t ⟨hac.trans ht.1, ht.2.trans hdb⟩, hv c ⟨hac, hcd.trans hdb⟩,
    add_assoc, ← add_smul]
  congr 2
  ring

private theorem good_mono {f : ℝ → Space X} {a b : ℝ}
    (hf : Continuous f) (h : GoodOn linear f a b) (i : X) :
    MonotoneOn (fun t => f t i) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) ((continuous_apply i).comp hf).continuousOn
  · rw [interior_Icc]
    intro t ht
    obtain ⟨v, _, hd⟩ := h.1 t ht
    exact ((hasDerivAt_pi.mp hd i).differentiableAt).differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨v, hv, hd⟩ := h.1 t ht
    change 0 ≤ deriv (fun t => f t i) t
    rw [(hasDerivAt_pi.mp hd i).deriv]
    exact hv.1 i

/-- Simultaneous translation of time and space preserves local regularity. -/
private theorem good_transport {f g : ℝ → Space X} {a b d : ℝ} {z : Space X}
    (h : GoodOn linear f a b)
    (he : ∀ t ∈ Icc (a + d) (b + d), g t = z + f (t - d)) :
    GoodOn linear g (a + d) (b + d) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨v, hv, hd⟩ := h.1 (t - d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hh : HasDerivAt (fun s : ℝ => s - d) 1 t := by
      simpa using (hasDerivAt_id t).sub_const d
    have hc : HasDerivAt (f ∘ fun s : ℝ => s - d) v t := by
      simpa only [one_smul] using hd.scomp t hh
    refine ⟨v, hv, (hc.const_add z).congr_of_eventuallyEq ?_⟩
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using he s hs
  · intro hl
    obtain ⟨v, hv⟩ := h.2 hl
    refine ⟨v, fun t ht => ?_⟩
    rw [he t ht, he (a + d) ⟨le_rfl, ht.1.trans ht.2⟩, hv (t - d)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      show a + d - d = a by ring, show t - d - a = t - (a + d) by ring, add_assoc]

private theorem slice_transport {f g : ℝ → Space X} {a b d : ℝ} {z : Space X}
    (hab : a ≤ b)
    (he : ∀ t ∈ Icc (a + d) (b + d), g t = z + f (t - d)) :
    slice g (a + d) (b + d) (by linarith) = slice f a b hab := by
  apply curve_eq
  · apply NNReal.eq
    change b + d - (a + d) = b - a
    ring
  · funext t
    have heq : max (a + d) (min (b + d) (a + d + t)) =
        max a (min b (a + t)) + d := by
      rw [show a + d + t = a + t + d by ring, min_add_add_right, max_add_add_right]
    change g (max (a + d) (min (b + d) (a + d + t))) - g (a + d) =
      f (max a (min b (a + t))) - f a
    rw [he _ (clamp_mem (by linarith) t), he _ ⟨le_rfl, by linarith⟩, heq,
      add_sub_cancel_right, add_sub_cancel_right, add_sub_add_left_eq_sub]

omit [Fintype X] in
private theorem slice_walls {f : ℝ → Space X} {a b : ℝ} (h : a ≤ b) :
    (∀ t ≤ 0, (slice f a b h).path t = 0) ∧
      (∀ t ≥ b - a, (slice f a b h).path t = f b - f a) := by
  constructor
  · intro t ht
    change f (max a (min b (a + t))) - f a = 0
    rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), sub_self]
  · intro t ht
    change f (max a (min b (a + t))) - f a = _
    rw [min_eq_left (by linarith), max_eq_right h]

private noncomputable def makePiece (f : ℝ → Space X) (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) (h : GoodOn linear f a b) : Piece (X := X) linear := by
  refine ⟨slice f a b hab, ?_, (slice_walls hab).1, ?_, ?_⟩
  · exact (hf.comp (continuous_const.max
        (continuous_const.min (continuous_const.add continuous_id)))).sub continuous_const
  · intro t ht
    change (slice f a b hab).path t = (slice f a b hab).path (b - a)
    rw [(slice_walls hab).2 t ht, (slice_walls hab).2 _ le_rfl]
  · have he : ∀ t ∈ Icc (a + -a) (b + -a),
        (slice f a b hab).path t = -f a + f (t - -a) := by
      intro t ht
      have ht' : t ∈ Icc 0 (b - a) := by simpa [sub_eq_add_neg] using ht
      rw [slice_apply f hab ht', show t - -a = a + t by ring, sub_eq_add_neg, add_comm]
    simpa [slice_time, sub_eq_add_neg] using good_transport h he

private theorem piece_ok (p : Piece (X := X) linear) : Admissible linear p.val := by
  refine ⟨p.property.1, p.property.2.1, p.property.2.2.1, ?_, ⟨∅, ?_, ?_⟩⟩
  · intro t i
    by_cases h0 : t ≤ 0
    · rw [p.property.2.1 t h0]
      exact le_rfl
    let s : ℝ := min t p.val.time
    have hs : s ∈ Icc 0 (p.val.time : ℝ) :=
      ⟨le_min (le_of_not_ge h0) p.val.time.property, min_le_right _ _⟩
    have h := good_mono p.property.1 p.property.2.2.2 i
      ⟨le_rfl, p.val.time.property⟩ hs hs.1
    have he : p.val.path t = p.val.path s := by
      by_cases ht : t ≤ (p.val.time : ℝ)
      · rw [show s = t by exact min_eq_left ht]
      · rw [show s = (p.val.time : ℝ) by exact min_eq_right (le_of_not_ge ht),
          p.property.2.2.1 t (le_of_not_ge ht)]
    change p.val.path 0 i ≤ p.val.path s i at h
    rw [p.property.2.1 0 le_rfl] at h
    simpa only [he, Pi.zero_apply] using h
  · exact fun t ht _ => p.property.2.2.2.1 t ht
  · intro hl a b ha hab hb _
    exact (good_restrict p.property.2.2.2 ha hab.le hb).2 hl

private theorem slice_self {p : Curve X} (h₀ : ∀ t ≤ 0, p.path t = 0)
    (hT : ∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) :
    slice p.path 0 p.time p.time.property = p := by
  apply curve_eq
  · apply NNReal.eq
    exact sub_zero _
  · funext t
    change p.path (max 0 (min (p.time : ℝ) (0 + t))) - p.path 0 = p.path t
    rw [zero_add, h₀ 0 le_rfl, sub_zero]
    by_cases ht : t ≤ 0
    · rw [max_eq_left ((min_le_right _ _).trans ht), h₀ 0 le_rfl, h₀ t ht]
    by_cases ht' : t ≤ (p.time : ℝ)
    · rw [min_eq_right ht', max_eq_right (le_of_not_ge ht)]
    · rw [min_eq_left (le_of_not_ge ht'), max_eq_right (show (0 : ℝ) ≤ p.time from p.time.property),
        hT t (le_of_not_ge ht')]

private theorem slice_join (f : ℝ → Space X) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (slice f a b hab).join (slice f b c hbc) = slice f a c (hab.trans hbc) := by
  apply curve_eq
  · apply NNReal.eq
    change b - a + (c - b) = c - a
    ring
  · funext t
    change (if t ≤ b - a then f (max a (min b (a + t))) - f a else
      (slice f a b hab).path (b - a) + (f (max b (min c (b + (t - (b - a))))) - f b))
        = f (max a (min c (a + t))) - f a
    split_ifs with ht
    · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    · have hbt : b ≤ a + t := by linarith
      have hmin : b ≤ min c (a + t) := le_min hbc hbt
      rw [(slice_walls hab).2 _ le_rfl,
        show b + (t - (b - a)) = a + t by ring,
        max_eq_right hmin, max_eq_right (hab.trans hmin)]
      abel

noncomputable local instance : Monoid (Word X linear) := wordMonoid

private noncomputable abbrev gen (p : Piece (X := X) linear) : Presented X linear :=
  PresentedMonoid.of (CutRelation X linear) p

private theorem gen_cut (p l r : Piece (X := X) linear) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ p.val.time)
    (hl : l.val = slice p.val.path 0 s hs)
    (hr : r.val = slice p.val.path s p.val.time ht) :
    gen p = gen l * gen r := by
  change PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.of p) =
    PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.of l * FreeMonoid.of r)
  exact (Con.eq _).mpr (ConGen.Rel.of _ _ (CutRelation.cut p l r s hs ht hl hr))

private theorem piece_cut {f : ℝ → Space X} (hf : Continuous f) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h : GoodOn linear f a c) :
    gen (makePiece f hf (hab.trans hbc) h) =
      gen (makePiece f hf hab (good_restrict h le_rfl hab hbc)) *
      gen (makePiece f hf hbc (good_restrict h hab hbc le_rfl)) := by
  have hleft : ∀ t ∈ Icc (a + -a) (b + -a),
      (slice f a c (hab.trans hbc)).path t = -f a + f (t - -a) := by
    intro t ht
    have ht' : t ∈ Icc 0 (c - a) := by
      constructor <;> have := ht.1 <;> have := ht.2 <;> linarith
    rw [slice_apply f (hab.trans hbc) ht', show t - -a = a + t by ring, sub_eq_add_neg, add_comm]
  have hright : ∀ t ∈ Icc (b + -a) (c + -a),
      (slice f a c (hab.trans hbc)).path t = -f a + f (t - -a) := by
    intro t ht
    have ht' : t ∈ Icc 0 (c - a) := by
      constructor <;> have := ht.1 <;> have := ht.2 <;> linarith
    rw [slice_apply f (hab.trans hbc) ht', show t - -a = a + t by ring, sub_eq_add_neg, add_comm]
  apply gen_cut _ _ _ (b - a) (sub_nonneg.mpr hab) (by
    change b - a ≤ c - a
    linarith)
  · change slice f a b hab = slice (slice f a c (hab.trans hbc)).path 0 (b - a) _
    simpa [sub_eq_add_neg] using (slice_transport hab hleft).symm
  · change slice f b c hbc = slice (slice f a c (hab.trans hbc)).path (b - a) (c - a) _
    simpa [sub_eq_add_neg] using (slice_transport hbc hright).symm

/-- A finite subdivision, evaluated in the presented monoid. The endpoints
are absolute and every leaf is normalized only when it is evaluated. -/
private inductive Evaluates (f : ℝ → Space X) (hf : Continuous f) :
    ℝ → ℝ → Presented X linear → Prop
  | piece {a b : ℝ} (hab : a ≤ b) (h : GoodOn linear f a b) :
      Evaluates f hf a b (gen (makePiece f hf hab h))
  | split {a b c : ℝ} {u v : Presented X linear}
      (hab : a ≤ b) (hbc : b ≤ c)
      (left : Evaluates f hf a b u) (right : Evaluates f hf b c v) :
      Evaluates f hf a c (u * v)

/-- Inserting a cut anywhere in a finite subdivision preserves its evaluation. -/
private theorem eval_cut {f : ℝ → Space X} {hf : Continuous f} {a c : ℝ}
    {w : Presented X linear} (hw : Evaluates f hf a c w) :
    ∀ b, a ≤ b → b ≤ c →
      ∃ u v, Evaluates f hf a b u ∧ Evaluates f hf b c v ∧ w = u * v := by
  induction hw with
  | piece hac h =>
    intro b hab hbc
    exact ⟨_, _, .piece hab (good_restrict h le_rfl hab hbc),
      .piece hbc (good_restrict h hab hbc le_rfl), piece_cut _ hab hbc h⟩
  | @split a s c u v has hsc hlu hrv ihl ihr =>
    intro b hab hbc
    by_cases hbs : b ≤ s
    · obtain ⟨x, y, hx, hy, he⟩ := ihl b hab hbs
      exact ⟨x, y * v, hx, .split hbs hsc hy hrv, by rw [he, mul_assoc]⟩
    · have hsb : s ≤ b := le_of_not_ge hbs
      obtain ⟨x, y, hx, hy, he⟩ := ihr b hsb hbc
      exact ⟨u * x, y, .split has hsb hlu hx, hy, by rw [he, mul_assoc]⟩

private theorem eval_good {f : ℝ → Space X} {hf : Continuous f} {a b : ℝ}
    {w : Presented X linear} (hw : Evaluates f hf a b w) :
    ∀ (hab : a ≤ b) (h : GoodOn linear f a b), w = gen (makePiece f hf hab h) := by
  induction hw with
  | piece _ _ => intros; rfl
  | split hab hbc _ _ ihl ihr =>
    intro _ h
    rw [ihl hab (good_restrict h le_rfl hab hbc),
      ihr hbc (good_restrict h hab hbc le_rfl), ← piece_cut hf hab hbc h]

/-- Compare two subdivisions by inserting the cuts of the first into the second. -/
private theorem eval_unique {f : ℝ → Space X} {hf : Continuous f} {a b : ℝ}
    {u v : Presented X linear} (hu : Evaluates f hf a b u) (hv : Evaluates f hf a b v) :
    u = v := by
  induction hu generalizing v with
  | piece hab h => exact (eval_good hv hab h).symm
  | @split a s b x y has hsb _ _ ihl ihr =>
    obtain ⟨u, v, hu, hv, he⟩ := eval_cut hv s has hsb
    rw [he, ihl hu, ihr hv]

private theorem eval_exists {f : ℝ → Space X} (hf : Continuous f) (cuts : Finset ℝ) :
    ∀ a b, a ≤ b →
      ((∀ c ∈ cuts, c ∉ Ioo a b) → GoodOn linear f a b) →
      (∀ c d, a ≤ c → c ≤ d → d ≤ b →
        (∀ x ∈ cuts, x ∉ Ioo c d) → GoodOn linear f c d) →
      ∃ w : Presented X linear, Evaluates f hf a b w := by
  classical
  induction cuts using Finset.strongInduction with
  | H cuts ih =>
    intro a b hab h hs
    by_cases hn : ∀ c ∈ cuts, c ∉ Ioo a b
    · exact ⟨_, .piece hab (h hn)⟩
    · push_neg at hn
      obtain ⟨c, hc, hac, hcb⟩ := hn
      have hLeft (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) (hyc : y ≤ c)
          (hn : ∀ t ∈ cuts.erase c, t ∉ Ioo x y) : GoodOn linear f x y := by
        apply hs x y hax hxy (hyc.trans hcb.le)
        intro t ht hti
        have hne : t ≠ c := by rintro rfl; exact (not_lt_of_ge hyc) hti.2
        exact hn t (Finset.mem_erase.mpr ⟨hne, ht⟩) hti
      have hRight (x y : ℝ) (hcx : c ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
          (hn : ∀ t ∈ cuts.erase c, t ∉ Ioo x y) : GoodOn linear f x y := by
        apply hs x y (hac.le.trans hcx) hxy hyb
        intro t ht hti
        have hne : t ≠ c := by rintro rfl; exact (not_lt_of_ge hcx) hti.1
        exact hn t (Finset.mem_erase.mpr ⟨hne, ht⟩) hti
      obtain ⟨u, hu⟩ := ih _ (Finset.erase_ssubset hc) a c hac.le
        (hLeft a c le_rfl hac.le le_rfl) hLeft
      obtain ⟨v, hv⟩ := ih _ (Finset.erase_ssubset hc) c b hcb.le
        (hRight c b le_rfl hcb.le le_rfl) hRight
      exact ⟨u * v, .split hac.le hcb.le hu hv⟩

private theorem word_eval (p : Word X linear) :
    ∃ w : Presented X linear, Evaluates p.val.path p.property.1 0 p.val.time w := by
  obtain ⟨cuts, hd, ha⟩ := p.property.2.2.2.2
  have h (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (p.val.time : ℝ))
      (hn : ∀ c ∈ cuts, c ∉ Ioo a b) : GoodOn linear p.val.path a b := by
    by_cases he : a = b
    · subst b
      refine ⟨fun t ht => (not_lt_of_ge ht.2.le ht.1).elim, fun _ => ⟨0, ?_⟩⟩
      intro t ht
      have ht' : t = a := le_antisymm ht.2 ht.1
      simp [ht']
    · exact ⟨fun t ht => hd t ⟨ha0.trans_lt ht.1, ht.2.trans_le hb⟩
        (fun hc => hn t hc ht), fun hl => ha hl a b ha0 (lt_of_le_of_ne hab he) hb hn⟩
  exact eval_exists p.property.1 cuts 0 p.val.time p.val.time.property
    (h 0 p.val.time le_rfl p.val.time.property le_rfl) h

private theorem eval_transport {f g : ℝ → Space X} {hf : Continuous f} (hg : Continuous g)
    {a b d : ℝ} {z : Space X} {w : Presented X linear}
    (hw : Evaluates f hf a b w)
    (he : ∀ t ∈ Icc (a + d) (b + d), g t = z + f (t - d)) :
    Evaluates g hg (a + d) (b + d) w := by
  induction hw with
  | piece hab h =>
    have hP : makePiece g hg (by linarith : _ ≤ _) (good_transport h he) =
        makePiece f hf hab h := Subtype.ext (slice_transport hab he)
    rw [← hP]
    exact .piece _ _
  | split hab hbc _ _ ihl ihr =>
    exact .split (by linarith) (by linarith)
      (ihl fun t ht => he t ⟨ht.1, ht.2.trans (by linarith)⟩)
      (ihr fun t ht => he t ⟨(by linarith : _ ≤ _).trans ht.1, ht.2⟩)

private noncomputable def encode : Presented X linear →* Word X linear :=
  PresentedMonoid.lift (fun p => ⟨p.val, piece_ok p⟩) (by
    intro a b h
    cases h with
    | zero p hp =>
      simp only [FreeMonoid.lift_eval_of, map_one]
      apply word_ext _ _ hp
      intro t ht
      have ht' : t ≤ 0 := by simpa only [hp, NNReal.coe_zero] using ht.2
      exact p.property.2.1 t ht'
    | cut p l r s hs ht hl hr =>
      simp only [FreeMonoid.lift_eval_of, map_mul]
      apply Subtype.ext
      change p.val = l.val.join r.val
      rw [hl, hr, slice_join, slice_self p.property.2.1 p.property.2.2.1])

private theorem encode_gen (p : Piece (X := X) linear) : (encode (gen p)).val = p.val := rfl

private theorem encode_eval {f : ℝ → Space X} {hf : Continuous f} {a b : ℝ}
    {w : Presented X linear} (hw : Evaluates f hf a b w) :
    ∀ hab : a ≤ b, (encode w).val = slice f a b hab := by
  induction hw with
  | piece hab h => intro _; exact encode_gen (makePiece f hf hab h)
  | split hab hbc _ _ ihl ihr =>
    intro _
    rw [map_mul]
    change (encode _).val.join (encode _).val = _
    rw [ihl hab, ihr hbc, slice_join]

private noncomputable def decode (p : Word X linear) : Presented X linear :=
  Classical.choose (word_eval p)

private theorem decode_eval (p : Word X linear) :
    Evaluates p.val.path p.property.1 0 p.val.time (decode p) :=
  Classical.choose_spec (word_eval p)

private theorem decode_piece (p : Piece (X := X) linear) :
    decode ⟨p.val, piece_ok p⟩ = gen p := by
  apply eval_unique (decode_eval ⟨p.val, piece_ok p⟩)
  have h : makePiece p.val.path p.property.1 p.val.time.property p.property.2.2.2 = p :=
    Subtype.ext (slice_self p.property.2.1 p.property.2.2.1)
  have he := Evaluates.piece (f := p.val.path) (hf := p.property.1)
    p.val.time.property p.property.2.2.2
  rw [h] at he
  exact he

private noncomputable def decodeHom : Word X linear →* Presented X linear where
  toFun := decode
  map_one' := by
    let p : Piece (X := X) linear := ⟨Curve.empty X, continuous_const,
      (empty_ok (X := X) (linear := linear)).2.1, (empty_ok (X := X) (linear := linear)).2.2.1, by
      refine ⟨?_, fun _ => ⟨0, by simp [Curve.empty]⟩⟩
      intro t ht
      have h := ht.2
      simp only [Curve.empty, NNReal.coe_zero] at h
      linarith [ht.1]⟩
    change decode ⟨p.val, piece_ok p⟩ = 1
    rw [decode_piece]
    change PresentedMonoid.mk (CutRelation X linear) (FreeMonoid.of p) =
      PresentedMonoid.mk (CutRelation X linear) 1
    exact (Con.eq _).mpr (ConGen.Rel.of _ _ (CutRelation.zero p rfl))
  map_mul' p q := by
    apply eval_unique (decode_eval (joinWord p q))
    have hp := p.val.time.property
    have hq := q.val.time.property
    have hleft : Evaluates (p.val.join q.val).path (join_ok p q).1
        0 p.val.time (decode p) := by
      have he : ∀ t ∈ Icc ((0 : ℝ) + 0) ((p.val.time : ℝ) + 0),
          (p.val.join q.val).path t = (0 : Space X) + p.val.path (t - 0) := by
        intro t ht
        simpa using join_left p q (by simpa using ht.2)
      simpa using eval_transport (join_ok p q).1 (decode_eval p) he
    have hright : Evaluates (p.val.join q.val).path (join_ok p q).1
        p.val.time (p.val.join q.val).time (decode q) := by
      have he : ∀ t ∈ Icc ((0 : ℝ) + p.val.time) ((q.val.time : ℝ) + p.val.time),
          (p.val.join q.val).path t = p.val.path p.val.time + q.val.path (t - p.val.time) :=
        fun t ht => join_right p q (by simpa using ht.1)
      have ht : (q.val.time : ℝ) + p.val.time = ((p.val.join q.val).time : ℝ) := by
        change _ = (p.val.time : ℝ) + q.val.time
        ring
      simpa only [zero_add, ht] using eval_transport (join_ok p q).1 (decode_eval q) he
    exact .split hp (by change (p.val.time : ℝ) ≤ p.val.time + q.val.time; linarith)
      hleft hright

private noncomputable def wordEquiv : Presented X linear ≃* Word X linear := by
  refine { encode with invFun := decode, left_inv := ?_, right_inv := ?_ }
  · have h : (decodeHom (X := X) (linear := linear)).comp encode = MonoidHom.id _ := by
      apply PresentedMonoid.ext
      intro p
      exact decode_piece p
    exact DFunLike.congr_fun h
  · intro p
    exact Subtype.ext ((encode_eval (decode_eval p) p.val.time.property).trans
      (slice_self (left_wall p) (right_wall p)))

private theorem axis_velocity (x : X) : Velocity (axis x) := by
  classical
  refine ⟨?_, ?_⟩
  · intro y
    dsimp [axis]
    split <;> norm_num
  · simp [axis, Finset.sum_ite_eq]

private noncomputable def letterPiece (x : X) : Piece (X := X) linear :=
  makePiece (fun t : ℝ => t • axis x) (continuous_id.smul continuous_const)
    (a := 0) (b := 1) zero_le_one (by
      refine ⟨?_, fun _ => ⟨axis x, ?_⟩⟩
      · intro t _
        refine ⟨axis x, axis_velocity x, hasDerivAt_pi.mpr fun y => ?_⟩
        change HasDerivAt (fun s : ℝ => s * axis x y) (axis x y) t
        simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (axis x y)
      · intro t _
        simp)

private noncomputable def letterWord (x : X) : Word X linear :=
  ⟨(letterPiece x).val, piece_ok (letterPiece x)⟩

private theorem letter_time (x : X) : (letterWord (linear := linear) x).val.time = 1 := by
  apply NNReal.eq
  change 1 - 0 = (1 : ℝ)
  exact sub_zero 1

private theorem letter_path (x : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (letterWord (linear := linear) x).val.path t = t • axis x := by
  change (slice (fun t : ℝ => t • axis x) 0 1 zero_le_one).path t = _
  rw [slice_apply _ zero_le_one (by simpa only [sub_zero] using ht)]
  simp

private theorem join_cancel_left (p q r : Word X linear)
    (h : joinWord p q = joinWord p r) : q = r := by
  have htime := congrArg (fun w : Word X linear => w.val.time) h
  change p.val.time + q.val.time = p.val.time + r.val.time at htime
  apply word_ext _ _ (add_left_cancel htime)
  intro t ht
  have hp := congrArg (fun w : Word X linear => w.val.path ((p.val.time : ℝ) + t)) h
  change (p.val.join q.val).path ((p.val.time : ℝ) + t) =
    (p.val.join r.val).path ((p.val.time : ℝ) + t) at hp
  have hpt : (p.val.time : ℝ) ≤ p.val.time + t := by linarith [ht.1]
  rw [join_right p q hpt, join_right p r hpt, add_sub_cancel_left] at hp
  exact add_left_cancel hp

private noncomputable def letters : FreeMonoid X →* Word X linear := FreeMonoid.lift letterWord

private theorem letters_cons (x : X) (xs : List X) :
    letters (linear := linear) (FreeMonoid.ofList (x :: xs)) =
      joinWord (letterWord x) (letters (FreeMonoid.ofList xs)) := by
  rw [FreeMonoid.ofList_cons, map_mul]
  have h : letters (linear := linear) (FreeMonoid.of x) = letterWord x :=
    FreeMonoid.lift_eval_of _ _
  rw [h]
  rfl

private theorem letters_nil : letters (X := X) (linear := linear) (FreeMonoid.ofList []) =
    emptyWord := (letters (X := X) (linear := linear)).map_one

private theorem letter_cons_ne_empty (x : X) (p : Word X linear) :
    joinWord (letterWord x) p ≠ emptyWord := by
  intro h
  have ht := congrArg (fun w : Word X linear => (w.val.time : ℝ)) h
  change ((letterWord (linear := linear) x).val.time : ℝ) + p.val.time = 0 at ht
  rw [letter_time, NNReal.coe_one] at ht
  linarith [p.val.time.property]

private theorem letters_injective : Function.Injective (letters (X := X) (linear := linear)) := by
  suffices h : Function.Injective
      (fun xs : List X => letters (linear := linear) (FreeMonoid.ofList xs)) by
    intro a b hab
    apply FreeMonoid.toList.injective
    apply h
    simpa only [FreeMonoid.ofList_toList] using hab
  change ∀ ⦃xs ys : List X⦄, _ → xs = ys
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hn := letter_cons_ne_empty y (letters (linear := linear) (FreeMonoid.ofList ys))
      change letters (FreeMonoid.ofList []) = letters (FreeMonoid.ofList (y :: ys)) at h
      rw [letters_nil, letters_cons] at h
      exact (hn h.symm).elim
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hn := letter_cons_ne_empty x (letters (linear := linear) (FreeMonoid.ofList xs))
      change letters (FreeMonoid.ofList (x :: xs)) = letters (FreeMonoid.ofList []) at h
      rw [letters_nil, letters_cons] at h
      exact (hn h).elim
    | cons y ys =>
      change letters (FreeMonoid.ofList (x :: xs)) = letters (FreeMonoid.ofList (y :: ys)) at h
      rw [letters_cons, letters_cons] at h
      have he := congrArg (fun w : Word X linear => w.val.path 1) h
      have hstart (a : X) (p : Word X linear) : (joinWord (letterWord a) p).val.path 1 = axis a := by
        change ((letterWord a).val.join p.val).path 1 = axis a
        have ht : (1 : ℝ) ≤ (letterWord (linear := linear) a).val.time := by
          rw [letter_time, NNReal.coe_one]
        rw [join_left (letterWord a) p ht]
        simpa only [one_smul] using letter_path (linear := linear) a 1 ⟨zero_le_one, le_rfl⟩
      dsimp only at he
      rw [hstart, hstart] at he
      have hxy : x = y := by
        classical
        by_contra hn
        have hh := congrFun he x
        simp [axis, Ne.symm hn] at hh
      subst y
      exact congrArg (List.cons x) (ih (join_cancel_left _ _ _ h))

end OMA.ContinuousWordProof

open OMA.S_mo_283072 OMA.ContinuousWordProof CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_283072.main := by
  intro X inst linear
  letI := monoidalOfHasFiniteCoproducts (PieceModels X linear)
  let I := Mon.trivial (PieceModels X linear)
  letI := wordMonoid (X := X) (linear := linear)
  have e := (initialIsInitial (C := PieceModels X linear)).uniqueUpToIso
    (Under.mkIdInitial (X := MonCat.of (Presented X linear)))
  have ee : I.X ≅ Under.mk (𝟙 (MonCat.of (Presented X linear))) := e
  let w : I.X.right ≃* Presented X linear :=
    { ee.hom.right.hom with
      invFun := ee.inv.right
      left_inv := fun x => by
        have h := congrArg (fun f => f.right) ee.hom_inv_id
        exact DFunLike.congr_fun (congrArg MonCat.Hom.hom h) x
      right_inv := fun x => by
        have h := congrArg (fun f => f.right) ee.inv_hom_id
        exact DFunLike.congr_fun (congrArg MonCat.Hom.hom h) x }
  have hw (p : Piece (X := X) linear) : w (I.X.hom (gen p)) = gen p := by
    have h := Under.w ee.hom
    exact DFunLike.congr_fun (congrArg MonCat.Hom.hom h) (gen p)
  refine ⟨I, wordMonoid, ?_, fun _ _ => rfl, rfl, ?_, ?_, ?_, ?_,
    extend_interval, restrict_interval⟩
  · intro M
    letI : Unique (I ⟶ M) := inferInstanceAs (Unique (Mon.trivial _ ⟶ M))
    exact ⟨default, trivial, fun f _ => Unique.eq_default f⟩
  · refine ⟨w.trans wordEquiv, fun p => ?_⟩
    change (encode (w (I.X.hom (gen p)))).val = p.val
    rw [hw]
    exact encode_gen p
  · intro M f hf
    let k := PresentedMonoid.lift f hf
    refine ⟨k.comp w.toMonoidHom, ?_, ?_⟩
    · intro p
      change k (w (I.X.hom (gen p))) = f p
      rw [hw]
      exact PresentedMonoid.lift_of f hf
    · intro j hj
      have he : j.comp w.symm.toMonoidHom = k := by
        apply PresentedMonoid.ext
        intro p
        have hp : w.symm (gen p) = I.X.hom (gen p) := by
          calc
            w.symm (gen p) = w.symm (w (I.X.hom (gen p))) := congrArg w.symm (hw p).symm
            _ = _ := w.symm_apply_apply _
        change j (w.symm (gen p)) = k (gen p)
        rw [hp, hj]
        exact (PresentedMonoid.lift_of f hf).symm
      ext x
      have h := DFunLike.congr_fun he (w x)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using h
  · refine ⟨letters, letters_injective, fun x => ?_⟩
    change (FreeMonoid.lift letterWord (FreeMonoid.of x)).val.time = 1 ∧ _
    rw [FreeMonoid.lift_eval_of]
    exact ⟨letter_time x, letter_path x⟩
  · intro p q
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl⟩
    · rintro ⟨h, hp⟩
      exact word_ext p q h hp
