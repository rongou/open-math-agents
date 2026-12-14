import FormalConjectures.ErdosProblems.«210»

/-! Adapted from the original merged proof and its closest-line argument.
The crossing inequalities order the reciprocal projections, and two slope signs
at the endpoints of an ordinary line suffice for the counting argument. -/

noncomputable section
open EuclideanGeometry Filter
open scoped Classical

namespace Erdos210Short

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def area (a b p : Plane) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

private def lenSq (a b : Plane) : ℝ := (b 0 - a 0)^2 + (b 1 - a 1)^2

private def along (a b o p : Plane) : ℝ :=
  (b 0 - a 0) * (p 0 - o 0) + (b 1 - a 1) * (p 1 - o 1)

private lemma lenSq_pos {a b : Plane} (hab : a ≠ b) : 0 < lenSq a b := by
  by_contra! h
  unfold lenSq at h
  have h₀ : (b 0 - a 0)^2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (b 1 - a 1)]) (sq_nonneg _)
  have h₁ : (b 1 - a 1)^2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (b 0 - a 0)]) (sq_nonneg _)
  apply hab
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h₀)).symm
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)).symm

@[simp] private lemma area_left (a b : Plane) : area a b a = 0 := by simp [area]
@[simp] private lemma area_right (a b : Plane) : area a b b = 0 := by unfold area; ring
@[simp] private lemma area_diag (a p : Plane) : area a a p = 0 := by simp [area]
@[simp] private lemma along_self (a b o : Plane) : along a b o o = 0 := by simp [along]

private lemma area_swap (a b p : Plane) : area b a p = -area a b p := by unfold area; ring
private lemma lenSq_swap (a b : Plane) : lenSq b a = lenSq a b := by unfold lenSq; ring

private lemma frame_len (a b o u v : Plane) :
    (along a b o v - along a b o u)^2 + (area a b v - area a b u)^2 =
      lenSq a b * lenSq u v := by unfold along area lenSq; ring

private lemma frame_area (a b o u v p : Plane) :
    (along a b o v - along a b o u) * (area a b p - area a b u) -
      (area a b v - area a b u) * (along a b o p - along a b o u) =
        lenSq a b * area u v p := by unfold along area lenSq; ring

private lemma frame_inj {a b o u v : Plane} (hab : a ≠ b)
    (hx : along a b o u = along a b o v) (hy : area a b u = area a b v) : u = v := by
  by_contra huv
  have h := frame_len a b o u v
  rw [hx, hy, sub_self, sub_self] at h
  have hpos := mul_pos (lenSq_pos hab) (lenSq_pos huv)
  exact hpos.ne' (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using h.symm)

private lemma along_add (a b o u v : Plane) (t : ℝ) :
    along a b o (u + t • (v - u)) = (1 - t) * along a b o u + t * along a b o v := by
  simp only [along, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma area_add (a b u v : Plane) (t : ℝ) :
    area a b (u + t • (v - u)) = (1 - t) * area a b u + t * area a b v := by
  simp only [area, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma line_param {a b p : Plane} :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, a + t • (b - a) = p := by
  simp [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply, add_comm]

private lemma mem_line {a b p : Plane} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ area a b p = 0 := by
  rw [line_param]
  constructor
  · rintro ⟨t, rfl⟩
    simp [area_add]
  · intro hp
    refine ⟨along a b a p / lenSq a b, frame_inj (o := a) hab ?_ ?_⟩
    · simp only [along_add, along_self, mul_zero, zero_add]
      have h : along a b a b = lenSq a b := by unfold along lenSq; ring
      rw [h, div_mul_cancel₀ _ (lenSq_pos hab).ne']
    · simp [area_add, hp]

private structure Nearest (s : Finset Plane) (p a b : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  off : area a b p ≠ 0
  min : ∀ u ∈ s, ∀ v ∈ s, area u v p ≠ 0 →
    (area a b p)^2 * lenSq u v ≤ lenSq a b * (area u v p)^2

private lemma Nearest.ne {s : Finset Plane} {p a b : Plane} (h : Nearest s p a b) : a ≠ b := by
  rintro rfl
  exact h.off (area_diag _ _)

private lemma Nearest.swap {s : Finset Plane} {p a b : Plane} (h : Nearest s p a b) :
    Nearest s p b a := by
  refine ⟨h.right, h.left, by simpa [area_swap b a p] using h.off, ?_⟩
  simpa [area_swap b a p, lenSq_swap b a, neg_sq] using h.min

private lemma nearest_exists (s : Finset Plane) (hs : ¬ Collinear ℝ (s : Set Plane)) (p : Plane) :
    ∃ a b, Nearest s p a b := by
  let pairs := (s ×ˢ s).filter fun ab => area ab.1 ab.2 p ≠ 0
  have hpairs : pairs.Nonempty := by
    by_contra h
    have hzero (a b : Plane) (ha : a ∈ s) (hb : b ∈ s) : area a b p = 0 := by
      by_contra hz
      exact h ⟨(a, b), by simp [pairs, ha, hb, hz]⟩
    have hcard : 2 < s.card := by
      by_contra! hcard
      exact hs (Erdos210.collinear_of_card_lt_three (by omega))
    obtain ⟨a, ha, b, hb, _, _, hab, _, _⟩ := Finset.two_lt_card.mp hcard
    apply hs
    rw [collinear_iff_of_mem (show a ∈ (s : Set Plane) from ha)]
    refine ⟨b - a, ?_⟩
    intro c hc
    have hcL : c ∈ line[ℝ, a, b] := by
      apply (mem_line hab).2
      have h₁ := hzero a b ha hb
      have h₂ := hzero b c hb hc
      have h₃ := hzero c a hc ha
      unfold area at h₁ h₂ h₃ ⊢
      linear_combination h₁ + h₂ + h₃
    obtain ⟨t, ht⟩ := line_param.mp hcL
    exact ⟨t, by simpa [vadd_eq_add, add_comm] using ht.symm⟩
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := pairs.exists_min_image
    (fun ab => (area ab.1 ab.2 p)^2 / lenSq ab.1 ab.2) hpairs
  have mem_pairs {u v : Plane} : (u, v) ∈ pairs ↔ u ∈ s ∧ v ∈ s ∧ area u v p ≠ 0 := by
    simp [pairs, and_assoc]
  obtain ⟨ha, hb, hp⟩ := mem_pairs.mp hab
  have len_pos {u v : Plane} (hoff : area u v p ≠ 0) : 0 < lenSq u v :=
    lenSq_pos (by rintro rfl; exact hoff (area_diag _ _))
  refine ⟨a, b, ha, hb, hp, fun u hu v hv hoff => ?_⟩
  have hn := hmin (u, v) (mem_pairs.mpr ⟨hu, hv, hoff⟩)
  simpa [mul_comm (lenSq a b)] using (div_le_div_iff₀ (len_pos hp) (len_pos hoff)).mp hn

-- The same comparison in translated and rotated coordinates with a common scale.
private lemma Nearest.compare {s : Finset Plane} {p a b : Plane} (h : Nearest s p a b)
    (o : Plane) {u v : Plane} (hu : u ∈ s) (hv : v ∈ s) :
    let x := along a b o
    let y := area a b
    let d := (x v - x u) * (y p - y u) - (y v - y u) * (x p - x u)
    d ≠ 0 → (y p)^2 * ((x v - x u)^2 + (y v - y u)^2) ≤ d^2 := by
  dsimp only
  rw [frame_area, frame_len]
  intro hd
  have hn := h.min u hu v hv (right_ne_zero_of_mul hd)
  have hm := mul_le_mul_of_nonneg_left hn (lenSq_pos h.ne).le
  nlinarith only [hm]

private def onLine (s : Finset Plane) (L : AffineSubspace ℝ Plane) : Finset Plane :=
  s.filter fun p => p ∈ L

@[simp] private lemma mem_onLine {s : Finset Plane} {L : AffineSubspace ℝ Plane} {p : Plane} :
    p ∈ onLine s L ↔ p ∈ s ∧ p ∈ L := Finset.mem_filter

private lemma pair_subset_onLine {s : Finset Plane} {a b : Plane} (ha : a ∈ s) (hb : b ∈ s) :
    ({a, b} : Finset Plane) ⊆ onLine s (line[ℝ, a, b]) := by
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨mem_onLine.mpr ⟨ha, left_mem_affineSpan_pair _ _ _⟩,
    mem_onLine.mpr ⟨hb, right_mem_affineSpan_pair _ _ _⟩⟩

private lemma ordinary_of_no_third {s : Finset Plane} {a b : Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (h : ∀ c ∈ onLine s (line[ℝ, a, b]), c = a ∨ c = b) :
    line[ℝ, a, b] ∈ ordinaryLines s := by
  have he : onLine s (line[ℝ, a, b]) = {a, b} := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨h c, by rintro (rfl | rfl) <;>
      simp [ha, hb, left_mem_affineSpan_pair, right_mem_affineSpan_pair]⟩
  exact mem_ordinaryLines.mpr ⟨⟨a, ha, b, hb, hab, rfl⟩,
    by change (onLine s _).card = 2; simp [he, hab]⟩

private lemma cross_sign {u v t H : ℝ} (hH : H ≠ 0) (ht : t ≠ 1)
    (h : H^2 * ((t * v - u)^2 + ((1 - t) * H)^2) ≤ (t * (v - u) * H)^2) :
    t * (1 - t) * (u * (u - v)) < 0 := by
  have h' : (t * v - u)^2 + ((1 - t) * H)^2 ≤ (t * (v - u))^2 := by
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hH)).mp
    rw [show H^2 * (t * (v - u))^2 = (t * (v - u) * H)^2 by ring]
    exact h
  have hpos : 0 < (1 - t)^2 * (u^2 + H^2) := by
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.symm))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hH))
  nlinarith only [h', hpos]

-- A nonzero factor common to all crossings forces all reciprocal coordinates
-- to lie on one side of the reciprocal coordinate at the chosen spoke.
private lemma reciprocal_order {u v k : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : k * (u * (u - v)) < 0) : (k * v) * (v⁻¹ - u⁻¹) < 0 := by
  have hid : u^2 * ((k * v) * (v⁻¹ - u⁻¹)) = k * (u * (u - v)) := by
    field_simp [hu, hv]
  apply (mul_lt_mul_iff_of_pos_left (sq_pos_of_ne_zero hu)).mp
  simpa only [hid, mul_zero] using h

-- If p lies on no ordinary line, its nearest joining line is ordinary.
private lemma nearest_ordinary {s : Finset Plane} {p a b : Plane} (hp : p ∈ s)
    (h : Nearest s p a b) (noOrd : ∀ L ∈ ordinaryLines s, p ∉ L) :
    line[ℝ, a, b] ∈ ordinaryLines s := by
  let T := onLine s (line[ℝ, a, b])
  let x := along a b p
  let y := area a b
  have hT (v : Plane) (hv : v ∈ T) : v ∈ s ∧ y v = 0 := by
    obtain ⟨hvS, hvL⟩ := mem_onLine.mp hv
    exact ⟨hvS, (mem_line h.ne).mp hvL⟩
  have ha : a ∈ T := mem_onLine.mpr ⟨h.left, left_mem_affineSpan_pair _ _ _⟩
  have hb : b ∈ T := mem_onLine.mpr ⟨h.right, right_mem_affineSpan_pair _ _ _⟩
  have xinj : Set.InjOn x T := fun u hu v hv he =>
    frame_inj h.ne he ((hT u hu).2.trans (hT v hv).2.symm)
  have cross (v : Plane) (hv : v ∈ T) :
      ∃ k : ℝ, ∀ u ∈ T, u ≠ v → k * (x u * (x u - x v)) < 0 := by
    have hpv : p ≠ v := fun e => h.off (e ▸ (hT v hv).2)
    have hord : line[ℝ, p, v] ∉ ordinaryLines s := fun hh =>
      noOrd _ hh (left_mem_affineSpan_pair _ _ _)
    have hw : ∃ w ∈ onLine s (line[ℝ, p, v]), w ≠ p ∧ w ≠ v := by
      by_contra! hn
      exact hord (ordinary_of_no_third hp (hT v hv).1 hpv
        (fun w hw => or_iff_not_imp_left.mpr (hn w hw)))
    obtain ⟨w, hw, hwp, hwv⟩ := hw
    obtain ⟨hwS, hwL⟩ := mem_onLine.mp hw
    obtain ⟨t, ht⟩ := line_param.mp hwL
    have ht0 : t ≠ 0 := by rintro rfl; exact hwp (by simpa using ht.symm)
    have ht1 : t ≠ 1 := by rintro rfl; exact hwv (by simpa using ht.symm)
    have hxw : x w = t * x v := by simp [x, ← ht, along_add]
    have hyw : y w = (1 - t) * y p := by rw [← ht]; simp [y, area_add, show area a b v = 0 from (hT v hv).2]
    refine ⟨t * (1 - t), fun u hu huv => ?_⟩
    have hxu : x u ≠ x v := fun he => huv (xinj hu hv he)
    have hyu := (hT u hu).2
    have hxp : x p = 0 := along_self _ _ _
    have hdet : (x w - x u) * (y p - y u) - (y w - y u) * (x p - x u) =
        t * (x v - x u) * y p := by rw [hxw, hyw, hxp, hyu]; ring
    have hm := h.compare p (hT u hu).1 hwS
    change _ ≠ 0 → _ at hm
    have hn := hm (by rw [hdet]; exact mul_ne_zero (mul_ne_zero ht0 (sub_ne_zero.mpr hxu.symm)) h.off)
    change (y p)^2 * ((x w - x u)^2 + (y w - y u)^2) ≤ _ at hn
    rw [hdet, hxw, hyw, hyu, sub_zero] at hn
    exact cross_sign h.off ht1 hn
  have xne (u : Plane) (hu : u ∈ T) : x u ≠ 0 := by
    have hv : ∃ v ∈ T, u ≠ v := by
      by_cases e : u = a
      · exact ⟨b, hb, e ▸ h.ne⟩
      · exact ⟨a, ha, e⟩
    obtain ⟨v, hv, huv⟩ := hv
    obtain ⟨k, hk⟩ := cross v hv
    intro e
    simpa [e] using hk u hu huv
  let score := fun u => (x u)⁻¹
  obtain ⟨u, hu, hmin⟩ := T.exists_min_image score ⟨a, ha⟩
  obtain ⟨w, hw, hmax⟩ := T.exists_max_image score ⟨a, ha⟩
  have hsubset : T ⊆ {u, w} := by
    intro v hv
    by_contra! hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨k, hk⟩ := cross v hv
    have hlo := reciprocal_order (xne u hu) (xne v hv) (hk u hu (Ne.symm hn.1))
    have hhi := reciprocal_order (xne w hw) (xne v hv) (hk w hw (Ne.symm hn.2))
    have h₁ : 0 ≤ (x v)⁻¹ - (x u)⁻¹ := sub_nonneg.mpr (hmin v hv)
    have h₂ : (x v)⁻¹ - (x w)⁻¹ ≤ 0 := sub_nonpos.mpr (hmax v hv)
    rcases le_total 0 (k * x v) with hk' | hk'
    · exact (not_lt_of_ge (mul_nonneg hk' h₁)) hlo
    · exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hk' h₂)) hhi
  have hcard := (Finset.card_le_card hsubset).trans Finset.card_le_two
  refine mem_ordinaryLines.mpr ⟨⟨a, h.left, b, h.right, h.ne, rfl⟩, ?_⟩
  change T.card = 2
  have ht : 2 ≤ T.card := by
    simpa [h.ne] using Finset.card_le_card (pair_subset_onLine h.left h.right)
  exact le_antisymm hcard ht

private def slope (a b o p : Plane) : ℝ := along a b o p / area a b p

private lemma slope_compare {s : Finset Plane} {a b o p q : Plane}
    (hp : Nearest s p a b) (hq : Nearest s q a b) (ho : o ∈ s) (ho' : area a b o = 0)
    (hqS : q ∈ s) (hne : slope a b o p ≠ slope a b o q) :
    (slope a b o q)^2 + 1 ≤ (slope a b o q - slope a b o p)^2 := by
  let x := along a b o
  let y := area a b
  let f := slope a b o
  have hx (r : Plane) (hr : y r ≠ 0) : x r = f r * y r :=
    (div_mul_cancel₀ (x r) hr).symm
  let d := (x q - x o) * (y p - y o) - (y q - y o) * (x p - x o)
  have hm : d ≠ 0 → (y p)^2 * ((x q - x o)^2 + (y q - y o)^2) ≤ d^2 :=
    hp.compare o ho hqS
  have hxo : x o = 0 := along_self _ _ _
  have hyo : y o = 0 := ho'
  have hd : x q * y p - y q * x p = (y p * y q) * (f q - f p) := by
    rw [hx p hp.off, hx q hq.off]
    ring
  have hd' : d = (y p * y q) * (f q - f p) := by simpa only [d, hxo, hyo, sub_zero] using hd
  rw [hd'] at hm
  have hn := hm (mul_ne_zero (mul_ne_zero hp.off hq.off) (sub_ne_zero.mpr hne.symm))
  simp only [hxo, hyo, sub_zero, hx q hq.off] at hn
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero (mul_ne_zero hp.off hq.off))).mp
  nlinarith only [hn]

private lemma same_sign_eq {u v : ℝ} (hs : (0 ≤ u ↔ 0 ≤ v))
    (h : u ≠ v → u^2 + 1 ≤ (u - v)^2 ∧ v^2 + 1 ≤ (v - u)^2) : u = v := by
  by_contra hne
  obtain ⟨hu, hv⟩ := h hne
  rcases le_total u v with huv | hvu <;> by_cases h₀ : 0 ≤ u
  · have hh := mul_nonneg h₀ (show 0 ≤ 2 * v - u by linarith)
    nlinarith only [hv, hh]
  · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge (hs.not.mp h₀))
      (show 0 ≤ v - 2 * u by linarith)
    nlinarith only [hu, hh]
  · have hh := mul_nonneg (hs.mp h₀) (show 0 ≤ 2 * u - v by linarith)
    nlinarith only [hu, hh]
  · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h₀)
      (show 0 ≤ u - 2 * v by linarith)
    nlinarith only [hv, hh]

-- A point with this nearest line is determined by its two slope signs.
private lemma nearest_card (s : Finset Plane) (a b : Plane) :
    (s.filter fun p => Nearest s p a b).card ≤ 4 := by
  let f (p : Plane) : Bool × Bool := (decide (0 ≤ slope a b a p), decide (0 ≤ slope a b b p))
  apply (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_).trans
    (show (Finset.univ : Finset (Bool × Bool)).card ≤ 4 by decide)
  intro p hp q hq he
  obtain ⟨hpS, hpN⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqN⟩ := Finset.mem_filter.mp hq
  have hs (o : Plane) (ho : o ∈ s) (hyo : area a b o = 0)
      (hsgn : (0 ≤ slope a b o p ↔ 0 ≤ slope a b o q)) : slope a b o p = slope a b o q :=
    same_sign_eq hsgn (fun hne => ⟨slope_compare hqN hpN ho hyo hpS hne.symm,
      slope_compare hpN hqN ho hyo hqS hne⟩)
  have h₁ := hs a hpN.left (area_left _ _) (by simpa [f] using congrArg Prod.fst he)
  have h₂ := hs b hpN.right (area_right _ _) (by simpa [f] using congrArg Prod.snd he)
  have hslope (r : Plane) :
      slope a b a r - slope a b b r = lenSq a b / area a b r := by
    rw [slope, slope, ← sub_div]
    congr 1
    unfold along lenSq
    ring
  have hdiv := congrArg₂ (· - ·) h₁ h₂
  rw [hslope p, hslope q] at hdiv
  have hy : area a b p = area a b q := by
    have hmul := (div_eq_div_iff hpN.off hqN.off).mp hdiv
    exact (mul_right_inj' (lenSq_pos hpN.ne).ne').mp hmul.symm
  exact frame_inj hpN.ne ((div_left_inj' hqN.off).mp (by simpa [slope, hy] using h₁)) hy

private def covered (s : Finset Plane) (L : AffineSubspace ℝ Plane) : Finset Plane :=
  s.filter fun p => p ∈ L ∨ ∃ a b, line[ℝ, a, b] = L ∧ Nearest s p a b

private lemma covered_card {s : Finset Plane} {L : AffineSubspace ℝ Plane}
    (hL : L ∈ ordinaryLines s) : (covered s L).card ≤ 6 := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := mem_ordinaryLines.mp hL
  let T := onLine s (line[ℝ, a, b])
  have hT : T = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact pair_subset_onLine ha hb
    · change (s.filter fun p => p ∈ line[ℝ, a, b]).card ≤ _
      simp [hcard, hab]
  let N := s.filter fun p => Nearest s p a b
  have hsub : covered s (line[ℝ, a, b]) ⊆ T ∪ N := by
    intro p hp
    obtain ⟨hp, hmem | ⟨u, v, he, hN⟩⟩ := Finset.mem_filter.mp hp
    · exact Finset.mem_union_left _ (mem_onLine.mpr ⟨hp, hmem⟩)
    · have hu : u ∈ T := mem_onLine.mpr ⟨hN.left, he ▸ left_mem_affineSpan_pair _ _ _⟩
      have hv : v ∈ T := mem_onLine.mpr ⟨hN.right, he ▸ right_mem_affineSpan_pair _ _ _⟩
      rw [hT] at hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hp, ?_⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hN.ne rfl).elim
      · exact hN
      · exact hN.swap
      · exact (hN.ne rfl).elim
  have hbound := (Finset.card_le_card hsub).trans (Finset.card_union_le T N)
  have hn := nearest_card s a b
  change T.card = 2 at hcard
  change N.card ≤ 4 at hn
  omega

private lemma ordinary_bound (s : Finset Plane) (hs : ¬ Collinear ℝ (s : Set Plane)) :
    s.card ≤ (ordinaryLines s).card * 6 := by
  have hsub : s ⊆ (ordinaryLines s).biUnion (covered s) := by
    intro p hp
    apply Finset.mem_biUnion.mpr
    by_cases h : ∃ L ∈ ordinaryLines s, p ∈ L
    · obtain ⟨L, hL, hmem⟩ := h
      exact ⟨L, hL, Finset.mem_filter.mpr ⟨hp, Or.inl hmem⟩⟩
    · push Not at h
      obtain ⟨a, b, hnear⟩ := nearest_exists s hs p
      exact ⟨line[ℝ, a, b], nearest_ordinary hp hnear h,
        Finset.mem_filter.mpr ⟨hp, Or.inr ⟨a, b, rfl, hnear⟩⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun _ => covered_card)

end Erdos210Short

theorem OMA.solution : type_of% @Erdos210.erdos_210.parts.i := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (max 3 (6 * m))] with n hn
  obtain ⟨s, hs, hc, hf⟩ := Erdos210.f_attained ((le_max_left _ _).trans hn)
  have h := Erdos210Short.ordinary_bound s hc
  rw [hs, hf] at h
  have hm := (le_max_right _ _).trans hn
  omega
