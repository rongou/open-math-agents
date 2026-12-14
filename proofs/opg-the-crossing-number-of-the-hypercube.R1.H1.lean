import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R1

/-!
# Upper Bound on the Crossing Number of the Hypercube (`cr(Q_d) ≤ (5/32) 4^d`)

Proves `OMA.R_opg_the_crossing_number_of_the_hypercube_R1.H1`:
  `∀ d : ℕ, (cr (hypercube d) : ℝ) ≤ 5 / 32 * 4 ^ d`.

## Source & Credits
- Problem statement: `OMA.S_opg_the_crossing_number_of_the_hypercube`
  Source: https://www.openproblemgarden.org/op/the_crossing_number_of_the_hypercube
  Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
- Reduction R1: `OMA.R_opg_the_crossing_number_of_the_hypercube_R1`
  Credit: @julianibarz
- Mathematical construction:
  * Balanced doubling induction `Q_d → Q_{d+1}` via signed polygonal drawings
    (cf. T. Madej, J. Graph Theory 15 (1991), 81–97; L. Faria and C. M. H. de Figueiredo,
    Math. Slovaca 50 (2000), 271–287; Faria–Figueiredo–Sýkora–Vrťo, J. Graph Theory 59 (2008), 145–159).
  * Verified balanced 1744-crossing polygonal base certificate for `Q_7`
    (cf. Yang–Wang–Wang–Zhou), checked in Lean's kernel via a BVH sweep, together with
    `Q_0` doubling for `d < 7`.
  * Piecewise-linear `PolyDrawing` to admissible `Drawing.Good` bridge.
-/

namespace HypercubeDoubling
open Set OMA.S_opg_the_crossing_number_of_the_hypercube
abbrev Pt := ℝ × ℝ
def cross2 (a b : Pt) : ℝ := a.1 * b.2 - a.2 * b.1
def dot2 (a b : Pt) : ℝ := a.1 * b.1 + a.2 * b.2
def orient2 (a b c : Pt) : ℝ := cross2 (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2)
def segPt (a b : Pt) (t : ℝ) : Pt := ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)
def segClosed (a b : Pt) : Set Pt := segPt a b '' Set.Icc (0 : ℝ) 1
def SegCross (a b c d : Pt) : Prop :=
 orient2 a b c * orient2 a b d < 0 ∧ orient2 c d a * orient2 c d b < 0
def SegMeetAt (a b c d p : Pt) : Prop :=
 segClosed a b ∩ segClosed c d ⊆ {p}
def sub2 (a b : Pt) : Pt := (a.1 - b.1, a.2 - b.2)
def add2 (a b : Pt) : Pt := (a.1 + b.1, a.2 + b.2)
def smul2 (r : ℝ) (a : Pt) : Pt := (r * a.1, r * a.2)
def normSq2 (a : Pt) : ℝ := a.1 ^ 2 + a.2 ^ 2
noncomputable def norm2 (a : Pt) : ℝ := Real.sqrt (normSq2 a)
def rot90 (a : Pt) : Pt := (-a.2, a.1)
lemma segPt_zero (a b : Pt) : segPt a b 0 = a := by ext <;> simp [segPt]
lemma segPt_one (a b : Pt) : segPt a b 1 = b := by ext <;> simp [segPt]
lemma segPt_symm (a b : Pt) (t : ℝ) : segPt b a (1 - t) = segPt a b t := by ext <;> simp [segPt] <;> ring
lemma segClosed_symm (a b : Pt) : segClosed b a = segClosed a b := by
 ext p
 constructor
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
   exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [← segPt_symm]; simp⟩
 · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
   exact ⟨1 - t, ⟨by linarith, by linarith⟩, segPt_symm a b t⟩
lemma orient2_segPt_right (a b c d : Pt) (s : ℝ) :
 orient2 a b (segPt c d s) = (1 - s) * orient2 a b c + s * orient2 a b d := by
 simp only [orient2, cross2, segPt]
 ring
lemma orient2_segPt_self (a b : Pt) (t : ℝ) :
 orient2 a b (segPt a b t) = 0 := by
 simp only [orient2, cross2, segPt]
 ring
lemma orient2_swap_left (a b c : Pt) : orient2 b a c = -orient2 a b c := by
 simp only [orient2, cross2]
 ring
lemma segCross_symm (a b c d : Pt) : SegCross a b c d ↔ SegCross c d a b := by simp only [SegCross, and_comm]
lemma segCross_swap_left (a b c d : Pt) : SegCross b a c d ↔ SegCross a b c d := by
 unfold SegCross
 rw [orient2_swap_left a b c, orient2_swap_left a b d]
 constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
lemma segCross_swap_right (a b c d : Pt) : SegCross a b d c ↔ SegCross a b c d := by rw [segCross_symm, segCross_swap_left, segCross_symm]
lemma segClosed_disjoint_of_orient_pos (a b c d : Pt)
 (h : 0 < orient2 a b c * orient2 a b d) :
 segClosed a b ∩ segClosed c d = ∅ := by
 ext p
 simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 rintro ⟨t, -, rfl⟩ ⟨s, ⟨hs0, hs1⟩, hEq⟩
 have h0 : orient2 a b (segPt c d s) = 0 := by rw [hEq, orient2_segPt_self]
 rw [orient2_segPt_right] at h0
 rcases mul_pos_iff.mp h with ⟨hc, hd⟩ | ⟨hc, hd⟩
 · have : 0 < (1 - s) * orient2 a b c + s * orient2 a b d := by
    rcases eq_or_lt_of_le hs0 with rfl | hs0'
    · simp; linarith
    · nlinarith
   linarith
 · have : (1 - s) * orient2 a b c + s * orient2 a b d < 0 := by
    rcases eq_or_lt_of_le hs0 with rfl | hs0'
    · simp; linarith
    · nlinarith
   linarith
lemma segClosed_disjoint_of_orient_pos' (a b c d : Pt)
 (h : 0 < orient2 c d a * orient2 c d b) :
 segClosed a b ∩ segClosed c d = ∅ := by
 rw [inter_comm]
 exact segClosed_disjoint_of_orient_pos c d a b h
lemma segClosed_disjoint_of_halfspace (a b c d p₀ v : Pt)
 (h1 : ∀ x ∈ segClosed a b, dot2 (sub2 x p₀) v ≤ 0 ∧ (dot2 (sub2 x p₀) v = 0 → x = b))
 (h2 : ∀ y ∈ segClosed c d, 0 ≤ dot2 (sub2 y p₀) v ∧ (dot2 (sub2 y p₀) v = 0 → y = c))
 (hne : b ≠ c) :
 segClosed a b ∩ segClosed c d = ∅ := by
 ext x
 simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 intro hx1 hx2
 have ⟨hl, hle⟩ := h1 x hx1
 have ⟨hr, hre⟩ := h2 x hx2
 have h0 : dot2 (sub2 x p₀) v = 0 := le_antisymm hl hr
 exact hne ((hle h0).symm.trans (hre h0))
lemma segMeetAt_of_noncollinear (a b c : Pt)
 (h : cross2 (sub2 b a) (sub2 c a) ≠ 0) :
 SegMeetAt a b a c a := by
 rintro p ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, ⟨s, ⟨hs0, hs1⟩, hEq⟩⟩
 simp only [mem_singleton_iff]
 have hx : t * (b.1 - a.1) = s * (c.1 - a.1) := by have := congrArg Prod.fst hEq; simp only [segPt] at this; linarith
 have hy : t * (b.2 - a.2) = s * (c.2 - a.2) := by have := congrArg Prod.snd hEq; simp only [segPt] at this; linarith
 have hcross : s * cross2 (sub2 b a) (sub2 c a) = 0 := by
  simp only [cross2, sub2]
  linear_combination -(b.1 - a.1) * hy + (b.2 - a.2) * hx
 have hs : s = 0 := (mul_eq_zero.mp hcross).resolve_right h
 rw [← hEq, hs, segPt_zero]
lemma segMeetAt_of_opposite_ray (a b c : Pt)
 (hdot : dot2 (sub2 b a) (sub2 c a) < 0) :
 SegMeetAt a b a c a := by
 rintro p ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, ⟨s, ⟨hs0, hs1⟩, hEq⟩⟩
 simp only [mem_singleton_iff]
 have hx : t * (b.1 - a.1) = s * (c.1 - a.1) := by have := congrArg Prod.fst hEq; simp only [segPt] at this; linarith
 have hy : t * (b.2 - a.2) = s * (c.2 - a.2) := by have := congrArg Prod.snd hEq; simp only [segPt] at this; linarith
 have hsq : t * s * dot2 (sub2 b a) (sub2 c a) =
  t ^ 2 * normSq2 (sub2 b a) := by
  simp only [dot2, normSq2, sub2]
  linear_combination -t * (b.1 - a.1) * hx - t * (b.2 - a.2) * hy
 have hnn : 0 ≤ t ^ 2 * normSq2 (sub2 b a) := by simp only [normSq2]; positivity
 have hts : t * s ≤ 0 := by nlinarith
 have hts0 : t * s = 0 := le_antisymm hts (mul_nonneg ht0 hs0)
 rcases mul_eq_zero.mp hts0 with rfl | rfl
 · exact segPt_zero a b
 · rw [← hEq, segPt_zero]
lemma segPt_dist_le (a b a' b' : Pt) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
 (δ : ℝ) (ha : |a.1 - a'.1| ≤ δ ∧ |a.2 - a'.2| ≤ δ)
 (hb : |b.1 - b'.1| ≤ δ ∧ |b.2 - b'.2| ≤ δ) :
 |(segPt a b t).1 - (segPt a' b' t).1| ≤ δ ∧
 |(segPt a b t).2 - (segPt a' b' t).2| ≤ δ := by
 have h1t : 0 ≤ 1 - t := by linarith
 constructor
 · have hEq : (segPt a b t).1 - (segPt a' b' t).1 =
    (1 - t) * (a.1 - a'.1) + t * (b.1 - b'.1) := by simp [segPt]; ring
   rw [hEq]
   calc |(1 - t) * (a.1 - a'.1) + t * (b.1 - b'.1)|
    ≤ |(1 - t) * (a.1 - a'.1)| + |t * (b.1 - b'.1)| := abs_add_le _ _
    _ = (1 - t) * |a.1 - a'.1| + t * |b.1 - b'.1| := by rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
    _ ≤ (1 - t) * δ + t * δ := by nlinarith [ha.1, hb.1]
    _ = δ := by ring
 · have hEq : (segPt a b t).2 - (segPt a' b' t).2 =
    (1 - t) * (a.2 - a'.2) + t * (b.2 - b'.2) := by simp [segPt]; ring
   rw [hEq]
   calc |(1 - t) * (a.2 - a'.2) + t * (b.2 - b'.2)|
    ≤ |(1 - t) * (a.2 - a'.2)| + |t * (b.2 - b'.2)| := abs_add_le _ _
    _ = (1 - t) * |a.2 - a'.2| + t * |b.2 - b'.2| := by rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
    _ ≤ (1 - t) * δ + t * δ := by nlinarith [ha.2, hb.2]
    _ = δ := by ring
def nearPt (δ : ℝ) (p q : Pt) : Prop := |p.1 - q.1| ≤ δ ∧ |p.2 - q.2| ≤ δ
lemma segClosed_disjoint_open (a b c d : Pt)
 (hdisj : segClosed a b ∩ segClosed c d = ∅) :
 ∃ δ > 0, ∀ a' b' c' d',
  nearPt δ a a' → nearPt δ b b' → nearPt δ c c' → nearPt δ d d' →
  segClosed a' b' ∩ segClosed c' d' = ∅ := by
 let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
 let f : ℝ × ℝ → ℝ := fun p =>
  |(segPt a b p.1).1 - (segPt c d p.2).1| + |(segPt a b p.1).2 - (segPt c d p.2).2|
 have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
 have hne : S.Nonempty := ⟨(0, 0), by simp [S]⟩
 have hcont : Continuous f := by
  unfold f segPt
  fun_prop
 obtain ⟨⟨t₀, s₀⟩, hts₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
 have hpos : 0 < f (t₀, s₀) := by
  have hnn : 0 ≤ f (t₀, s₀) := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases eq_or_lt_of_le hnn with h0 | hlt
  · exfalso
    have h1 : |(segPt a b t₀).1 - (segPt c d s₀).1| = 0 := by
     have := abs_nonneg ((segPt a b t₀).1 - (segPt c d s₀).1)
     have := abs_nonneg ((segPt a b t₀).2 - (segPt c d s₀).2)
     linarith
    have h2 : |(segPt a b t₀).2 - (segPt c d s₀).2| = 0 := by
     have := abs_nonneg ((segPt a b t₀).1 - (segPt c d s₀).1)
     have := abs_nonneg ((segPt a b t₀).2 - (segPt c d s₀).2)
     linarith
    have hEq : segPt a b t₀ = segPt c d s₀ := by
     ext
     · linarith [abs_eq_zero.mp h1]
     · linarith [abs_eq_zero.mp h2]
    have hmem : segPt a b t₀ ∈ segClosed a b ∩ segClosed c d :=
     ⟨⟨t₀, hts₀.1, rfl⟩, ⟨s₀, hts₀.2, hEq.symm⟩⟩
    rw [hdisj] at hmem
    exact hmem
  · exact hlt
 refine ⟨f (t₀, s₀) / 8, by linarith, fun a' b' c' d' ha hb hc hd => ?_⟩
 ext p
 simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 rintro ⟨t, ht, rfl⟩ ⟨s, hs, hEq⟩
 have hle : f (t₀, s₀) ≤ f (t, s) := hmin ⟨ht, hs⟩
 have htab := segPt_dist_le a b a' b' t ht.1 ht.2 (f (t₀, s₀) / 8) ha hb
 have hscd := segPt_dist_le c d c' d' s hs.1 hs.2 (f (t₀, s₀) / 8) hc hd
 have hx0 : (segPt a' b' t).1 = (segPt c' d' s).1 := congrArg Prod.fst hEq.symm
 have hy0 : (segPt a' b' t).2 = (segPt c' d' s).2 := congrArg Prod.snd hEq.symm
 have hdx : |(segPt a b t).1 - (segPt c d s).1| ≤ f (t₀, s₀) / 4 := by
  have : (segPt a b t).1 - (segPt c d s).1 =
   ((segPt a b t).1 - (segPt a' b' t).1) - ((segPt c d s).1 - (segPt c' d' s).1) := by
   linarith
  rw [this]
  calc _ ≤ |(segPt a b t).1 - (segPt a' b' t).1| + |(segPt c d s).1 - (segPt c' d' s).1| :=
   abs_sub _ _
   _ ≤ _ := by linarith [htab.1, hscd.1]
 have hdy : |(segPt a b t).2 - (segPt c d s).2| ≤ f (t₀, s₀) / 4 := by
  have : (segPt a b t).2 - (segPt c d s).2 =
   ((segPt a b t).2 - (segPt a' b' t).2) - ((segPt c d s).2 - (segPt c' d' s).2) := by
   linarith
  rw [this]
  calc _ ≤ |(segPt a b t).2 - (segPt a' b' t).2| + |(segPt c d s).2 - (segPt c' d' s).2| :=
   abs_sub _ _
   _ ≤ _ := by linarith [htab.2, hscd.2]
 have : f (t, s) ≤ f (t₀, s₀) / 2 := by dsimp [f]; linarith
 linarith
lemma orient2_cont_bound (a b c a' b' c' : Pt) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
 (ha : nearPt δ a a') (hb : nearPt δ b b') (hc : nearPt δ c c') :
 |orient2 a b c - orient2 a' b' c'| ≤
  δ * (2 * (|b.1 - a.1| + |b.2 - a.2| + |c.1 - a.1| + |c.2 - a.2|) + 8) := by
 set ux := b.1 - a.1; set uy := b.2 - a.2
 set vx := c.1 - a.1; set vy := c.2 - a.2
 set dux := (b'.1 - a'.1) - ux; set duy := (b'.2 - a'.2) - uy
 set dvx := (c'.1 - a'.1) - vx; set dvy := (c'.2 - a'.2) - vy
 have hdux : |dux| ≤ 2 * δ := by
  have : dux = (b'.1 - b.1) - (a'.1 - a.1) := by dsimp [dux, ux]; ring
  rw [this]
  have hb1 : |b'.1 - b.1| ≤ δ := by rw [abs_sub_comm]; exact hb.1
  have ha1 : |a'.1 - a.1| ≤ δ := by rw [abs_sub_comm]; exact ha.1
  linarith [abs_sub (b'.1 - b.1) (a'.1 - a.1)]
 have hduy : |duy| ≤ 2 * δ := by
  have : duy = (b'.2 - b.2) - (a'.2 - a.2) := by dsimp [duy, uy]; ring
  rw [this]
  have hb2 : |b'.2 - b.2| ≤ δ := by rw [abs_sub_comm]; exact hb.2
  have ha2 : |a'.2 - a.2| ≤ δ := by rw [abs_sub_comm]; exact ha.2
  linarith [abs_sub (b'.2 - b.2) (a'.2 - a.2)]
 have hdvx : |dvx| ≤ 2 * δ := by
  have : dvx = (c'.1 - c.1) - (a'.1 - a.1) := by dsimp [dvx, vx]; ring
  rw [this]
  have hc1 : |c'.1 - c.1| ≤ δ := by rw [abs_sub_comm]; exact hc.1
  have ha1 : |a'.1 - a.1| ≤ δ := by rw [abs_sub_comm]; exact ha.1
  linarith [abs_sub (c'.1 - c.1) (a'.1 - a.1)]
 have hdvy : |dvy| ≤ 2 * δ := by
  have : dvy = (c'.2 - c.2) - (a'.2 - a.2) := by dsimp [dvy, vy]; ring
  rw [this]
  have hc2 : |c'.2 - c.2| ≤ δ := by rw [abs_sub_comm]; exact hc.2
  have ha2 : |a'.2 - a.2| ≤ δ := by rw [abs_sub_comm]; exact ha.2
  linarith [abs_sub (c'.2 - c.2) (a'.2 - a.2)]
 have hEq : orient2 a b c - orient2 a' b' c' =
  -(ux * dvy + dux * vy + dux * dvy - (uy * dvx + duy * vx + duy * dvx)) := by
  simp only [orient2, cross2, dux, duy, dvx, dvy, ux, uy, vx, vy]
  ring
 rw [hEq, abs_neg]
 have h1 : |ux * dvy| ≤ |ux| * (2 * δ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdvy (abs_nonneg _)
 have h2 : |dux * vy| ≤ (2 * δ) * |vy| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdux (abs_nonneg _)
 have h3 : |dux * dvy| ≤ 4 * δ := by
  rw [abs_mul]
  have : |dux| * |dvy| ≤ (2 * δ) * (2 * δ) :=
   mul_le_mul hdux hdvy (abs_nonneg _) (by linarith)
  nlinarith
 have h4 : |uy * dvx| ≤ |uy| * (2 * δ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdvx (abs_nonneg _)
 have h5 : |duy * vx| ≤ (2 * δ) * |vx| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hduy (abs_nonneg _)
 have h6 : |duy * dvx| ≤ 4 * δ := by
  rw [abs_mul]
  have : |duy| * |dvx| ≤ (2 * δ) * (2 * δ) :=
   mul_le_mul hduy hdvx (abs_nonneg _) (by linarith)
  nlinarith
 calc |ux * dvy + dux * vy + dux * dvy - (uy * dvx + duy * vx + duy * dvx)|
  ≤ |ux * dvy + dux * vy + dux * dvy| + |uy * dvx + duy * vx + duy * dvx| := abs_sub _ _
  _ ≤ (|ux * dvy| + |dux * vy| + |dux * dvy|) + (|uy * dvx| + |duy * vx| + |duy * dvx|) := by
   linarith [abs_add_le (ux * dvy + dux * vy) (dux * dvy), abs_add_le (ux * dvy) (dux * vy),
    abs_add_le (uy * dvx + duy * vx) (duy * dvx), abs_add_le (uy * dvx) (duy * vx)]
  _ ≤ _ := by linarith
lemma segCross_open (a b c d : Pt) (h : SegCross a b c d) :
 ∃ δ > 0, ∀ a' b' c' d',
  nearPt δ a a' → nearPt δ b b' → nearPt δ c c' → nearPt δ d d' →
  SegCross a' b' c' d' := by
 have hopen1 : ∀ x y z : Pt, orient2 x y z ≠ 0 →
  ∃ δ > 0, ∀ x' y' z', nearPt δ x x' → nearPt δ y y' → nearPt δ z z' →
   (0 < orient2 x y z → 0 < orient2 x' y' z') ∧
   (orient2 x y z < 0 → orient2 x' y' z' < 0) := by
  intro x y z hne
  set M := 2 * (|y.1 - x.1| + |y.2 - x.2| + |z.1 - x.1| + |z.2 - x.2|) + 8
  have hM : 0 < M := by positivity
  set δ := min 1 (|orient2 x y z| / (2 * M))
  have hδ : 0 < δ := lt_min one_pos (div_pos (abs_pos.mpr hne) (by linarith))
  refine ⟨δ, hδ, fun x' y' z' hx hy hz => ?_⟩
  have hbd := orient2_cont_bound x y z x' y' z' δ (le_of_lt hδ) (min_le_left _ _) hx hy hz
  have hδM : δ * M ≤ |orient2 x y z| / 2 := by
   have hle : δ ≤ |orient2 x y z| / (2 * M) := min_le_right _ _
   calc δ * M ≤ (|orient2 x y z| / (2 * M)) * M := by nlinarith
    _ = |orient2 x y z| / 2 := by field_simp
  have hdiff : |orient2 x y z - orient2 x' y' z'| ≤ |orient2 x y z| / 2 := hbd.trans hδM
  constructor <;> intro hs
  · rw [abs_of_pos hs] at hdiff; linarith [(abs_le.mp hdiff).2]
  · rw [abs_of_neg hs] at hdiff; linarith [(abs_le.mp hdiff).1]
 have ho1 : orient2 a b c ≠ 0 := fun hz => by unfold SegCross at h; simp [hz] at h
 have ho2 : orient2 a b d ≠ 0 := fun hz => by unfold SegCross at h; simp [hz] at h
 have ho3 : orient2 c d a ≠ 0 := fun hz => by unfold SegCross at h; simp [hz] at h
 have ho4 : orient2 c d b ≠ 0 := fun hz => by unfold SegCross at h; simp [hz] at h
 obtain ⟨δ1, hδ1, H1⟩ := hopen1 a b c ho1
 obtain ⟨δ2, hδ2, H2⟩ := hopen1 a b d ho2
 obtain ⟨δ3, hδ3, H3⟩ := hopen1 c d a ho3
 obtain ⟨δ4, hδ4, H4⟩ := hopen1 c d b ho4
 set δ := min (min δ1 δ2) (min δ3 δ4)
 have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)
 have weaken : ∀ {ε₁ ε₂ : ℝ} {p q : Pt}, ε₁ ≤ ε₂ → nearPt ε₁ p q → nearPt ε₂ p q :=
  fun hle hp => ⟨hp.1.trans hle, hp.2.trans hle⟩
 refine ⟨δ, hδ, fun a' b' c' d' ha hb hc hd => ?_⟩
 have h1 := H1 a' b' c'
  (weaken ((min_le_left _ _).trans (min_le_left _ _)) ha)
  (weaken ((min_le_left _ _).trans (min_le_left _ _)) hb)
  (weaken ((min_le_left _ _).trans (min_le_left _ _)) hc)
 have h2 := H2 a' b' d'
  (weaken ((min_le_left _ _).trans (min_le_right _ _)) ha)
  (weaken ((min_le_left _ _).trans (min_le_right _ _)) hb)
  (weaken ((min_le_left _ _).trans (min_le_right _ _)) hd)
 have h3 := H3 c' d' a'
  (weaken ((min_le_right _ _).trans (min_le_left _ _)) hc)
  (weaken ((min_le_right _ _).trans (min_le_left _ _)) hd)
  (weaken ((min_le_right _ _).trans (min_le_left _ _)) ha)
 have h4 := H4 c' d' b'
  (weaken ((min_le_right _ _).trans (min_le_right _ _)) hc)
  (weaken ((min_le_right _ _).trans (min_le_right _ _)) hd)
  (weaken ((min_le_right _ _).trans (min_le_right _ _)) hb)
 constructor
 · rcases mul_neg_iff.mp h.1 with ⟨hp, hn⟩ | ⟨hn, hp⟩
   · exact mul_neg_of_pos_of_neg (h1.1 hp) (h2.2 hn)
   · exact mul_neg_of_neg_of_pos (h1.2 hn) (h2.1 hp)
 · rcases mul_neg_iff.mp h.2 with ⟨hp, hn⟩ | ⟨hn, hp⟩
   · exact mul_neg_of_pos_of_neg (h3.1 hp) (h4.2 hn)
   · exact mul_neg_of_neg_of_pos (h3.2 hn) (h4.1 hp)
lemma normSq2_nonneg (a : Pt) : 0 ≤ normSq2 a := by unfold normSq2; positivity
lemma normSq2_pos_iff (a : Pt) : 0 < normSq2 a ↔ a ≠ (0, 0) := by
 unfold normSq2
 constructor
 · intro h h0; subst h0; simp at h
 · intro hne
   have hnn : 0 ≤ a.1 ^ 2 + a.2 ^ 2 := by positivity
   rcases eq_or_lt_of_le hnn with h0 | hlt
   · exfalso
     have h1 : a.1 = 0 := by nlinarith
     have h2 : a.2 = 0 := by nlinarith
     exact hne (Prod.ext h1 h2)
   · exact hlt
lemma norm2_pos {a : Pt} (h : a ≠ (0, 0)) : 0 < norm2 a :=
 Real.sqrt_pos.mpr ((normSq2_pos_iff a).mpr h)
lemma norm2_sq (a : Pt) : norm2 a ^ 2 = normSq2 a :=
 Real.sq_sqrt (normSq2_nonneg a)
lemma sub2_ne_zero {a b : Pt} (h : a ≠ b) : sub2 b a ≠ (0, 0) := by
 intro heq
 apply h
 ext
 · have := congrArg Prod.fst heq; simp [sub2] at this; linarith
 · have := congrArg Prod.snd heq; simp [sub2] at this; linarith
noncomputable def unitDir (a b : Pt) : Pt :=
 smul2 (1 / norm2 (sub2 b a)) (sub2 b a)
lemma normSq2_unitDir {a b : Pt} (h : a ≠ b) : normSq2 (unitDir a b) = 1 := by
 have hpos : 0 < norm2 (sub2 b a) := norm2_pos (sub2_ne_zero h)
 have hsq : norm2 (sub2 b a) ^ 2 = normSq2 (sub2 b a) := norm2_sq (sub2 b a)
 have hne : norm2 (sub2 b a) ≠ 0 := ne_of_gt hpos
 unfold unitDir smul2 normSq2
 simp only [mul_pow, one_div]
 have h1 : (norm2 (sub2 b a))⁻¹ ^ 2 * (sub2 b a).1 ^ 2 +
  (norm2 (sub2 b a))⁻¹ ^ 2 * (sub2 b a).2 ^ 2 =
  ((sub2 b a).1 ^ 2 + (sub2 b a).2 ^ 2) / (norm2 (sub2 b a) ^ 2) := by
  field_simp
 rw [h1, hsq]
 unfold normSq2
 exact div_self (ne_of_gt ((normSq2_pos_iff _).mpr (sub2_ne_zero h)))
lemma unitDir_symm (a b : Pt) : unitDir b a = smul2 (-1) (unitDir a b) := by
 have hns : normSq2 (sub2 a b) = normSq2 (sub2 b a) := by unfold normSq2 sub2; ring
 have hn : norm2 (sub2 a b) = norm2 (sub2 b a) := by unfold norm2; rw [hns]
 unfold unitDir
 rw [hn]
 ext <;> simp [smul2, sub2] <;> ring
lemma sub2_eq_norm_smul_unitDir {a b : Pt} (h : a ≠ b) :
 sub2 b a = smul2 (norm2 (sub2 b a)) (unitDir a b) := by
 have hne : norm2 (sub2 b a) ≠ 0 := ne_of_gt (norm2_pos (sub2_ne_zero h))
 ext <;> simp [unitDir, smul2] <;> field_simp
lemma dot2_rot90_self (u : Pt) : dot2 (rot90 u) u = 0 := by simp [dot2, rot90]; ring
lemma dot2_rot90_rot90 (u v : Pt) : dot2 (rot90 u) (rot90 v) = dot2 u v := by simp [dot2, rot90]; ring
lemma one_add_dot2_pos_of_unit {u₁ u₂ : Pt}
 (h1 : normSq2 u₁ = 1) (h2 : normSq2 u₂ = 1) (hne : add2 u₁ u₂ ≠ (0, 0)) :
 0 < 1 + dot2 u₁ u₂ := by
 have hpos : 0 < normSq2 (add2 u₁ u₂) := (normSq2_pos_iff _).mpr hne
 have hEq : normSq2 (add2 u₁ u₂) = normSq2 u₁ + normSq2 u₂ + 2 * dot2 u₁ u₂ := by simp [normSq2, add2, dot2]; ring
 linarith
lemma unitDir_add_ne_zero_of_consec_meet {a b c : Pt}
 (hab : a ≠ b) (hbc : b ≠ c) (hmeet : SegMeetAt a b b c b) :
 add2 (unitDir a b) (unitDir b c) ≠ (0, 0) := by
 intro hsum
 have hu2 : unitDir b c = smul2 (-1) (unitDir a b) := by
  ext
  · have := congrArg Prod.fst hsum; simp [add2, smul2] at this ⊢; linarith
  · have := congrArg Prod.snd hsum; simp [add2, smul2] at this ⊢; linarith
 set L1 := norm2 (sub2 b a)
 set L2 := norm2 (sub2 c b)
 have hL1 : 0 < L1 := norm2_pos (sub2_ne_zero hab)
 have hL2 : 0 < L2 := norm2_pos (sub2_ne_zero hbc)
 set r := min L1 L2 / 2
 have hr : 0 < r := by positivity
 have hr1 : r ≤ L1 := by dsimp [r]; linarith [min_le_left L1 L2]
 have hr2 : r ≤ L2 := by dsimp [r]; linarith [min_le_right L1 L2]
 set t1 := 1 - r / L1
 set t2 := r / L2
 have ht1 : t1 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [sub_nonneg]; exact (div_le_one hL1).mpr hr1
  · have : 0 ≤ r / L1 := div_nonneg (le_of_lt hr) (le_of_lt hL1); linarith
 have ht2 : t2 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (le_of_lt hr) (le_of_lt hL2)
  · exact (div_le_one hL2).mpr hr2
 have hsub1 := sub2_eq_norm_smul_unitDir hab
 have hsub2 := sub2_eq_norm_smul_unitDir hbc
 have hEqPt : segPt a b t1 = segPt b c t2 := by
  have h1x : b.1 - a.1 = L1 * (unitDir a b).1 := congrArg Prod.fst hsub1
  have h1y : b.2 - a.2 = L1 * (unitDir a b).2 := congrArg Prod.snd hsub1
  have h2x : c.1 - b.1 = L2 * -(unitDir a b).1 := by
   have := congrArg Prod.fst hsub2; rw [hu2] at this; simp only [smul2] at this
   change c.1 - b.1 = L2 * (-1 * (unitDir a b).1) at this; linarith
  have h2y : c.2 - b.2 = L2 * -(unitDir a b).2 := by
   have := congrArg Prod.snd hsub2; rw [hu2] at this; simp only [smul2] at this
   change c.2 - b.2 = L2 * (-1 * (unitDir a b).2) at this; linarith
  ext
  · simp only [segPt, t1, t2]
    have hL1ne : L1 ≠ 0 := ne_of_gt hL1
    have hL2ne : L2 ≠ 0 := ne_of_gt hL2
    have hax : a.1 = b.1 - L1 * (unitDir a b).1 := by linarith
    have hcx : c.1 = b.1 - L2 * (unitDir a b).1 := by linarith
    rw [hax, hcx]; field_simp; ring
  · simp only [segPt, t1, t2]
    have hL1ne : L1 ≠ 0 := ne_of_gt hL1
    have hL2ne : L2 ≠ 0 := ne_of_gt hL2
    have hay : a.2 = b.2 - L1 * (unitDir a b).2 := by linarith
    have hcy : c.2 = b.2 - L2 * (unitDir a b).2 := by linarith
    rw [hay, hcy]; field_simp; ring
 have hmem : segPt b c t2 ∈ segClosed a b ∩ segClosed b c :=
  ⟨⟨t1, ht1, hEqPt⟩, ⟨t2, ht2, rfl⟩⟩
 have hEqB : segPt b c t2 = b := by have := hmeet hmem; simpa using this
 have ht2_pos : 0 < t2 := div_pos hr hL2
 apply hbc
 ext
 · have := congrArg Prod.fst hEqB; simp [segPt] at this; nlinarith
 · have := congrArg Prod.snd hEqB; simp [segPt] at this; nlinarith
noncomputable def miter (u₁ u₂ : Pt) : Pt :=
 smul2 (1 / (1 + dot2 u₁ u₂)) (add2 (rot90 u₁) (rot90 u₂))
lemma miter_symm (u₁ u₂ : Pt) :
 miter (smul2 (-1) u₂) (smul2 (-1) u₁) = smul2 (-1) (miter u₁ u₂) := by
 have hd : dot2 (smul2 (-1) u₂) (smul2 (-1) u₁) = dot2 u₁ u₂ := by simp [dot2, smul2]; ring
 unfold miter
 rw [hd]
 ext <;> simp [smul2, add2, rot90] <;> ring
lemma dot2_miter_left {u₁ u₂ : Pt}
 (h1 : normSq2 u₁ = 1) (h2 : normSq2 u₂ = 1) (hne : add2 u₁ u₂ ≠ (0, 0)) :
 dot2 (miter u₁ u₂) (rot90 u₁) = 1 := by
 have hpos := ne_of_gt (one_add_dot2_pos_of_unit h1 h2 hne)
 have hnum : dot2 (add2 (rot90 u₁) (rot90 u₂)) (rot90 u₁) = 1 + dot2 u₁ u₂ := by
  have : dot2 (add2 (rot90 u₁) (rot90 u₂)) (rot90 u₁) = normSq2 u₁ + dot2 u₁ u₂ := by simp [dot2, add2, rot90, normSq2]; ring
  rw [this, h1]
 have hstep : dot2 (miter u₁ u₂) (rot90 u₁) =
  (1 / (1 + dot2 u₁ u₂)) * dot2 (add2 (rot90 u₁) (rot90 u₂)) (rot90 u₁) := by
  simp [miter, dot2, smul2]; ring
 rw [hstep, hnum]
 field_simp
lemma dot2_miter_right {u₁ u₂ : Pt}
 (h1 : normSq2 u₁ = 1) (h2 : normSq2 u₂ = 1) (hne : add2 u₁ u₂ ≠ (0, 0)) :
 dot2 (miter u₁ u₂) (rot90 u₂) = 1 := by
 have hcomm : miter u₁ u₂ = miter u₂ u₁ := by ext <;> simp [miter, dot2, add2, rot90, smul2] <;> ring
 rw [hcomm]
 exact dot2_miter_left h2 h1 (by
  intro h0; apply hne; ext
  · have := congrArg Prod.fst h0; simp [add2] at this ⊢; linarith
  · have := congrArg Prod.snd h0; simp [add2] at this ⊢; linarith)
lemma dot2_miter_sum (u₁ u₂ : Pt) : dot2 (miter u₁ u₂) (add2 u₁ u₂) = 0 := by
 simp only [miter, dot2, smul2, add2, rot90]
 ring
lemma sub2_eq_smul_of_dot2_rot90_zero {v u : Pt} (hu : normSq2 u = 1)
 (hperp : dot2 v (rot90 u) = 0) :
 v = smul2 (dot2 v u) u := by
 simp only [normSq2] at hu
 simp only [dot2, rot90] at hperp
 ext
 · simp only [smul2, dot2]
   linear_combination -v.1 * hu - u.2 * hperp
 · simp only [smul2, dot2]
   linear_combination -v.2 * hu + u.1 * hperp
lemma offset_seg_parallel {p q w₁ w₂ : Pt} {s : ℝ}
 (hpq : p ≠ q)
 (hw₁ : dot2 w₁ (rot90 (unitDir p q)) = 1)
 (hw₂ : dot2 w₂ (rot90 (unitDir p q)) = 1) :
 let u := unitDir p q
 let p' := add2 p (smul2 s w₁)
 let q' := add2 q (smul2 s w₂)
 sub2 q' p' = smul2 (norm2 (sub2 q p) + s * (dot2 w₂ u - dot2 w₁ u)) u := by
 intro u p' q'
 have hu : normSq2 u = 1 := normSq2_unitDir hpq
 have hsub := sub2_eq_norm_smul_unitDir hpq
 have hperp : dot2 (sub2 q' p') (rot90 u) = 0 := by
  have h1 : dot2 (sub2 q p) (rot90 u) = 0 := by rw [hsub]; simp [dot2, smul2, rot90]; ring
  have hEq : dot2 (sub2 q' p') (rot90 u) =
   dot2 (sub2 q p) (rot90 u) + s * (dot2 w₂ (rot90 u) - dot2 w₁ (rot90 u)) := by
   simp [sub2, add2, smul2, dot2, p', q']; ring
  rw [hEq, h1, hw₁, hw₂]; ring
 have hdot : dot2 (sub2 q' p') u = norm2 (sub2 q p) + s * (dot2 w₂ u - dot2 w₁ u) := by
  have h1 : dot2 (sub2 q p) u = norm2 (sub2 q p) := by
   have : dot2 (smul2 (norm2 (sub2 q p)) u) u = norm2 (sub2 q p) * normSq2 u := by simp [dot2, smul2, normSq2]; ring
   rw [← hsub] at this
   rw [this, hu, mul_one]
  have hEq : dot2 (sub2 q' p') u =
   dot2 (sub2 q p) u + s * (dot2 w₂ u - dot2 w₁ u) := by
   simp [sub2, add2, smul2, dot2, p', q']; ring
  rw [hEq, h1]
 rw [← hdot]
 exact sub2_eq_smul_of_dot2_rot90_zero hu hperp
lemma offset_same_seg_disjoint {p q w₁ w₂ : Pt} {ε : ℝ} (hε : 0 < ε)
 (hpq : p ≠ q)
 (hw₁ : dot2 w₁ (rot90 (unitDir p q)) = 1)
 (hw₂ : dot2 w₂ (rot90 (unitDir p q)) = 1) :
 segClosed (add2 p (smul2 ε w₁)) (add2 q (smul2 ε w₂)) ∩
 segClosed (add2 p (smul2 (-ε) w₁)) (add2 q (smul2 (-ε) w₂)) = ∅ := by
 set u := unitDir p q
 have hsub := sub2_eq_norm_smul_unitDir hpq
 have hqp0 : dot2 (sub2 q p) (rot90 u) = 0 := by rw [hsub]; simp [dot2, smul2, rot90]; ring
 ext x
 simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 rintro ⟨t, -, rfl⟩ ⟨s, -, hEq⟩
 have hdot_pos : dot2 (sub2 (segPt (add2 p (smul2 ε w₁)) (add2 q (smul2 ε w₂)) t) p) (rot90 u) = ε := by
  have : dot2 (sub2 (segPt (add2 p (smul2 ε w₁)) (add2 q (smul2 ε w₂)) t) p) (rot90 u) =
   t * dot2 (sub2 q p) (rot90 u) + (1 - t) * ε * dot2 w₁ (rot90 u) + t * ε * dot2 w₂ (rot90 u) := by
   simp [segPt, sub2, add2, smul2, dot2]; ring
  rw [this, hqp0, hw₁, hw₂]; ring
 have hdot_neg : dot2 (sub2 (segPt (add2 p (smul2 (-ε) w₁)) (add2 q (smul2 (-ε) w₂)) s) p) (rot90 u) = -ε := by
  have : dot2 (sub2 (segPt (add2 p (smul2 (-ε) w₁)) (add2 q (smul2 (-ε) w₂)) s) p) (rot90 u) =
   s * dot2 (sub2 q p) (rot90 u) + (1 - s) * (-ε) * dot2 w₁ (rot90 u) + s * (-ε) * dot2 w₂ (rot90 u) := by
   simp [segPt, sub2, add2, smul2, dot2]; ring
  rw [this, hqp0, hw₁, hw₂]; ring
 rw [hEq] at hdot_neg
 linarith
lemma offset_consec_opposite_disjoint {p q r w₁ w₃ : Pt} {ε : ℝ} (hε : 0 < ε)
 (hpq : p ≠ q) (hqr : q ≠ r)
 (hmeet : SegMeetAt p q q r q)
 (hw₁ : dot2 w₁ (rot90 (unitDir p q)) = 1)
 (hw₃ : dot2 w₃ (rot90 (unitDir q r)) = 1)
 (hlen1 : 0 < norm2 (sub2 q p) + ε * (dot2 (miter (unitDir p q) (unitDir q r)) (unitDir p q) - dot2 w₁ (unitDir p q)))
 (hlen2 : 0 < norm2 (sub2 r q) + (-ε) * (dot2 w₃ (unitDir q r) - dot2 (miter (unitDir p q) (unitDir q r)) (unitDir q r))) :
 let w₂ := miter (unitDir p q) (unitDir q r)
 segClosed (add2 p (smul2 ε w₁)) (add2 q (smul2 ε w₂)) ∩
 segClosed (add2 q (smul2 (-ε) w₂)) (add2 r (smul2 (-ε) w₃)) = ∅ := by
 intro w₂
 set u₁ := unitDir p q
 set u₂ := unitDir q r
 have hu₁ : normSq2 u₁ = 1 := normSq2_unitDir hpq
 have hu₂ : normSq2 u₂ = 1 := normSq2_unitDir hqr
 have hsum_ne : add2 u₁ u₂ ≠ (0, 0) := unitDir_add_ne_zero_of_consec_meet hpq hqr hmeet
 have h1d : 0 < 1 + dot2 u₁ u₂ := one_add_dot2_pos_of_unit hu₁ hu₂ hsum_ne
 have hw₂_l : dot2 w₂ (rot90 u₁) = 1 := dot2_miter_left hu₁ hu₂ hsum_ne
 have hw₂_r : dot2 w₂ (rot90 u₂) = 1 := dot2_miter_right hu₁ hu₂ hsum_ne
 have hw₂_sum : dot2 w₂ (add2 u₁ u₂) = 0 := dot2_miter_sum u₁ u₂
 set a' := add2 p (smul2 ε w₁)
 set b' := add2 q (smul2 ε w₂)
 set c' := add2 q (smul2 (-ε) w₂)
 set d' := add2 r (smul2 (-ε) w₃)
 have hpar1 : sub2 b' a' = smul2 (norm2 (sub2 q p) + ε * (dot2 w₂ u₁ - dot2 w₁ u₁)) u₁ :=
  offset_seg_parallel hpq hw₁ hw₂_l
 have hpar2 : sub2 d' c' = smul2 (norm2 (sub2 r q) + (-ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)) u₂ :=
  offset_seg_parallel hqr hw₂_r hw₃
 set vsep := add2 u₁ u₂
 have hdu1 : dot2 u₁ vsep = 1 + dot2 u₁ u₂ := by
  have : dot2 u₁ vsep = normSq2 u₁ + dot2 u₁ u₂ := by simp [dot2, add2, normSq2, vsep]; ring
  rw [this, hu₁]
 have hdu2 : dot2 u₂ vsep = 1 + dot2 u₁ u₂ := by
  have : dot2 u₂ vsep = normSq2 u₂ + dot2 u₁ u₂ := by simp [dot2, add2, normSq2, vsep]; ring
  rw [this, hu₂]
 have hne : b' ≠ c' := by
  intro hEq
  have h1 : dot2 (sub2 b' q) (rot90 u₁) = ε := by
   have : dot2 (sub2 b' q) (rot90 u₁) = ε * dot2 w₂ (rot90 u₁) := by simp [b', sub2, add2, smul2, dot2]; ring
   rw [this, hw₂_l, mul_one]
  have h2 : dot2 (sub2 c' q) (rot90 u₁) = -ε := by
   have : dot2 (sub2 c' q) (rot90 u₁) = (-ε) * dot2 w₂ (rot90 u₁) := by simp [c', sub2, add2, smul2, dot2]; ring
   rw [this, hw₂_l]; ring
  rw [hEq] at h1; linarith
 refine segClosed_disjoint_of_halfspace a' b' c' d' q vsep ?_ ?_ hne
 · rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
   have hx : sub2 (segPt a' b' t) q = add2 (smul2 ε w₂) (smul2 (-(1 - t)) (sub2 b' a')) := by ext <;> simp [segPt, sub2, add2, smul2, b'] <;> ring
   have hdotx : dot2 (sub2 (segPt a' b' t) q) vsep =
    -(1 - t) * (norm2 (sub2 q p) + ε * (dot2 w₂ u₁ - dot2 w₁ u₁)) * (1 + dot2 u₁ u₂) := by
    rw [hx, hpar1]
    have : dot2 (add2 (smul2 ε w₂) (smul2 (-(1 - t)) (smul2 (norm2 (sub2 q p) + ε * (dot2 w₂ u₁ - dot2 w₁ u₁)) u₁))) vsep =
     ε * dot2 w₂ vsep + (-(1 - t)) * (norm2 (sub2 q p) + ε * (dot2 w₂ u₁ - dot2 w₁ u₁)) * dot2 u₁ vsep := by
     simp [dot2, add2, smul2]; ring
    rw [this, hw₂_sum, hdu1]; ring
   rw [hdotx]
   have hprod1 : 0 < (norm2 (sub2 q p) + ε * (dot2 w₂ u₁ - dot2 w₁ u₁)) * (1 + dot2 u₁ u₂) :=
    mul_pos hlen1 h1d
   constructor
   · have : -(1 - t) * (norm2 (sub2 q p) + ε * (dot2 w₂ u₁ - dot2 w₁ u₁)) * (1 + dot2 u₁ u₂) =
      -(1 - t) * ((norm2 (sub2 q p) + ε * (dot2 w₂ u₁ - dot2 w₁ u₁)) * (1 + dot2 u₁ u₂)) := by ring
     rw [this]; nlinarith
   · intro h0
     have ht1' : 1 - t = 0 := by nlinarith
     have : t = 1 := by linarith
     rw [this, segPt_one]
 · rintro y ⟨s, ⟨hs0, hs1⟩, rfl⟩
   have hy : sub2 (segPt c' d' s) q = add2 (smul2 (-ε) w₂) (smul2 s (sub2 d' c')) := by ext <;> simp [segPt, sub2, add2, smul2, c'] <;> ring
   have hdoty : dot2 (sub2 (segPt c' d' s) q) vsep =
    s * (norm2 (sub2 r q) + (-ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)) * (1 + dot2 u₁ u₂) := by
    rw [hy, hpar2]
    have : dot2 (add2 (smul2 (-ε) w₂) (smul2 s (smul2 (norm2 (sub2 r q) + (-ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)) u₂))) vsep =
     (-ε) * dot2 w₂ vsep + s * (norm2 (sub2 r q) + (-ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)) * dot2 u₂ vsep := by
     simp [dot2, add2, smul2]; ring
    rw [this, hw₂_sum, hdu2]; ring
   rw [hdoty]
   have hprod2 : 0 < (norm2 (sub2 r q) + (-ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)) * (1 + dot2 u₁ u₂) :=
    mul_pos hlen2 h1d
   constructor
   · have : s * (norm2 (sub2 r q) + (-ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)) * (1 + dot2 u₁ u₂) =
      s * ((norm2 (sub2 r q) + (-ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)) * (1 + dot2 u₁ u₂)) := by ring
     rw [this]; nlinarith
   · intro h0
     have hs0' : s = 0 := by nlinarith
     rw [hs0', segPt_zero]
structure PolyDrawing {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
 pos : V → Pt
 pos_inj : Function.Injective pos
 pts : G.Dart → List Pt
 pts_symm : ∀ d, pts d.symm = (pts d).reverse
 pts_len : ∀ d, 2 ≤ (pts d).length
 pts_head : ∀ d, (pts d).head (by have := pts_len d; intro h; simp [h] at this) = pos d.fst
 seg_ne : ∀ d (i : ℕ) (hi : i + 1 < (pts d).length),
  (pts d)[i] ≠ (pts d)[i + 1]
 consec_meet : ∀ d (i : ℕ) (hi : i + 2 < (pts d).length),
  SegMeetAt (pts d)[i] (pts d)[i + 1] (pts d)[i + 1] (pts d)[i + 2] (pts d)[i + 1]
 self_disj : ∀ d (i j : ℕ) (hi : i + 1 < (pts d).length) (hj : j + 1 < (pts d).length),
  i + 1 < j → segClosed (pts d)[i] (pts d)[i + 1] ∩ segClosed (pts d)[j] (pts d)[j + 1] = ∅
 avoids_verts : ∀ d (i : ℕ) (hi : i + 1 < (pts d).length) (v : V),
  (v ≠ d.fst ∧ v ≠ d.snd → pos v ∉ segClosed (pts d)[i] (pts d)[i + 1]) ∧
  (0 < i → pos d.fst ∉ segClosed (pts d)[i] (pts d)[i + 1]) ∧
  (i + 2 < (pts d).length → pos d.snd ∉ segClosed (pts d)[i] (pts d)[i + 1])
 inter_good : ∀ (d₁ d₂ : G.Dart), d₁.edge ≠ d₂.edge →
  ∀ (i : ℕ) (hi : i + 1 < (pts d₁).length) (j : ℕ) (hj : j + 1 < (pts d₂).length),
   (segClosed (pts d₁)[i] (pts d₁)[i + 1] ∩ segClosed (pts d₂)[j] (pts d₂)[j + 1] ⊆ Set.range pos) ∨
   SegCross (pts d₁)[i] (pts d₁)[i + 1] (pts d₂)[j] (pts d₂)[j + 1]
open Classical in
noncomputable def PolyDrawing.dartCrossCount {V : Type} [Fintype V] [DecidableEq V]
 {G : SimpleGraph V} (PD : PolyDrawing G) (d₁ d₂ : G.Dart) : ℕ :=
 (Finset.univ.filter fun p : Fin ((PD.pts d₁).length - 1) × Fin ((PD.pts d₂).length - 1) =>
  SegCross
   ((PD.pts d₁)[p.1.1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₁)[p.1.1 + 1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₂)[p.2.1]'(by have := PD.pts_len d₂; omega))
   ((PD.pts d₂)[p.2.1 + 1]'(by have := PD.pts_len d₂; omega))).card
open Classical in
noncomputable def PolyDrawing.totalDartCross {V : Type} [Fintype V] [DecidableEq V]
 {G : SimpleGraph V} (PD : PolyDrawing G) : ℕ :=
 ∑ d₁ : G.Dart, ∑ d₂ : G.Dart, if d₁.edge ≠ d₂.edge then PD.dartCrossCount d₁ d₂ else 0
structure SignedPolyDrawing {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
 extends PolyDrawing G where
 sign : V → Bool
 exit_dx_ne : ∀ d : G.Dart,
  ((pts d)[1]'(by have := pts_len d; omega)).1 ≠ (pos d.fst).1
 distinct_exit_slopes : ∀ (d₁ d₂ : G.Dart),
  d₁.fst = d₂.fst → d₁ ≠ d₂ →
  let p := pos d₁.fst
  let q₁ := (pts d₁)[1]'(by have := pts_len d₁; omega)
  let q₂ := (pts d₂)[1]'(by have := pts_len d₂; omega)
  ((p.1 < q₁.1) ↔ (p.1 < q₂.1)) →
  cross2 (sub2 q₁ p) (sub2 q₂ p) ≠ 0
 sign_compat : ∀ d : G.Dart,
  let su := decide ((pos d.fst).1 < ((pts d)[1]'(by have := pts_len d; omega)).1)
  let sv := decide ((pos d.snd).1 < ((pts d.symm)[1]'(by have := pts_len d.symm; omega)).1)
  xor (sign d.fst) su = !(xor (sign d.snd) sv)
 non_shared_disj_or_cross : ∀ (d₁ d₂ : G.Dart), d₁.edge ≠ d₂.edge →
  ∀ (i : ℕ) (hi : i + 1 < (pts d₁).length) (j : ℕ) (hj : j + 1 < (pts d₂).length),
   ¬ ((i = 0 ∧ j = 0 ∧ d₁.fst = d₂.fst) ∨
    (i = 0 ∧ j + 2 = (pts d₂).length ∧ d₁.fst = d₂.snd) ∨
    (i + 2 = (pts d₁).length ∧ j = 0 ∧ d₁.snd = d₂.fst) ∨
    (i + 2 = (pts d₁).length ∧ j + 2 = (pts d₂).length ∧ d₁.snd = d₂.snd)) →
   (segClosed (pts d₁)[i] (pts d₁)[i + 1] ∩ segClosed (pts d₂)[j] (pts d₂)[j + 1] = ∅) ∨
   SegCross (pts d₁)[i] (pts d₁)[i + 1] (pts d₂)[j] (pts d₂)[j + 1]
open Classical in
noncomputable def SignedPolyDrawing.rightDeg {V : Type} [Fintype V] [DecidableEq V]
 {G : SimpleGraph V} (SD : SignedPolyDrawing G) (v : V) : ℕ :=
 (Finset.univ.filter fun d : G.Dart =>
  d.fst = v ∧ (SD.pos v).1 < ((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1).card
open Classical in
noncomputable def SignedPolyDrawing.leftDeg {V : Type} [Fintype V] [DecidableEq V]
 {G : SimpleGraph V} (SD : SignedPolyDrawing G) (v : V) : ℕ :=
 (Finset.univ.filter fun d : G.Dart =>
  d.fst = v ∧ ((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1 < (SD.pos v).1).card
def SignedPolyDrawing.IsBalanced {V : Type} [Fintype V] [DecidableEq V]
 {G : SimpleGraph V} (k : ℕ) (SD : SignedPolyDrawing G) : Prop :=
 ∀ v : V,
  (SD.leftDeg v = k / 2 ∧ SD.rightDeg v = (k + 1) / 2) ∨
  (SD.leftDeg v = (k + 1) / 2 ∧ SD.rightDeg v = k / 2)
lemma q0_no_dart (d : (hypercube 0).Dart) : False := by
 have h := d.adj
 simp only [hypercube, SimpleGraph.fromRel_adj] at h
 exact h.1 (by ext i; exact Fin.elim0 i)
noncomputable def q0SignedPoly : SignedPolyDrawing (hypercube 0) where
 pos := fun _ => (0, 0)
 pos_inj := fun x y _ => by ext i; exact Fin.elim0 i
 pts := fun d => (q0_no_dart d).elim
 pts_symm := fun d => (q0_no_dart d).elim
 pts_len := fun d => (q0_no_dart d).elim
 pts_head := fun d => (q0_no_dart d).elim
 seg_ne := fun d => (q0_no_dart d).elim
 consec_meet := fun d => (q0_no_dart d).elim
 self_disj := fun d => (q0_no_dart d).elim
 avoids_verts := fun d => (q0_no_dart d).elim
 inter_good := fun d => (q0_no_dart d).elim
 sign := fun _ => true
 exit_dx_ne := fun d => (q0_no_dart d).elim
 distinct_exit_slopes := fun d => (q0_no_dart d).elim
 sign_compat := fun d => (q0_no_dart d).elim
 non_shared_disj_or_cross := fun d => (q0_no_dart d).elim
lemma q0SignedPoly_cross : q0SignedPoly.toPolyDrawing.totalDartCross = 0 := by
 unfold PolyDrawing.totalDartCross
 exact Finset.sum_eq_zero fun d _ => (q0_no_dart d).elim
open Classical in
lemma q0SignedPoly_balanced : q0SignedPoly.IsBalanced 0 := by
 intro v
 left
 unfold SignedPolyDrawing.leftDeg SignedPolyDrawing.rightDeg
 refine ⟨?_, ?_⟩
 · change (Finset.univ.filter _).card = 0
   rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
   exact fun d _ _ => q0_no_dart d
 · change (Finset.univ.filter _).card = 0
   rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
   exact fun d _ _ => q0_no_dart d
def boxK2 {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
 Adj p q := (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
 symm := ⟨by
  rintro p q (⟨hb, hadj⟩ | ⟨hv, hne⟩)
  · exact Or.inl ⟨hb.symm, G.symm.symm _ _ hadj⟩
  · exact Or.inr ⟨hv.symm, hne.symm⟩⟩
 loopless := ⟨by
  rintro p (⟨_, hadj⟩ | ⟨_, hne⟩)
  · exact G.loopless.irrefl _ hadj
  · exact hne rfl⟩
lemma card_filter_snoc (d : ℕ) (x y : Fin (d + 1) → Bool) :
 (Finset.univ.filter fun i : Fin (d + 1) => x i ≠ y i).card =
 (Finset.univ.filter fun i : Fin d => x i.castSucc ≠ y i.castSucc).card +
  if x (Fin.last d) ≠ y (Fin.last d) then 1 else 0 := by
 simp only [Finset.card_filter, Fin.sum_univ_castSucc]
def hypercubeSuccIso (d : ℕ) : hypercube (d + 1) ≃g boxK2 (hypercube d) where
 toFun x := (fun i => x i.castSucc, x (Fin.last d))
 invFun p := Fin.snoc p.1 p.2
 left_inv x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.snoc]
  · simp [Fin.snoc]
 right_inv p := by
  ext
  · simp [Fin.snoc]
  · simp [Fin.snoc]
 map_rel_iff' := by
  intro x y
  simp only [hypercube, boxK2, SimpleGraph.fromRel_adj, Equiv.coe_fn_mk]
  have hcard := card_filter_snoc d x y
  have hcard_sym : (Finset.univ.filter fun i : Fin (d + 1) => y i ≠ x i).card =
   (Finset.univ.filter fun i : Fin (d + 1) => x i ≠ y i).card := by
   congr 1; ext i; simp [ne_comm]
  have hcard_sym' : (Finset.univ.filter fun i : Fin d => y i.castSucc ≠ x i.castSucc).card =
   (Finset.univ.filter fun i : Fin d => x i.castSucc ≠ y i.castSucc).card := by
   congr 1; ext i; simp [ne_comm]
  rw [hcard_sym, hcard_sym', or_self, or_self]
  by_cases hlast : x (Fin.last d) = y (Fin.last d)
  · simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hcard
    simp only [hlast, ne_eq, not_true_eq_false, and_false, or_false, true_and]
    constructor
    · rintro ⟨hne, hc⟩
      refine ⟨fun hEq => hne (by ext j; exact congrFun hEq j.castSucc), ?_⟩
      rw [hcard]; exact hc
    · rintro ⟨hne, hc⟩
      refine ⟨fun hEq => hne ?_, ?_⟩
      · ext i
        refine Fin.lastCases hlast (fun j => congrFun hEq j) i
      · rw [← hcard]; exact hc
  · simp only [hlast, ne_eq, not_false_eq_true, ↓reduceIte] at hcard
    simp only [hlast, ne_eq, not_false_eq_true, false_and, and_true, false_or]
    constructor
    · intro hprefix
      refine ⟨fun hEq => hlast (congrFun hEq (Fin.last d)), ?_⟩
      have h0 : (Finset.univ.filter fun i : Fin d => x i.castSucc ≠ y i.castSucc).card = 0 := by
       rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
       intro j _ hj; exact hj (congrFun hprefix j)
      rw [hcard, h0]
    · rintro ⟨_, hc⟩
      have h0 : (Finset.univ.filter fun i : Fin d => x i.castSucc ≠ y i.castSucc).card = 0 := by
       have hc' : (Finset.univ.filter fun i : Fin d => x i.castSucc ≠ y i.castSucc).card + 1 = 1 :=
        hcard.symm.trans hc
       omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      ext j
      by_contra hne
      exact h0 (Finset.mem_univ j) hne
def mapIsoDart {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
 (e : G ≃g H) (d : G.Dart) : H.Dart :=
 ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
lemma mapIsoDart_edge_ne {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
 (e : G ≃g H) {d₁ d₂ : G.Dart} (h : d₁.edge ≠ d₂.edge) :
 (mapIsoDart e d₁).edge ≠ (mapIsoDart e d₂).edge := by
 intro heq
 apply h
 simp only [SimpleGraph.Dart.edge, mapIsoDart, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
  Prod.swap_prod_mk] at heq ⊢
 rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
 · exact Or.inl ⟨e.injective h1, e.injective h2⟩
 · exact Or.inr ⟨e.injective h1, e.injective h2⟩
def mapIsoDartEquiv {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
 (e : G ≃g H) : G.Dart ≃ H.Dart where
 toFun := mapIsoDart e
 invFun := mapIsoDart e.symm
 left_inv d := by cases d; simp [mapIsoDart]
 right_inv d := by cases d; simp [mapIsoDart]
noncomputable def SignedPolyDrawing.mapIso
 {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
 {G : SimpleGraph V} {H : SimpleGraph W}
 (e : G ≃g H) (SD : SignedPolyDrawing H) : SignedPolyDrawing G where
 pos v := SD.pos (e v)
 pos_inj _ _ h := e.injective (SD.pos_inj h)
 pts d := SD.pts (mapIsoDart e d)
 pts_symm d := SD.pts_symm (mapIsoDart e d)
 pts_len d := SD.pts_len (mapIsoDart e d)
 pts_head d := SD.pts_head (mapIsoDart e d)
 seg_ne d i hi := SD.seg_ne (mapIsoDart e d) i hi
 consec_meet d i hi := SD.consec_meet (mapIsoDart e d) i hi
 self_disj d i j hi hj hij := SD.self_disj (mapIsoDart e d) i j hi hj hij
 avoids_verts d i hi v := by
  have h := SD.avoids_verts (mapIsoDart e d) i hi (e v)
  refine ⟨fun ⟨h1, h2⟩ => h.1 ⟨fun heq => h1 (e.injective heq), fun heq => h2 (e.injective heq)⟩,
   h.2.1, h.2.2⟩
 inter_good d₁ d₂ hne i hi j hj := by
  have h := SD.inter_good (mapIsoDart e d₁) (mapIsoDart e d₂) (mapIsoDart_edge_ne e hne) i hi j hj
  rcases h with hsub | hcr
  · left
    intro p hp
    obtain ⟨w, rfl⟩ := hsub hp
    exact ⟨e.symm w, by simp⟩
  · exact Or.inr hcr
 sign v := SD.sign (e v)
 exit_dx_ne d := SD.exit_dx_ne (mapIsoDart e d)
 distinct_exit_slopes d₁ d₂ hfst hne hside :=
  SD.distinct_exit_slopes (mapIsoDart e d₁) (mapIsoDart e d₂)
   (congrArg e hfst)
   (fun heq => hne ((mapIsoDartEquiv e).injective heq))
   hside
 sign_compat d := SD.sign_compat (mapIsoDart e d)
 non_shared_disj_or_cross d₁ d₂ hne i hi j hj hnot := by
  refine SD.non_shared_disj_or_cross (mapIsoDart e d₁) (mapIsoDart e d₂)
   (mapIsoDart_edge_ne e hne) i hi j hj ?_
  intro hsh
  apply hnot
  simp only [mapIsoDart] at hsh
  rcases hsh with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, e.injective h3⟩
  · exact Or.inr (Or.inl ⟨h1, h2, e.injective h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, e.injective h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, e.injective h3⟩))
open Classical in
lemma SignedPolyDrawing.mapIso_totalDartCross
 {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
 {G : SimpleGraph V} {H : SimpleGraph W}
 (e : G ≃g H) (SD : SignedPolyDrawing H) :
 (SD.mapIso e).toPolyDrawing.totalDartCross = SD.toPolyDrawing.totalDartCross := by
 unfold PolyDrawing.totalDartCross
 refine Fintype.sum_equiv (mapIsoDartEquiv e) _ _ fun d₁ => ?_
 refine Fintype.sum_equiv (mapIsoDartEquiv e) _ _ fun d₂ => ?_
 have hiff : d₁.edge ≠ d₂.edge ↔ (mapIsoDart e d₁).edge ≠ (mapIsoDart e d₂).edge := by
  constructor
  · exact mapIsoDart_edge_ne e
  · intro h heq
    exfalso
    have h' := mapIsoDart_edge_ne e.symm h
    have h1 : mapIsoDart e.symm (mapIsoDart e d₁) = d₁ := (mapIsoDartEquiv e).left_inv d₁
    have h2 : mapIsoDart e.symm (mapIsoDart e d₂) = d₂ := (mapIsoDartEquiv e).left_inv d₂
    rw [h1, h2] at h'
    exact h' heq
 change (if d₁.edge ≠ d₂.edge then (SD.mapIso e).toPolyDrawing.dartCrossCount d₁ d₂ else 0) =
  if (mapIsoDart e d₁).edge ≠ (mapIsoDart e d₂).edge then
   SD.toPolyDrawing.dartCrossCount (mapIsoDart e d₁) (mapIsoDart e d₂) else 0
 by_cases h1 : d₁.edge ≠ d₂.edge
 · rw [if_pos h1, if_pos (hiff.mp h1)]; rfl
 · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
open Classical in
lemma SignedPolyDrawing.mapIso_balanced
 {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
 {G : SimpleGraph V} {H : SimpleGraph W}
 (e : G ≃g H) (SD : SignedPolyDrawing H) (k : ℕ) (hbal : SD.IsBalanced k) :
 (SD.mapIso e).IsBalanced k := by
 intro v
 have hL : (SD.mapIso e).leftDeg v = SD.leftDeg (e v) := by
  unfold SignedPolyDrawing.leftDeg
  refine Finset.card_bij (fun d _ => mapIsoDart e d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨congrArg e hd.1, hd.2⟩
  · intro d₁ _ d₂ _ heq
    exact (mapIsoDartEquiv e).injective heq
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ⟨(mapIsoDartEquiv e).symm d, ?_, (mapIsoDartEquiv e).apply_symm_apply d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapIsoDartEquiv, Equiv.coe_fn_symm_mk]
    refine ⟨?_, ?_⟩
    · change e.symm d.fst = v; rw [hd.1]; exact e.symm_apply_apply v
    · have hEq : mapIsoDart e (mapIsoDart e.symm d) = d := (mapIsoDartEquiv e).apply_symm_apply d
      change ((SD.pts (mapIsoDart e (mapIsoDart e.symm d)))[1]'(by
       have := SD.pts_len (mapIsoDart e (mapIsoDart e.symm d)); omega)).1 < (SD.pos (e v)).1
      simpa [hEq] using hd.2
 have hR : (SD.mapIso e).rightDeg v = SD.rightDeg (e v) := by
  unfold SignedPolyDrawing.rightDeg
  refine Finset.card_bij (fun d _ => mapIsoDart e d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact ⟨congrArg e hd.1, hd.2⟩
  · intro d₁ _ d₂ _ heq
    exact (mapIsoDartEquiv e).injective heq
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ⟨(mapIsoDartEquiv e).symm d, ?_, (mapIsoDartEquiv e).apply_symm_apply d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapIsoDartEquiv, Equiv.coe_fn_symm_mk]
    refine ⟨?_, ?_⟩
    · change e.symm d.fst = v; rw [hd.1]; exact e.symm_apply_apply v
    · have hEq : mapIsoDart e (mapIsoDart e.symm d) = d := (mapIsoDartEquiv e).apply_symm_apply d
      change (SD.pos (e v)).1 < ((SD.pts (mapIsoDart e (mapIsoDart e.symm d)))[1]'(by
       have := SD.pts_len (mapIsoDart e (mapIsoDart e.symm d)); omega)).1
      simpa [hEq] using hd.2
 rw [hL, hR]
 exact hbal (e v)
def localCost (k : ℕ) : ℕ :=
 Nat.choose (k / 2) 2 + Nat.choose ((k + 1) / 2) 2
def madejBound : ℕ → ℕ
 | 0 => 0
 | d + 1 => 4 * madejBound d + 2 ^ d * localCost d
def q7Bound : ℕ → ℕ
 | 0 => 1744
 | k + 1 => 4 * q7Bound k + 2 ^ (7 + k) * localCost (7 + k)
lemma localCost_int (k : ℕ) (hk : 1 ≤ k) :
 (4 : ℤ) * (localCost k : ℤ) = ((k : ℤ) - 1) ^ 2 - (if k % 2 = 0 then 1 else 0) := by
 have hmod : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
 rcases hmod with h0 | h1
 · have hdiv1 : (k + 1) / 2 = k / 2 := by omega
   simp only [localCost, hdiv1, h0, ↓reduceIte]
   set m := k / 2
   have hkm : k = 2 * m := by omega
   have hm : 1 ≤ m := by omega
   have hch : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ m * (m - 1) := by
     cases m with
     | zero => omega
     | succ m' =>
      simp only [Nat.add_sub_cancel]
      rw [mul_comm]; exact (Nat.even_mul_succ_self m').two_dvd
    exact Nat.mul_div_cancel' hdvd
   have h4 : (4 : ℤ) * ((Nat.choose m 2 + Nat.choose m 2 : ℕ) : ℤ) =
    (4 : ℤ) * ((m : ℤ) * ((m : ℤ) - 1)) := by
    have : 4 * (Nat.choose m 2 + Nat.choose m 2) = 4 * (m * (m - 1)) := by omega
    have hcast := congrArg (Nat.cast (R := ℤ)) this
    push_cast [Nat.cast_sub hm] at hcast ⊢
    linarith
   rw [h4, hkm]
   push_cast
   ring
 · have hdiv1 : (k + 1) / 2 = k / 2 + 1 := by omega
   simp only [localCost, hdiv1, h1, one_ne_zero, ↓reduceIte, sub_zero]
   set m := k / 2
   have hkm : k = 2 * m + 1 := by omega
   have hch1 : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    cases m with
    | zero => simp
    | succ m' =>
     simp only [Nat.add_sub_cancel]
     exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self m').two_dvd)
   have hch2 : 2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
    rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)
   have hnat : 4 * (Nat.choose m 2 + Nat.choose (m + 1) 2) = 4 * m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · rw [hm0]; simp
    · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hsub : m * (m - 1) + (m + 1) * m = 2 * m ^ 2 := by rw [hm']; simp only [Nat.add_sub_cancel]; ring
      omega
   have hcast := congrArg (Nat.cast (R := ℤ)) hnat
   push_cast at hcast ⊢
   rw [hcast, hkm]
   push_cast
   ring
lemma madejBound_le_small (d : ℕ) (hd : d < 7) :
 (madejBound d : ℝ) ≤ 5 / 32 * 4 ^ d := by
 interval_cases d <;> norm_num [madejBound, localCost, Nat.choose]
lemma neg_two_pow_eq (n : ℕ) :
 (-2 : ℤ) ^ n = (if n % 2 = 0 then (1 : ℤ) else -1) * (2 : ℤ) ^ n := by
 induction n with
 | zero => simp
 | succ n ih =>
  rw [pow_succ, pow_succ, ih]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have h1' : (n + 1) % 2 = 1 := by omega
    simp [h0, h1']
  · have h0' : (n + 1) % 2 = 0 := by omega
    simp [h1, h0']
lemma q7Bound_exact (k : ℕ) :
 (3072 : ℤ) * (q7Bound k : ℤ) +
  64 * (6 * ((7 + k : ℤ) ^ 2) + 9) * (2 : ℤ) ^ (7 + k) -
  64 * (-2 : ℤ) ^ (7 + k) =
 479 * (4 : ℤ) ^ (7 + k) := by
 induction k with
 | zero =>
  norm_num [q7Bound]
 | succ k ih =>
  have hlc := localCost_int (7 + k) (by omega)
  have hlc' : (3072 : ℤ) * (localCost (7 + k) : ℤ) =
   768 * (((7 + k : ℤ) - 1) ^ 2 - (if (7 + k) % 2 = 0 then 1 else 0)) := by
   have : (3072 : ℤ) * (localCost (7 + k) : ℤ) = 768 * ((4 : ℤ) * (localCost (7 + k) : ℤ)) := by ring
   rw [this, hlc]; push_cast; ring
  have hstep : (q7Bound (k + 1) : ℤ) =
   4 * (q7Bound k : ℤ) + (2 : ℤ) ^ (7 + k) * (localCost (7 + k) : ℤ) := by
   simp [q7Bound]
  have hpow2 : (2 : ℤ) ^ (7 + (k + 1)) = 2 * (2 : ℤ) ^ (7 + k) := by rw [show 7 + (k + 1) = (7 + k) + 1 by omega, pow_succ]; ring
  have hpowm2 : (-2 : ℤ) ^ (7 + (k + 1)) = (-2) * (-2 : ℤ) ^ (7 + k) := by rw [show 7 + (k + 1) = (7 + k) + 1 by omega, pow_succ]; ring
  have hpow4 : (4 : ℤ) ^ (7 + (k + 1)) = 4 * (4 : ℤ) ^ (7 + k) := by rw [show 7 + (k + 1) = (7 + k) + 1 by omega, pow_succ]; ring
  have hm2 := neg_two_pow_eq (7 + k)
  rw [hstep, hpow2, hpowm2, hpow4]
  have hmul : (3072 : ℤ) * (4 * (q7Bound k : ℤ) + (2 : ℤ) ^ (7 + k) * (localCost (7 + k) : ℤ)) =
   4 * ((3072 : ℤ) * (q7Bound k : ℤ)) + (2 : ℤ) ^ (7 + k) * ((3072 : ℤ) * (localCost (7 + k) : ℤ)) := by
   ring
  rw [hmul, hlc']
  push_cast
  rcases Nat.mod_two_eq_zero_or_one (7 + k) with h0 | h1
  · simp only [h0, ↓reduceIte] at hm2 ⊢
    linear_combination 4 * ih + 384 * hm2
  · simp only [h1, one_ne_zero, ↓reduceIte] at hm2 ⊢
    linear_combination 4 * ih + 384 * hm2
lemma q7Bound_le (k : ℕ) :
 (q7Bound k : ℝ) ≤ 5 / 32 * 4 ^ (7 + k) := by
 have hex := q7Bound_exact k
 have hm2 : (-2 : ℤ) ^ (7 + k) ≤ (2 : ℤ) ^ (7 + k) := by
  rw [neg_two_pow_eq]
  split_ifs <;> nlinarith [pow_nonneg (show (0 : ℤ) ≤ 2 by omega) (7 + k)]
 have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ (7 + k) := pow_nonneg (by omega) _
 have hpos4 : (0 : ℤ) ≤ (4 : ℤ) ^ (7 + k) := pow_nonneg (by omega) _
 have h3072 : (3072 : ℤ) * (q7Bound k : ℤ) ≤ 479 * (4 : ℤ) ^ (7 + k) := by
  have htail : (0 : ℤ) ≤ 64 * (6 * ((7 + k : ℤ) ^ 2) + 9) * (2 : ℤ) ^ (7 + k) - 64 * (-2 : ℤ) ^ (7 + k) := by nlinarith
  linarith
 have hreal : (3072 : ℝ) * (q7Bound k : ℝ) ≤ 479 * (4 : ℝ) ^ (7 + k) := by exact_mod_cast h3072
 have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ (7 + k) := by positivity
 linarith
open Set
lemma exists_pos_forall {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
 (hdown : ∀ i r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → P i r₂ → P i r₁)
 (hex : ∀ i, ∃ r > 0, P i r) :
 ∃ r > 0, ∀ i, P i r := by
 suffices ∀ s : Finset ι, ∃ r > 0, ∀ i ∈ s, P i r by
  obtain ⟨r, hr, h⟩ := this Finset.univ
  exact ⟨r, hr, fun i => h i (Finset.mem_univ i)⟩
 intro s
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨1, one_pos, by simp⟩
 | @insert a s _ ih =>
  obtain ⟨r₁, hr₁, h₁⟩ := hex a
  obtain ⟨r₂, hr₂, h₂⟩ := ih
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun i hi => ?_⟩
  rcases Finset.mem_insert.mp hi with rfl | his
  · exact hdown i _ _ (lt_min hr₁ hr₂) (min_le_left _ _) h₁
  · exact hdown i _ _ (lt_min hr₁ hr₂) (min_le_right _ _) (h₂ i his)
lemma nearPt_weaken {δ₁ δ₂ : ℝ} {p q : Pt} (h : δ₁ ≤ δ₂) (hp : nearPt δ₁ p q) :
 nearPt δ₂ p q :=
 ⟨hp.1.trans h, hp.2.trans h⟩
lemma nearPt_add2_smul2 (p w : Pt) {ε δ : ℝ} (hε : 0 ≤ ε)
 (h1 : ε * |w.1| ≤ δ) (h2 : ε * |w.2| ≤ δ) :
 nearPt δ p (add2 p (smul2 ε w)) := by
 constructor
 · have : p.1 - (add2 p (smul2 ε w)).1 = -(ε * w.1) := by simp [add2, smul2]
   rw [this, abs_neg, abs_mul, abs_of_nonneg hε]; exact h1
 · have : p.2 - (add2 p (smul2 ε w)).2 = -(ε * w.2) := by simp [add2, smul2]
   rw [this, abs_neg, abs_mul, abs_of_nonneg hε]; exact h2
lemma miter_self {u : Pt} (hu : normSq2 u = 1) : miter u u = rot90 u := by
 have hd : dot2 u u = 1 := by simpa [dot2, normSq2, sq] using hu
 unfold miter
 rw [hd]
 ext <;> simp [smul2, add2] <;> ring
lemma segMeetAt_symm_left {a b c d p : Pt} (h : SegMeetAt a b c d p) :
 SegMeetAt b a c d p := by
 unfold SegMeetAt at h ⊢
 rw [segClosed_symm a b]
 exact h
lemma segMeetAt_symm_right {a b c d p : Pt} (h : SegMeetAt a b c d p) :
 SegMeetAt a b d c p := by
 unfold SegMeetAt at h ⊢
 rw [segClosed_symm c d]
 exact h
lemma segMeetAt_of_dir {a q c u₁ u₂ : Pt} {L₁ L₂ : ℝ}
 (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
 (hu₁ : normSq2 u₁ = 1) (hu₂ : normSq2 u₂ = 1)
 (hsum : add2 u₁ u₂ ≠ (0, 0))
 (ha : sub2 q a = smul2 L₁ u₁)
 (hc : sub2 c q = smul2 L₂ u₂) :
 SegMeetAt a q q c q := by
 apply segMeetAt_symm_left
 have ha' : sub2 a q = smul2 (-L₁) u₁ := by
  ext
  · have := congrArg Prod.fst ha; simp [sub2, smul2] at this ⊢; linarith
  · have := congrArg Prod.snd ha; simp [sub2, smul2] at this ⊢; linarith
 by_cases hcr : cross2 u₁ u₂ = 0
 · apply segMeetAt_of_opposite_ray
   have h1d : 0 < 1 + dot2 u₁ u₂ := one_add_dot2_pos_of_unit hu₁ hu₂ hsum
   have hlag : dot2 u₁ u₂ ^ 2 + cross2 u₁ u₂ ^ 2 = normSq2 u₁ * normSq2 u₂ := by simp [dot2, cross2, normSq2]; ring
   rw [hu₁, hu₂, hcr] at hlag
   have hd1 : dot2 u₁ u₂ = 1 := by nlinarith
   have hdot : dot2 (sub2 a q) (sub2 c q) = -(L₁ * L₂) * dot2 u₁ u₂ := by rw [ha', hc]; simp [dot2, smul2]; ring
   rw [hdot, hd1]; nlinarith
 · apply segMeetAt_of_noncollinear
   have hcr' : cross2 (sub2 a q) (sub2 c q) = -(L₁ * L₂) * cross2 u₁ u₂ := by rw [ha', hc]; simp [cross2, smul2]; ring
   rw [hcr']
   exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (mul_pos hL₁ hL₂))) hcr
lemma segPt_segPt (a b : Pt) (r s u : ℝ) :
 segPt (segPt a b r) (segPt a b s) u = segPt a b ((1 - u) * r + u * s) := by
 ext <;> simp [segPt] <;> ring
lemma segClosed_subseg_subset (a b : Pt) {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
 segClosed (segPt a b r) (segPt a b s) ⊆ segClosed a b := by
 rintro p ⟨u, ⟨hu0, hu1⟩, rfl⟩
 rw [segPt_segPt]
 exact ⟨(1 - u) * r + u * s, ⟨by nlinarith, by nlinarith⟩, rfl⟩
lemma segPt_inj_of_ne {a b : Pt} (hab : a ≠ b) {t₁ t₂ : ℝ} (h : segPt a b t₁ = segPt a b t₂) :
 t₁ = t₂ := by
 by_contra hne
 apply hab
 ext
 · have hx := congrArg Prod.fst h; simp [segPt] at hx
   have : (t₁ - t₂) * (b.1 - a.1) = 0 := by linarith
   have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
   linarith
 · have hy := congrArg Prod.snd h; simp [segPt] at hy
   have : (t₁ - t₂) * (b.2 - a.2) = 0 := by linarith
   have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
   linarith
lemma segClosed_subseg_disj {a b : Pt} (hab : a ≠ b) {r₁ s₁ r₂ s₂ : ℝ}
 (hr₁ : r₁ ≤ s₁) (hsr : s₁ < r₂) (hr₂ : r₂ ≤ s₂) :
 segClosed (segPt a b r₁) (segPt a b s₁) ∩ segClosed (segPt a b r₂) (segPt a b s₂) = ∅ := by
 ext p
 simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩ ⟨v, ⟨hv0, hv1⟩, hEq⟩
 rw [segPt_segPt, segPt_segPt] at hEq
 have ht := segPt_inj_of_ne hab hEq
 nlinarith
lemma segMeetAt_subseg_consec {a b : Pt} (hab : a ≠ b) {r s w : ℝ}
 (hrs : r ≤ s) (hsw : s ≤ w) :
 SegMeetAt (segPt a b r) (segPt a b s) (segPt a b s) (segPt a b w) (segPt a b s) := by
 rintro p ⟨⟨u, ⟨hu0, hu1⟩, rfl⟩, ⟨v, ⟨hv0, hv1⟩, hEq⟩⟩
 simp only [mem_singleton_iff]
 rw [segPt_segPt, segPt_segPt] at hEq
 rw [segPt_segPt]
 have ht := segPt_inj_of_ne hab hEq
 have hle1 : (1 - u) * r + u * s ≤ s := by nlinarith
 have hge2 : s ≤ (1 - v) * s + v * w := by nlinarith
 have heq : (1 - u) * r + u * s = s := by linarith
 rw [heq]
lemma orient2_subseg_left (a b c : Pt) (r s : ℝ) :
 orient2 (segPt a b r) (segPt a b s) c = (s - r) * orient2 a b c := by
 simp only [orient2, cross2, segPt]
 ring
lemma unitDir_subseg {a b : Pt} (hab : a ≠ b) {r s : ℝ} (hrs : r < s) :
 unitDir (segPt a b r) (segPt a b s) = unitDir a b := by
 have hsub : sub2 (segPt a b s) (segPt a b r) = smul2 (s - r) (sub2 b a) := by ext <;> simp [sub2, segPt, smul2] <;> ring
 have hsr : 0 < s - r := sub_pos.mpr hrs
 have hns : normSq2 (sub2 (segPt a b s) (segPt a b r)) = (s - r) ^ 2 * normSq2 (sub2 b a) := by rw [hsub]; simp [normSq2, smul2]; ring
 have hn : norm2 (sub2 (segPt a b s) (segPt a b r)) = (s - r) * norm2 (sub2 b a) := by
  unfold norm2
  rw [hns, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hsr)]
 have hne1 : s - r ≠ 0 := ne_of_gt hsr
 have hne2 : norm2 (sub2 b a) ≠ 0 := ne_of_gt (norm2_pos (sub2_ne_zero hab))
 unfold unitDir
 rw [hn, hsub]
 ext <;> simp [smul2] <;> field_simp
lemma segCross_subseg_exists {a b c d : Pt} (h : SegCross a b c d) :
 ∃ t₀ > 0, t₀ < 1 / 3 ∧ ∀ t, 0 < t → t ≤ t₀ →
  SegCross (segPt a b t) b c d ∧
  SegCross a (segPt a b (1 - t)) c d ∧
  SegCross (segPt a b t) (segPt a b (1 - t)) c d ∧
  segClosed a (segPt a b t) ∩ segClosed c d = ∅ ∧
  segClosed (segPt a b (1 - t)) b ∩ segClosed c d = ∅ := by
 have hcd_a : orient2 c d a ≠ 0 := fun hz => by unfold SegCross at h; simp [hz] at h
 have hcd_b : orient2 c d b ≠ 0 := fun hz => by unfold SegCross at h; simp [hz] at h
 have hdiff : orient2 c d b - orient2 c d a ≠ 0 := by
  intro heq
  have hEq : orient2 c d b = orient2 c d a := by linarith
  have := h.2; rw [hEq] at this
  nlinarith [sq_nonneg (orient2 c d a)]
 set M := |orient2 c d b - orient2 c d a|
 have hM : 0 < M := abs_pos.mpr hdiff
 set t₀ := min (1 / 4) (min (|orient2 c d a| / (2 * M)) (|orient2 c d b| / (2 * M)))
 have ht₀_pos : 0 < t₀ :=
  lt_min (by norm_num) (lt_min (div_pos (abs_pos.mpr hcd_a) (by linarith))
   (div_pos (abs_pos.mpr hcd_b) (by linarith)))
 have ht₀_lt : t₀ < 1 / 3 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 refine ⟨t₀, ht₀_pos, ht₀_lt, fun t ht htle => ?_⟩
 have ht_lt1 : t < 1 / 3 := lt_of_le_of_lt htle ht₀_lt
 have h1t_pos : 0 < 1 - t := by linarith
 have h12t_pos : 0 < 1 - 2 * t := by linarith
 have hta : t * M ≤ |orient2 c d a| / 2 := by
  have hle : t ≤ |orient2 c d a| / (2 * M) :=
   htle.trans ((min_le_right _ _).trans (min_le_left _ _))
  calc t * M ≤ (|orient2 c d a| / (2 * M)) * M := by nlinarith
   _ = |orient2 c d a| / 2 := by field_simp
 have htb : t * M ≤ |orient2 c d b| / 2 := by
  have hle : t ≤ |orient2 c d b| / (2 * M) :=
   htle.trans ((min_le_right _ _).trans (min_le_right _ _))
  calc t * M ≤ (|orient2 c d b| / (2 * M)) * M := by nlinarith
   _ = |orient2 c d b| / 2 := by field_simp
 have ha_eq : orient2 c d (segPt a b t) - orient2 c d a = t * (orient2 c d b - orient2 c d a) := by rw [orient2_segPt_right]; ring
 have hb_eq : orient2 c d (segPt a b (1 - t)) - orient2 c d b =
  -t * (orient2 c d b - orient2 c d a) := by
  rw [orient2_segPt_right]; ring
 have ha_same : 0 < orient2 c d a * orient2 c d (segPt a b t) := by
  have habs : |orient2 c d (segPt a b t) - orient2 c d a| ≤ |orient2 c d a| / 2 := by rw [ha_eq, abs_mul, abs_of_pos ht]; exact hta
  rcases lt_or_gt_of_ne hcd_a with hneg | hpos
  · rw [abs_of_neg hneg] at habs
    have : orient2 c d (segPt a b t) < 0 := by linarith [(abs_le.mp habs).2]
    exact mul_pos_of_neg_of_neg hneg this
  · rw [abs_of_pos hpos] at habs
    have : 0 < orient2 c d (segPt a b t) := by linarith [(abs_le.mp habs).1]
    exact mul_pos hpos this
 have hb_same : 0 < orient2 c d b * orient2 c d (segPt a b (1 - t)) := by
  have habs : |orient2 c d (segPt a b (1 - t)) - orient2 c d b| ≤ |orient2 c d b| / 2 := by rw [hb_eq, abs_mul, abs_neg, abs_of_pos ht]; exact htb
  rcases lt_or_gt_of_ne hcd_b with hneg | hpos
  · rw [abs_of_neg hneg] at habs
    have : orient2 c d (segPt a b (1 - t)) < 0 := by linarith [(abs_le.mp habs).2]
    exact mul_pos_of_neg_of_neg hneg this
  · rw [abs_of_pos hpos] at habs
    have : 0 < orient2 c d (segPt a b (1 - t)) := by linarith [(abs_le.mp habs).1]
    exact mul_pos hpos this
 have ha_opp : orient2 c d (segPt a b t) * orient2 c d b < 0 := by
  have hmul : (orient2 c d a * orient2 c d (segPt a b t)) * (orient2 c d a * orient2 c d b) < 0 :=
   mul_neg_of_pos_of_neg ha_same h.2
  have hsq : 0 < orient2 c d a ^ 2 := sq_pos_of_ne_zero hcd_a
  have hEq : (orient2 c d a * orient2 c d (segPt a b t)) * (orient2 c d a * orient2 c d b) =
   orient2 c d a ^ 2 * (orient2 c d (segPt a b t) * orient2 c d b) := by ring
  rw [hEq] at hmul; nlinarith
 have hb_opp : orient2 c d a * orient2 c d (segPt a b (1 - t)) < 0 := by
  have hmul : (orient2 c d b * orient2 c d (segPt a b (1 - t))) * (orient2 c d a * orient2 c d b) < 0 :=
   mul_neg_of_pos_of_neg hb_same h.2
  have hsq : 0 < orient2 c d b ^ 2 := sq_pos_of_ne_zero hcd_b
  have hEq : (orient2 c d b * orient2 c d (segPt a b (1 - t))) * (orient2 c d a * orient2 c d b) =
   orient2 c d b ^ 2 * (orient2 c d a * orient2 c d (segPt a b (1 - t))) := by ring
  rw [hEq] at hmul; nlinarith
 have hab_opp : orient2 c d (segPt a b t) * orient2 c d (segPt a b (1 - t)) < 0 := by
  have hmul : (orient2 c d b * orient2 c d (segPt a b (1 - t))) * (orient2 c d (segPt a b t) * orient2 c d b) < 0 :=
   mul_neg_of_pos_of_neg hb_same ha_opp
  have hsq : 0 < orient2 c d b ^ 2 := sq_pos_of_ne_zero hcd_b
  have hEq : (orient2 c d b * orient2 c d (segPt a b (1 - t))) * (orient2 c d (segPt a b t) * orient2 c d b) =
   orient2 c d b ^ 2 * (orient2 c d (segPt a b t) * orient2 c d (segPt a b (1 - t))) := by ring
  rw [hEq] at hmul; nlinarith
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · constructor
   · have hc : orient2 (segPt a b t) b c = (1 - t) * orient2 a b c := by
      simp [orient2, cross2, segPt]; ring
     have hd : orient2 (segPt a b t) b d = (1 - t) * orient2 a b d := by simp [orient2, cross2, segPt]; ring
     rw [hc, hd]
     have : (1 - t) * orient2 a b c * ((1 - t) * orient2 a b d) = (1 - t) ^ 2 * (orient2 a b c * orient2 a b d) := by ring
     rw [this]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos h1t_pos) h.1
   · exact ha_opp
 · constructor
   · have hc : orient2 a (segPt a b (1 - t)) c = (1 - t) * orient2 a b c := by
      simp [orient2, cross2, segPt]; ring
     have hd : orient2 a (segPt a b (1 - t)) d = (1 - t) * orient2 a b d := by simp [orient2, cross2, segPt]; ring
     rw [hc, hd]
     have : (1 - t) * orient2 a b c * ((1 - t) * orient2 a b d) = (1 - t) ^ 2 * (orient2 a b c * orient2 a b d) := by ring
     rw [this]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos h1t_pos) h.1
   · exact hb_opp
 · constructor
   · rw [orient2_subseg_left, orient2_subseg_left]
     have : (1 - t - t) * orient2 a b c * ((1 - t - t) * orient2 a b d) = (1 - 2 * t) ^ 2 * (orient2 a b c * orient2 a b d) := by ring
     rw [this]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos h12t_pos) h.1
   · exact hab_opp
 · exact segClosed_disjoint_of_orient_pos' _ _ _ _ ha_same
 · exact segClosed_disjoint_of_orient_pos' _ _ _ _ (by rw [mul_comm]; exact hb_same)
lemma stub_same_edge_disjoint {p q : Pt} {ε : ℝ} (hε : 0 < ε) (hdx : q.1 ≠ p.1) :
 let u := unitDir p q
 let s : ℝ := if p.1 < q.1 then 1 else -1
 let n := smul2 s (rot90 u)
 segClosed (p.1, p.2 + ε) (add2 q (smul2 ε n)) ∩
 segClosed (p.1, p.2 - ε) (add2 q (smul2 (-ε) n)) = ∅ := by
 intro u s n
 have hpq : p ≠ q := fun h => hdx (by rw [h])
 have hu : normSq2 u = 1 := normSq2_unitDir hpq
 have hsub := sub2_eq_norm_smul_unitDir hpq
 have hL : 0 < norm2 (sub2 q p) := norm2_pos (sub2_ne_zero hpq)
 have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> ring
 have hsu1 : 0 < s * u.1 := by
  have hqx : q.1 - p.1 = norm2 (sub2 q p) * u.1 := congrArg Prod.fst hsub
  dsimp [s]
  split_ifs with hlt
  · have : 0 < u.1 := by nlinarith
    linarith
  · have hgt : q.1 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) hdx
    have : u.1 < 0 := by nlinarith
    linarith
 have hq_perp : dot2 (sub2 q p) n = 0 := by rw [hsub]; simp [n, dot2, smul2, rot90]; ring
 have hn_sq : dot2 n n = 1 := by
  have : dot2 n n = s ^ 2 * normSq2 u := by simp [n, dot2, smul2, rot90, normSq2]; ring
  rw [this, hs2, hu, mul_one]
 have hv_pos : 0 < dot2 (0, ε) n := by
  have : dot2 (0, ε) n = ε * (s * u.1) := by simp [n, dot2, smul2, rot90]
  rw [this]; exact mul_pos hε hsu1
 ext x
 simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨r, ⟨hr0, hr1⟩, hEq⟩
 have hpos : 0 < dot2 (sub2 (segPt (p.1, p.2 + ε) (add2 q (smul2 ε n)) t) p) n := by
  have hlin : dot2 (sub2 (segPt (p.1, p.2 + ε) (add2 q (smul2 ε n)) t) p) n =
   (1 - t) * dot2 (0, ε) n + t * (dot2 (sub2 q p) n + ε * dot2 n n) := by
   simp [segPt, sub2, add2, smul2, dot2]; ring
  rw [hlin, hq_perp, hn_sq, zero_add, mul_one]
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp; exact hv_pos
  · nlinarith
 have hneg : dot2 (sub2 (segPt (p.1, p.2 - ε) (add2 q (smul2 (-ε) n)) r) p) n < 0 := by
  have hlin : dot2 (sub2 (segPt (p.1, p.2 - ε) (add2 q (smul2 (-ε) n)) r) p) n =
   -(1 - r) * dot2 (0, ε) n + r * (dot2 (sub2 q p) n - ε * dot2 n n) := by
   simp [segPt, sub2, add2, smul2, dot2]; ring
  rw [hlin, hq_perp, hn_sq, zero_sub, mul_one]
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp; linarith
  · nlinarith
 rw [hEq] at hneg
 linarith
lemma stub_dot2_le_zero {p q : Pt} {σ s ε : ℝ}
 (hpq : p ≠ q) (hσ : |σ| = 1) (hε : 0 < ε)
 (hε_small : ε < norm2 (sub2 q p)) :
 let u := unitDir p q
 let a' : Pt := (p.1, p.2 + σ * ε)
 let b' : Pt := add2 q (smul2 (s * ε) (rot90 u))
 ∀ x ∈ segClosed a' b',
  dot2 (sub2 x q) u ≤ 0 ∧ (dot2 (sub2 x q) u = 0 → x = b') := by
 intro u a' b'
 have hu : normSq2 u = 1 := normSq2_unitDir hpq
 have hsub := sub2_eq_norm_smul_unitDir hpq
 have hu2_le : |u.2| ≤ 1 := by
  have : u.2 ^ 2 ≤ 1 := by unfold normSq2 at hu; nlinarith [sq_nonneg u.1]
  nlinarith [sq_abs u.2, abs_nonneg u.2]
 have hda : dot2 (sub2 a' q) u < 0 := by
  have hqp : dot2 (sub2 p q) u = -norm2 (sub2 q p) := by
   have : sub2 p q = smul2 (-norm2 (sub2 q p)) u := by
    ext
    · have := congrArg Prod.fst hsub; simp [sub2, smul2] at this ⊢; linarith
    · have := congrArg Prod.snd hsub; simp [sub2, smul2] at this ⊢; linarith
   rw [this]
   have : dot2 (smul2 (-norm2 (sub2 q p)) u) u = -norm2 (sub2 q p) * normSq2 u := by simp [dot2, smul2, normSq2]; ring
   rw [this, hu, mul_one]
  have hsplit : dot2 (sub2 a' q) u = dot2 (sub2 p q) u + σ * ε * u.2 := by simp [a', sub2, dot2]; ring
  rw [hsplit, hqp]
  have hbd : σ * ε * u.2 ≤ ε := by
   have h1 : |σ * ε * u.2| ≤ ε := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hε]
    nlinarith [abs_nonneg u.2]
   exact (le_abs_self _).trans h1
  linarith
 have hdb : dot2 (sub2 b' q) u = 0 := by
  have : dot2 (sub2 b' q) u = (s * ε) * dot2 (rot90 u) u := by simp [b', sub2, add2, smul2, dot2]; ring
  rw [this, dot2_rot90_self, mul_zero]
 rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
 have hdot : dot2 (sub2 (segPt a' b' t) q) u = (1 - t) * dot2 (sub2 a' q) u + t * dot2 (sub2 b' q) u := by simp [segPt, sub2, dot2]; ring
 rw [hdot, hdb, mul_zero, add_zero]
 constructor
 · nlinarith
 · intro h0
   have h1t : 1 - t = 0 := by nlinarith
   have : t = 1 := by linarith
   rw [this, segPt_one]
lemma mid_dot2_ge_zero {q r w₂ : Pt} {s ε : ℝ}
 (hqr : q ≠ r)
 (hw₂ : dot2 w₂ (rot90 (unitDir q r)) = 1)
 (hlen : 0 < norm2 (sub2 r q) + (s * ε) * (dot2 w₂ (unitDir q r) - dot2 (rot90 (unitDir q r)) (unitDir q r))) :
 let u := unitDir q r
 let c' : Pt := add2 q (smul2 (s * ε) (rot90 u))
 let d' : Pt := add2 r (smul2 (s * ε) w₂)
 ∀ y ∈ segClosed c' d',
  0 ≤ dot2 (sub2 y q) u ∧ (dot2 (sub2 y q) u = 0 → y = c') := by
 intro u c' d'
 have hu : normSq2 u = 1 := normSq2_unitDir hqr
 have hw₁ : dot2 (rot90 u) (rot90 u) = 1 := by rw [dot2_rot90_rot90]; simpa [dot2, normSq2, sq] using hu
 have hpar := offset_seg_parallel (s := s * ε) hqr hw₁ hw₂
 have hdc : dot2 (sub2 c' q) u = 0 := by
  have : dot2 (sub2 c' q) u = (s * ε) * dot2 (rot90 u) u := by simp [c', sub2, add2, smul2, dot2]; ring
  rw [this, dot2_rot90_self, mul_zero]
 rintro y ⟨t, ⟨ht0, ht1⟩, rfl⟩
 have hy : sub2 (segPt c' d' t) q = add2 (sub2 c' q) (smul2 t (sub2 d' c')) := by ext <;> simp [segPt, sub2, add2, smul2] <;> ring
 have hdot : dot2 (sub2 (segPt c' d' t) q) u =
  t * (norm2 (sub2 r q) + (s * ε) * (dot2 w₂ u - dot2 (rot90 u) u)) := by
  rw [hy, hpar]
  have hlin : dot2 (add2 (sub2 c' q) (smul2 t (smul2 (norm2 (sub2 r q) + (s * ε) * (dot2 w₂ u - dot2 (rot90 u) u)) u))) u =
   dot2 (sub2 c' q) u + t * (norm2 (sub2 r q) + (s * ε) * (dot2 w₂ u - dot2 (rot90 u) u)) * normSq2 u := by
   simp [dot2, add2, smul2, normSq2]; ring
  rw [hlin, hdc, hu]; ring
 rw [hdot]
 constructor
 · nlinarith
 · intro h0
   have ht0' : t = 0 := by nlinarith
   rw [ht0', segPt_zero]
lemma stub_to_mid_same_meetAt {p q r w₂ : Pt} {σ s ε : ℝ}
 (hpq : p ≠ q) (hqr : q ≠ r) (hcol : unitDir p q = unitDir q r)
 (hσ : |σ| = 1) (hε : 0 < ε) (hε_small : ε < norm2 (sub2 q p))
 (hw₂ : dot2 w₂ (rot90 (unitDir q r)) = 1)
 (hlen : 0 < norm2 (sub2 r q) + (s * ε) * (dot2 w₂ (unitDir q r) - dot2 (rot90 (unitDir q r)) (unitDir q r))) :
 let u := unitDir p q
 let a' : Pt := (p.1, p.2 + σ * ε)
 let b' : Pt := add2 q (smul2 (s * ε) (rot90 u))
 let d' : Pt := add2 r (smul2 (s * ε) w₂)
 SegMeetAt a' b' b' d' b' := by
 intro u a' b' d'
 have h1 := stub_dot2_le_zero (s := s) hpq hσ hε hε_small
 have h2 := mid_dot2_ge_zero (s := s) (ε := ε) hqr hw₂ hlen
 rw [← hcol] at h2
 rintro x ⟨hx1, hx2⟩
 simp only [mem_singleton_iff]
 have ⟨hl, hle⟩ := h1 x hx1
 have ⟨hr, _⟩ := h2 x hx2
 exact hle (le_antisymm hl hr)
lemma stub_to_mid_opp_disjoint {p q r w₂ : Pt} {σ s ε : ℝ}
 (hpq : p ≠ q) (hqr : q ≠ r) (hcol : unitDir p q = unitDir q r)
 (hσ : |σ| = 1) (hs : s ≠ 0) (hε : 0 < ε) (hε_small : ε < norm2 (sub2 q p))
 (hw₂ : dot2 w₂ (rot90 (unitDir q r)) = 1)
 (hlen : 0 < norm2 (sub2 r q) + ((-s) * ε) * (dot2 w₂ (unitDir q r) - dot2 (rot90 (unitDir q r)) (unitDir q r))) :
 let u := unitDir p q
 let a' : Pt := (p.1, p.2 + σ * ε)
 let b' : Pt := add2 q (smul2 (s * ε) (rot90 u))
 let c' : Pt := add2 q (smul2 ((-s) * ε) (rot90 u))
 let d' : Pt := add2 r (smul2 ((-s) * ε) w₂)
 segClosed a' b' ∩ segClosed c' d' = ∅ := by
 intro u a' b' c' d'
 have h1 := stub_dot2_le_zero (s := s) hpq hσ hε hε_small
 have h2 := mid_dot2_ge_zero (s := -s) (ε := ε) hqr hw₂ hlen
 rw [← hcol] at h2
 have hu : normSq2 u = 1 := normSq2_unitDir hpq
 have hne : b' ≠ c' := by
  intro hEq
  have hdot1 : dot2 (sub2 b' q) (rot90 u) = s * ε := by
   have : dot2 (sub2 b' q) (rot90 u) = (s * ε) * normSq2 u := by simp [b', sub2, add2, smul2, dot2, rot90, normSq2]; ring
   rw [this, hu, mul_one]
  have hdot2 : dot2 (sub2 c' q) (rot90 u) = -(s * ε) := by
   have : dot2 (sub2 c' q) (rot90 u) = ((-s) * ε) * normSq2 u := by simp [c', sub2, add2, smul2, dot2, rot90, normSq2]; ring
   rw [this, hu]; ring
  rw [hEq] at hdot1
  have hse : s * ε ≠ 0 := mul_ne_zero hs (ne_of_gt hε)
  exact hse (by linarith)
 exact segClosed_disjoint_of_halfspace a' b' c' d' q u h1 h2 hne
lemma seg_opp_side_x {a b c d : Pt} {x₀ : ℝ}
 (ha : a.1 = x₀) (hb : x₀ < b.1) (hc : c.1 = x₀) (hd : d.1 < x₀) :
 (a = c → SegMeetAt a b c d a) ∧ (a ≠ c → segClosed a b ∩ segClosed c d = ∅) := by
 have hR : ∀ x ∈ segClosed a b, x₀ ≤ x.1 ∧ (x.1 = x₀ → x = a) := by
  rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hx : (segPt a b t).1 = x₀ + t * (b.1 - x₀) := by simp [segPt, ha]; ring
  rw [hx]
  constructor
  · nlinarith
  · intro h0
    have ht : t = 0 := by nlinarith
    rw [ht, segPt_zero]
 have hL : ∀ y ∈ segClosed c d, y.1 ≤ x₀ ∧ (y.1 = x₀ → y = c) := by
  rintro y ⟨s, ⟨hs0, hs1⟩, rfl⟩
  have hy : (segPt c d s).1 = x₀ + s * (d.1 - x₀) := by simp [segPt, hc]; ring
  rw [hy]
  constructor
  · nlinarith
  · intro h0
    have hs : s = 0 := by nlinarith
    rw [hs, segPt_zero]
 constructor
 · intro heq
   rintro x ⟨hx1, hx2⟩
   simp only [mem_singleton_iff]
   exact (hR x hx1).2 (le_antisymm (hL x hx2).1 (hR x hx1).1)
 · intro hne
   ext x
   simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
   intro hx1 hx2
   have hx0 : x.1 = x₀ := le_antisymm (hL x hx2).1 (hR x hx1).1
   exact hne (((hR x hx1).2 hx0).symm.trans ((hL x hx2).2 hx0))
lemma stub_same_side_opp_copy (p q₁ q₂ n₁ n₂ : Pt)
 (hside : 0 < (q₁.1 - p.1) * (q₂.1 - p.1))
 (habove : (q₁.1 - p.1) * orient2 p q₁ q₂ < 0) :
 ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
  segClosed (p.1, p.2 + ε) (add2 q₁ (smul2 ε n₁)) ∩
   segClosed (p.1, p.2 - ε) (add2 q₂ (smul2 (-ε) n₂)) = ∅ ∧
  SegCross (p.1, p.2 - ε) (add2 q₁ (smul2 (-ε) n₁))
   (p.1, p.2 + ε) (add2 q₂ (smul2 ε n₂)) := by
 have hdx1 : q₁.1 - p.1 ≠ 0 := fun h => by simp [h] at hside
 have hdx2 : q₂.1 - p.1 ≠ 0 := fun h => by simp [h] at hside
 have ho : orient2 p q₁ q₂ ≠ 0 := fun h => by simp [h] at habove
 have hM1 : 0 < |n₁.1| + 1 := by positivity
 have hM2 : 0 < |n₂.1| + 1 := by positivity
 have hopen1 : ∀ x y z : Pt, orient2 x y z ≠ 0 →
  ∃ δ > 0, ∀ x' y' z', nearPt δ x x' → nearPt δ y y' → nearPt δ z z' →
   (0 < orient2 x y z → 0 < orient2 x' y' z') ∧
   (orient2 x y z < 0 → orient2 x' y' z' < 0) := by
  intro x y z hne
  set M := 2 * (|y.1 - x.1| + |y.2 - x.2| + |z.1 - x.1| + |z.2 - x.2|) + 8
  have hM : 0 < M := by positivity
  set δ := min 1 (|orient2 x y z| / (2 * M))
  have hδ : 0 < δ := lt_min one_pos (div_pos (abs_pos.mpr hne) (by linarith))
  refine ⟨δ, hδ, fun x' y' z' hx hy hz => ?_⟩
  have hbd := orient2_cont_bound x y z x' y' z' δ (le_of_lt hδ) (min_le_left _ _) hx hy hz
  have hδM : δ * M ≤ |orient2 x y z| / 2 := by
   have hle : δ ≤ |orient2 x y z| / (2 * M) := min_le_right _ _
   calc δ * M ≤ (|orient2 x y z| / (2 * M)) * M := by nlinarith
    _ = |orient2 x y z| / 2 := by field_simp
  have hdiff : |orient2 x y z - orient2 x' y' z'| ≤ |orient2 x y z| / 2 := hbd.trans hδM
  constructor <;> intro hs
  · rw [abs_of_pos hs] at hdiff; linarith [(abs_le.mp hdiff).2]
  · rw [abs_of_neg hs] at hdiff; linarith [(abs_le.mp hdiff).1]
 obtain ⟨δ₁, hδ₁, H₁⟩ := hopen1 p q₁ q₂ ho
 have ho2 : orient2 p q₂ q₁ ≠ 0 := by
  intro hz; apply ho
  have : orient2 p q₁ q₂ = -orient2 p q₂ q₁ := by simp [orient2, cross2]; ring
  linarith
 obtain ⟨δ₂, hδ₂, H₂⟩ := hopen1 p q₂ q₁ ho2
 set K := max 1 (max (max |n₁.1| |n₁.2|) (max |n₂.1| |n₂.2|))
 have hK : 1 ≤ K := le_max_left _ _
 have hK_pos : 0 < K := by linarith
 set ε₀ := min (min (|q₁.1 - p.1| / (2 * K)) (|q₂.1 - p.1| / (2 * K))) (min (δ₁ / K) (δ₂ / K))
 have hε₀ : 0 < ε₀ :=
  lt_min (lt_min (div_pos (abs_pos.mpr hdx1) (by linarith)) (div_pos (abs_pos.mpr hdx2) (by linarith)))
   (lt_min (div_pos hδ₁ hK_pos) (div_pos hδ₂ hK_pos))
 refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
 have hεK1 : ε * K ≤ δ₁ := by
  have : ε ≤ δ₁ / K := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  calc ε * K ≤ (δ₁ / K) * K := by nlinarith
   _ = δ₁ := by field_simp
 have hεK2 : ε * K ≤ δ₂ := by
  have : ε ≤ δ₂ / K := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  calc ε * K ≤ (δ₂ / K) * K := by nlinarith
   _ = δ₂ := by field_simp
 have hεdx1 : ε * |n₁.1| ≤ |q₁.1 - p.1| / 2 := by
  have h1 : |n₁.1| ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h2 : ε ≤ |q₁.1 - p.1| / (2 * K) := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  calc ε * |n₁.1| ≤ ε * K := by nlinarith
   _ ≤ (|q₁.1 - p.1| / (2 * K)) * K := by nlinarith
   _ = |q₁.1 - p.1| / 2 := by field_simp
 have hεdx2 : ε * |n₂.1| ≤ |q₂.1 - p.1| / 2 := by
  have h1 : |n₂.1| ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : ε ≤ |q₂.1 - p.1| / (2 * K) := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  calc ε * |n₂.1| ≤ ε * K := by nlinarith
   _ ≤ (|q₂.1 - p.1| / (2 * K)) * K := by nlinarith
   _ = |q₂.1 - p.1| / 2 := by field_simp
 have near_pt : ∀ s : ℝ, |s| = 1 → ∀ δ, ε * K ≤ δ → nearPt δ p (p.1, p.2 + s * ε) := by
  intro s hs δ hδ
  constructor
  · simp; nlinarith
  · have : p.2 - (p.2 + s * ε) = -(s * ε) := by ring
    rw [this, abs_neg, abs_mul, hs, one_mul, abs_of_pos hε]; nlinarith
 have near_q1 : ∀ s : ℝ, |s| = 1 → ∀ δ, ε * K ≤ δ → nearPt δ q₁ (add2 q₁ (smul2 (s * ε) n₁)) := by
  intro s hs δ hδ
  have hn1x : |n₁.1| ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hn1y : |n₁.2| ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  constructor
  · have : q₁.1 - (add2 q₁ (smul2 (s * ε) n₁)).1 = -(s * ε * n₁.1) := by simp [add2, smul2]
    rw [this, abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_pos hε]; nlinarith only [hn1x, hε, hδ]
  · have : q₁.2 - (add2 q₁ (smul2 (s * ε) n₁)).2 = -(s * ε * n₁.2) := by simp [add2, smul2]
    rw [this, abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_pos hε]; nlinarith only [hn1y, hε, hδ]
 have near_q2 : ∀ s : ℝ, |s| = 1 → ∀ δ, ε * K ≤ δ → nearPt δ q₂ (add2 q₂ (smul2 (s * ε) n₂)) := by
  intro s hs δ hδ
  have hn2x : |n₂.1| ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hn2y : |n₂.2| ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  constructor
  · have : q₂.1 - (add2 q₂ (smul2 (s * ε) n₂)).1 = -(s * ε * n₂.1) := by simp [add2, smul2]
    rw [this, abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_pos hε]; nlinarith only [hn2x, hε, hδ]
  · have : q₂.2 - (add2 q₂ (smul2 (s * ε) n₂)).2 = -(s * ε * n₂.2) := by simp [add2, smul2]
    rw [this, abs_neg, abs_mul, abs_mul, hs, one_mul, abs_of_pos hε]; nlinarith only [hn2y, hε, hδ]
 have hpt : (p.1, p.2 + ε) = (p.1, p.2 + 1 * ε) := by ext <;> simp
 have hpb : (p.1, p.2 - ε) = (p.1, p.2 + (-1) * ε) := by ext; rfl; simp; ring
 have hq1t : add2 q₁ (smul2 ε n₁) = add2 q₁ (smul2 (1 * ε) n₁) := by ext <;> simp [add2, smul2]
 have hq1b : add2 q₁ (smul2 (-ε) n₁) = add2 q₁ (smul2 ((-1) * ε) n₁) := by ext <;> simp [add2, smul2]
 have hq2t : add2 q₂ (smul2 ε n₂) = add2 q₂ (smul2 (1 * ε) n₂) := by ext <;> simp [add2, smul2]
 have hq2b : add2 q₂ (smul2 (-ε) n₂) = add2 q₂ (smul2 ((-1) * ε) n₂) := by ext <;> simp [add2, smul2]
 have ho_tb := H₁ (p.1, p.2 + ε) (add2 q₁ (smul2 ε n₁)) (add2 q₂ (smul2 (-ε) n₂))
  (by rw [hpt]; exact near_pt 1 (by simp) δ₁ hεK1)
  (by rw [hq1t]; exact near_q1 1 (by simp) δ₁ hεK1)
  (by rw [hq2b]; exact near_q2 (-1) (by simp) δ₁ hεK1)
 have ho_bt := H₁ (p.1, p.2 - ε) (add2 q₁ (smul2 (-ε) n₁)) (add2 q₂ (smul2 ε n₂))
  (by rw [hpb]; exact near_pt (-1) (by simp) δ₁ hεK1)
  (by rw [hq1b]; exact near_q1 (-1) (by simp) δ₁ hεK1)
  (by rw [hq2t]; exact near_q2 1 (by simp) δ₁ hεK1)
 have ho_21 := H₂ (p.1, p.2 + ε) (add2 q₂ (smul2 ε n₂)) (add2 q₁ (smul2 (-ε) n₁))
  (by rw [hpt]; exact near_pt 1 (by simp) δ₂ hεK2)
  (by rw [hq2t]; exact near_q2 1 (by simp) δ₂ hεK2)
  (by rw [hq1b]; exact near_q1 (-1) (by simp) δ₂ hεK2)
 have h_ov1 : orient2 (p.1, p.2 + ε) (add2 q₁ (smul2 ε n₁)) (p.1, p.2 - ε) =
  -2 * ε * ((q₁.1 - p.1) + ε * n₁.1) := by
  simp [orient2, cross2, add2, smul2]; ring
 have h_ov2 : orient2 (p.1, p.2 - ε) (add2 q₁ (smul2 (-ε) n₁)) (p.1, p.2 + ε) =
  2 * ε * ((q₁.1 - p.1) - ε * n₁.1) := by
  simp [orient2, cross2, add2, smul2]; ring
 have h_ov3 : orient2 (p.1, p.2 + ε) (add2 q₂ (smul2 ε n₂)) (p.1, p.2 - ε) =
  -2 * ε * ((q₂.1 - p.1) + ε * n₂.1) := by
  simp [orient2, cross2, add2, smul2]; ring
 have hsym : orient2 p q₂ q₁ = -orient2 p q₁ q₂ := by simp [orient2, cross2]; ring
 rcases lt_or_gt_of_ne hdx1 with h1neg | h1pos
 · have h2neg : q₂.1 - p.1 < 0 := by nlinarith only [hside, h1neg]
   have ho_pos : 0 < orient2 p q₁ q₂ := by nlinarith only [habove, h1neg]
   have ho2_neg : orient2 p q₂ q₁ < 0 := by linarith only [hsym, ho_pos]
   have hd1_p : (q₁.1 - p.1) + ε * n₁.1 < 0 := by
    have habs : |q₁.1 - p.1| = -(q₁.1 - p.1) := abs_of_neg h1neg
    have hle : ε * n₁.1 ≤ ε * |n₁.1| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
    linarith only [habs, hle, hεdx1, h1neg]
   have hd1_m : (q₁.1 - p.1) - ε * n₁.1 < 0 := by
    have habs : |q₁.1 - p.1| = -(q₁.1 - p.1) := abs_of_neg h1neg
    have hle : -(ε * n₁.1) ≤ ε * |n₁.1| := by have := mul_le_mul_of_nonneg_left (neg_le_abs n₁.1) (le_of_lt hε); linarith only [this]
    linarith only [habs, hle, hεdx1, h1neg]
   have hd2_p : (q₂.1 - p.1) + ε * n₂.1 < 0 := by
    have habs : |q₂.1 - p.1| = -(q₂.1 - p.1) := abs_of_neg h2neg
    have hle : ε * n₂.1 ≤ ε * |n₂.1| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
    linarith only [habs, hle, hεdx2, h2neg]
   constructor
   · apply segClosed_disjoint_of_orient_pos
     rw [h_ov1]
     exact mul_pos (by nlinarith only [hε, hd1_p]) (ho_tb.1 ho_pos)
   · constructor
     · rw [h_ov2]; exact mul_neg_of_neg_of_pos (by nlinarith only [hε, hd1_m]) (ho_bt.1 ho_pos)
     · rw [h_ov3]; exact mul_neg_of_pos_of_neg (by nlinarith only [hε, hd2_p]) (ho_21.2 ho2_neg)
 · have h2pos : 0 < q₂.1 - p.1 := by nlinarith only [hside, h1pos]
   have ho_neg : orient2 p q₁ q₂ < 0 := by nlinarith only [habove, h1pos]
   have ho2_pos : 0 < orient2 p q₂ q₁ := by linarith only [hsym, ho_neg]
   have hd1_p : 0 < (q₁.1 - p.1) + ε * n₁.1 := by
    have habs : |q₁.1 - p.1| = q₁.1 - p.1 := abs_of_pos h1pos
    have hle : -(ε * n₁.1) ≤ ε * |n₁.1| := by have := mul_le_mul_of_nonneg_left (neg_le_abs n₁.1) (le_of_lt hε); linarith only [this]
    linarith only [habs, hle, hεdx1, h1pos]
   have hd1_m : 0 < (q₁.1 - p.1) - ε * n₁.1 := by
    have habs : |q₁.1 - p.1| = q₁.1 - p.1 := abs_of_pos h1pos
    have hle : ε * n₁.1 ≤ ε * |n₁.1| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
    linarith only [habs, hle, hεdx1, h1pos]
   have hd2_p : 0 < (q₂.1 - p.1) + ε * n₂.1 := by
    have habs : |q₂.1 - p.1| = q₂.1 - p.1 := abs_of_pos h2pos
    have hle : -(ε * n₂.1) ≤ ε * |n₂.1| := by have := mul_le_mul_of_nonneg_left (neg_le_abs n₂.1) (le_of_lt hε); linarith only [this]
    linarith only [habs, hle, hεdx2, h2pos]
   constructor
   · apply segClosed_disjoint_of_orient_pos
     rw [h_ov1]
     exact mul_pos_of_neg_of_neg (by nlinarith only [hε, hd1_p]) (ho_tb.2 ho_neg)
   · constructor
     · rw [h_ov2]; exact mul_neg_of_pos_of_neg (by nlinarith only [hε, hd1_m]) (ho_bt.2 ho_neg)
     · rw [h_ov3]; exact mul_neg_of_neg_of_pos (by nlinarith only [hε, hd2_p]) (ho_21.1 ho2_pos)
lemma carc_vs_stub_same_side (p b_top b_bot : Pt) {ε s_c : ℝ}
 (hε : 0 < ε) (hs : s_c = 1 ∨ s_c = -1)
 (htop : 0 < s_c * (b_top.1 - p.1)) (hbot : 0 < s_c * (b_bot.1 - p.1)) :
 ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
  let p_t : Pt := (p.1, p.2 + ε)
  let p_b : Pt := (p.1, p.2 - ε)
  let m : Pt := (p.1 + s_c * δ, p.2)
  cross2 (sub2 b_top p_t) (sub2 m p_t) ≠ 0 ∧
  cross2 (sub2 b_bot p_b) (sub2 m p_b) ≠ 0 ∧
  segClosed p_t b_top ∩ segClosed m p_b = ∅ ∧
  segClosed p_b b_bot ∩ segClosed p_t m = ∅ := by
 set p_t : Pt := (p.1, p.2 + ε)
 set p_b : Pt := (p.1, p.2 - ε)
 set dx_t := b_top.1 - p.1
 set dy_t := b_top.2 - p_t.2
 set dx_b := b_bot.1 - p.1
 set dy_b := b_bot.2 - p_b.2
 set δ₁ := (s_c * dx_t * ε) / (2 * (|dy_t| + 1))
 set δ₂ := (s_c * dx_b * ε) / (2 * (|dy_b| + 1))
 have hδ₁ : 0 < δ₁ := div_pos (mul_pos htop hε) (by positivity)
 have hδ₂ : 0 < δ₂ := div_pos (mul_pos hbot hε) (by positivity)
 refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδle => ?_⟩
 intro p_t' p_b' m
 have hδt : δ * |dy_t| < s_c * dx_t * ε := by
  have h1 : δ ≤ δ₁ := hδle.trans (min_le_left _ _)
  have h2 : 0 < |dy_t| + 1 := by positivity
  have h3 : δ * (2 * (|dy_t| + 1)) ≤ s_c * dx_t * ε := by
   calc δ * (2 * (|dy_t| + 1)) ≤ δ₁ * (2 * (|dy_t| + 1)) := by nlinarith
    _ = s_c * dx_t * ε := by dsimp [δ₁]; field_simp
  nlinarith [abs_nonneg dy_t]
 have hδb : δ * |dy_b| < s_c * dx_b * ε := by
  have h1 : δ ≤ δ₂ := hδle.trans (min_le_right _ _)
  have h2 : 0 < |dy_b| + 1 := by positivity
  have h3 : δ * (2 * (|dy_b| + 1)) ≤ s_c * dx_b * ε := by
   calc δ * (2 * (|dy_b| + 1)) ≤ δ₂ * (2 * (|dy_b| + 1)) := by nlinarith
    _ = s_c * dx_b * ε := by dsimp [δ₂]; field_simp
  nlinarith [abs_nonneg dy_b]
 have hct : cross2 (sub2 b_top p_t') (sub2 m p_t') = -(dx_t * ε + s_c * δ * dy_t) := by simp [p_t', m, cross2, sub2, dx_t, dy_t, p_t]; ring
 have hcb : cross2 (sub2 b_bot p_b') (sub2 m p_b') = dx_b * ε - s_c * δ * dy_b := by simp [p_b', m, cross2, sub2, dx_b, dy_b, p_b]; ring
 have ho_t_m : orient2 p_t' b_top m = -(dx_t * ε + s_c * δ * dy_t) := by simp [orient2, p_t', m, cross2, dx_t, dy_t, p_t]; ring
 have ho_t_b : orient2 p_t' b_top p_b' = -2 * ε * dx_t := by simp [orient2, p_t', p_b', cross2, dx_t]; ring
 have ho_b_m : orient2 p_b' b_bot m = dx_b * ε - s_c * δ * dy_b := by simp [orient2, p_b', m, cross2, dx_b, dy_b, p_b]; ring
 have ho_b_t : orient2 p_b' b_bot p_t' = 2 * ε * dx_b := by simp [orient2, p_b', p_t', cross2, dx_b]; ring
 rcases hs with rfl | rfl
 · have h1 : 0 < dx_t * ε + 1 * δ * dy_t := by
    have : -(δ * dy_t) ≤ δ * |dy_t| := by have := mul_le_mul_of_nonneg_left (neg_le_abs dy_t) (le_of_lt hδ); linarith
    linarith
   have h2 : 0 < dx_b * ε - 1 * δ * dy_b := by
    have : δ * dy_b ≤ δ * |dy_b| := mul_le_mul_of_nonneg_left (le_abs_self dy_b) (le_of_lt hδ)
    linarith
   refine ⟨by rw [hct]; linarith, by rw [hcb]; linarith, ?_, ?_⟩
   · apply segClosed_disjoint_of_orient_pos
     rw [ho_t_m, ho_t_b]; exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
   · apply segClosed_disjoint_of_orient_pos
     rw [ho_b_t, ho_b_m]; exact mul_pos (by nlinarith) (by linarith)
 · have h1 : dx_t * ε + (-1) * δ * dy_t < 0 := by
    have : -(δ * dy_t) ≤ δ * |dy_t| := by have := mul_le_mul_of_nonneg_left (neg_le_abs dy_t) (le_of_lt hδ); linarith
    linarith
   have h2 : dx_b * ε - (-1) * δ * dy_b < 0 := by
    have : δ * dy_b ≤ δ * |dy_b| := mul_le_mul_of_nonneg_left (le_abs_self dy_b) (le_of_lt hδ)
    linarith
   refine ⟨by rw [hct]; linarith, by rw [hcb]; linarith, ?_, ?_⟩
   · apply segClosed_disjoint_of_orient_pos
     rw [ho_t_m, ho_t_b]; exact mul_pos (by linarith) (by nlinarith)
   · apply segClosed_disjoint_of_orient_pos
     rw [ho_b_t, ho_b_m]; exact mul_pos_of_neg_of_neg (by nlinarith) (by linarith)
open Set
lemma not_segCross_of_disjoint {a b c d : Pt} (hdisj : segClosed a b ∩ segClosed c d = ∅) :
 ¬ SegCross a b c d := by
 intro hsc
 have h1 := hsc.1; have h2 := hsc.2
 have hne : orient2 a b c - orient2 a b d ≠ 0 := by
  intro h0
  have : orient2 a b c = orient2 a b d := by linarith
  rw [this] at h1; nlinarith [sq_nonneg (orient2 a b d)]
 set s := orient2 a b c / (orient2 a b c - orient2 a b d)
 have hs0 : 0 < s := by
  rcases mul_neg_iff.mp h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact div_pos hc (by linarith)
  · exact div_pos_of_neg_of_neg hc (by linarith)
 have hs1 : s < 1 := by
  have : 1 - s = -orient2 a b d / (orient2 a b c - orient2 a b d) := by dsimp [s]; field_simp; ring
  have hpos : 0 < 1 - s := by
   rw [this]
   rcases mul_neg_iff.mp h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
   · exact div_pos (by linarith) (by linarith)
   · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith
 have hne2 : orient2 c d a - orient2 c d b ≠ 0 := by
  intro h0
  have : orient2 c d a = orient2 c d b := by linarith
  rw [this] at h2; nlinarith [sq_nonneg (orient2 c d b)]
 set u := orient2 c d a / (orient2 c d a - orient2 c d b)
 have hu0 : 0 < u := by
  rcases mul_neg_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos ha (by linarith)
  · exact div_pos_of_neg_of_neg ha (by linarith)
 have hu1 : u < 1 := by
  have : 1 - u = -orient2 c d b / (orient2 c d a - orient2 c d b) := by dsimp [u]; field_simp; ring
  have hpos : 0 < 1 - u := by
   rw [this]
   rcases mul_neg_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
   · exact div_pos (by linarith) (by linarith)
   · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith
 have hEqPt : segPt a b u = segPt c d s := by
  ext
  · simp only [segPt, u, s]; field_simp
    simp only [orient2, cross2]; ring
  · simp only [segPt, u, s]; field_simp
    simp only [orient2, cross2]; ring
 have hmem : segPt a b u ∈ segClosed a b ∩ segClosed c d :=
  ⟨⟨u, ⟨le_of_lt hu0, le_of_lt hu1⟩, rfl⟩, ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, hEqPt.symm⟩⟩
 rw [hdisj] at hmem; exact hmem
lemma not_segCross_of_meetAt_endpoint {a b c d p : Pt}
 (hp : p = a ∨ p = b ∨ p = c ∨ p = d) (hmeet : SegMeetAt a b c d p) :
 ¬ SegCross a b c d := by
 intro hsc
 have h1 := hsc.1; have h2 := hsc.2
 have hne : orient2 a b c - orient2 a b d ≠ 0 := by
  intro h0
  have : orient2 a b c = orient2 a b d := by linarith
  rw [this] at h1; nlinarith [sq_nonneg (orient2 a b d)]
 set s := orient2 a b c / (orient2 a b c - orient2 a b d)
 have hs0 : 0 < s := by
  rcases mul_neg_iff.mp h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact div_pos hc (by linarith)
  · exact div_pos_of_neg_of_neg hc (by linarith)
 have hs1 : s < 1 := by
  have : 1 - s = -orient2 a b d / (orient2 a b c - orient2 a b d) := by dsimp [s]; field_simp; ring
  have hpos : 0 < 1 - s := by
   rw [this]
   rcases mul_neg_iff.mp h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
   · exact div_pos (by linarith) (by linarith)
   · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith
 have hne2 : orient2 c d a - orient2 c d b ≠ 0 := by
  intro h0
  have : orient2 c d a = orient2 c d b := by linarith
  rw [this] at h2; nlinarith [sq_nonneg (orient2 c d b)]
 set u := orient2 c d a / (orient2 c d a - orient2 c d b)
 have hu0 : 0 < u := by
  rcases mul_neg_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos ha (by linarith)
  · exact div_pos_of_neg_of_neg ha (by linarith)
 have hu1 : u < 1 := by
  have : 1 - u = -orient2 c d b / (orient2 c d a - orient2 c d b) := by dsimp [u]; field_simp; ring
  have hpos : 0 < 1 - u := by
   rw [this]
   rcases mul_neg_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
   · exact div_pos (by linarith) (by linarith)
   · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  linarith
 have hEqPt : segPt a b u = segPt c d s := by
  ext
  · simp only [segPt, u, s]; field_simp
    simp only [orient2, cross2]; ring
  · simp only [segPt, u, s]; field_simp
    simp only [orient2, cross2]; ring
 have hmem : segPt a b u ∈ segClosed a b ∩ segClosed c d :=
  ⟨⟨u, ⟨le_of_lt hu0, le_of_lt hu1⟩, rfl⟩, ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, hEqPt.symm⟩⟩
 have hEqP : segPt a b u = p := by simpa using hmeet hmem
 have hab : a ≠ b := by intro h; subst h; simp [orient2, cross2] at h1
 have hcd : c ≠ d := by intro h; subst h; simp [orient2, cross2] at h2
 rcases hp with hp | hp | hp | hp
 · have := segPt_inj_of_ne hab (hEqP.trans (by rw [hp, segPt_zero])); linarith
 · have := segPt_inj_of_ne hab (hEqP.trans (by rw [hp, segPt_one])); linarith
 · have := segPt_inj_of_ne hcd ((hEqPt.symm.trans hEqP).trans (by rw [hp, segPt_zero])); linarith
 · have := segPt_inj_of_ne hcd ((hEqPt.symm.trans hEqP).trans (by rw [hp, segPt_one])); linarith
lemma segCross_of_subseg {a b c d : Pt} {r₁ s₁ r₂ s₂ : ℝ}
 (hr₁ : 0 ≤ r₁) (hrs₁ : r₁ < s₁) (hs₁ : s₁ ≤ 1)
 (hr₂ : 0 ≤ r₂) (hrs₂ : r₂ < s₂) (hs₂ : s₂ ≤ 1)
 (h : SegCross (segPt a b r₁) (segPt a b s₁) (segPt c d r₂) (segPt c d s₂)) :
 SegCross a b c d := by
 have half : ∀ x y z w : Pt, ∀ r s p q : ℝ,
  0 ≤ r → r < s → s ≤ 1 → 0 ≤ p → p < q → q ≤ 1 →
  orient2 (segPt x y r) (segPt x y s) (segPt z w p) *
   orient2 (segPt x y r) (segPt x y s) (segPt z w q) < 0 →
  orient2 x y z * orient2 x y w < 0 := by
  intro x y z w r s p q _ hrs _ hp0 hpq hq1 hmul
  rw [orient2_subseg_left, orient2_subseg_left] at hmul
  have hsr : 0 < (s - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hrs)
  have hEq : (s - r) * orient2 x y (segPt z w p) * ((s - r) * orient2 x y (segPt z w q)) =
   (s - r) ^ 2 * (orient2 x y (segPt z w p) * orient2 x y (segPt z w q)) := by ring
  rw [hEq] at hmul
  have hneg : orient2 x y (segPt z w p) * orient2 x y (segPt z w q) < 0 := by nlinarith
  rw [orient2_segPt_right, orient2_segPt_right] at hneg
  by_contra hge
  push Not at hge
  rcases le_or_gt 0 (orient2 x y z) with hz | hz
  · have hw : 0 ≤ orient2 x y w := by
     rcases eq_or_lt_of_le hz with h0 | hpos
     · by_contra hwn; push Not at hwn
       rw [← h0] at hneg
       have h1 : (1 - p) * 0 + p * orient2 x y w ≤ 0 := by nlinarith
       have h2 : (1 - q) * 0 + q * orient2 x y w ≤ 0 := by nlinarith
       nlinarith
     · nlinarith
    have h1 : 0 ≤ (1 - p) * orient2 x y z + p * orient2 x y w := by nlinarith
    have h2 : 0 ≤ (1 - q) * orient2 x y z + q * orient2 x y w := by nlinarith
    nlinarith
  · have hw : orient2 x y w ≤ 0 := by nlinarith
    have h1 : (1 - p) * orient2 x y z + p * orient2 x y w ≤ 0 := by nlinarith
    have h2 : (1 - q) * orient2 x y z + q * orient2 x y w ≤ 0 := by nlinarith
    nlinarith
 exact ⟨half a b c d r₁ s₁ r₂ s₂ hr₁ hrs₁ hs₁ hr₂ hrs₂ hs₂ h.1,
  half c d a b r₂ s₂ r₁ s₁ hr₂ hrs₂ hs₂ hr₁ hrs₁ hs₁ h.2⟩
lemma segCross_double_subseg_exists {a b c d : Pt} (h : SegCross a b c d) :
 ∃ t₀ > 0, t₀ < 1 / 3 ∧ ∀ t, 0 < t → t ≤ t₀ →
  (∀ r₁ s₁, ((r₁ = 0 ∧ s₁ = 1) ∨ (r₁ = t ∧ s₁ = 1) ∨ (r₁ = 0 ∧ s₁ = 1 - t) ∨ (r₁ = t ∧ s₁ = 1 - t)) →
   ∀ r₂ s₂, ((r₂ = 0 ∧ s₂ = 1) ∨ (r₂ = t ∧ s₂ = 1) ∨ (r₂ = 0 ∧ s₂ = 1 - t) ∨ (r₂ = t ∧ s₂ = 1 - t)) →
    SegCross (segPt a b r₁) (segPt a b s₁) (segPt c d r₂) (segPt c d s₂)) ∧
  segClosed a (segPt a b t) ∩ segClosed c d = ∅ ∧
  segClosed (segPt a b (1 - t)) b ∩ segClosed c d = ∅ ∧
  segClosed a b ∩ segClosed c (segPt c d t) = ∅ ∧
  segClosed a b ∩ segClosed (segPt c d (1 - t)) d = ∅ := by
 obtain ⟨t₁, ht₁, ht₁lt, H₁⟩ := segCross_subseg_exists h
 obtain ⟨t₂, ht₂, ht₂lt, H₂⟩ := segCross_subseg_exists ((segCross_symm _ _ _ _).mp h)
 obtain ⟨δ, hδ, Hopen⟩ := segCross_open a b c d h
 set M := max (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|) + 1
 have hM : 0 < M := by positivity
 set t₃ := δ / M
 have ht₃ : 0 < t₃ := div_pos hδ hM
 set t₀ := min (min t₁ t₂) t₃
 have ht₀_pos : 0 < t₀ := lt_min (lt_min ht₁ ht₂) ht₃
 have ht₀_lt : t₀ < 1 / 3 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) ht₁lt
 refine ⟨t₀, ht₀_pos, ht₀_lt, fun t ht htle => ?_⟩
 have h1 := H₁ t ht (htle.trans ((min_le_left _ _).trans (min_le_left _ _)))
 have h2 := H₂ t ht (htle.trans ((min_le_left _ _).trans (min_le_right _ _)))
 have htM : t * M ≤ δ := by
  have : t ≤ δ / M := htle.trans (min_le_right _ _)
  calc t * M ≤ (δ / M) * M := by nlinarith
   _ = δ := by field_simp
 have near_a : ∀ r, (r = 0 ∨ r = t) → nearPt δ a (segPt a b r) := by
  intro r hr
  have hx : |b.1 - a.1| ≤ M := by dsimp [M]; linarith [le_max_left |b.1 - a.1| |b.2 - a.2|, le_max_left (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  have hy : |b.2 - a.2| ≤ M := by dsimp [M]; linarith [le_max_right |b.1 - a.1| |b.2 - a.2|, le_max_left (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  rcases hr with hr | hr
  · rw [hr, segPt_zero]; exact ⟨by simp [le_of_lt hδ], by simp [le_of_lt hδ]⟩
  · rw [hr]; constructor
    · have : a.1 - (segPt a b t).1 = -(t * (b.1 - a.1)) := by simp [segPt]; ring
      rw [this, abs_neg, abs_mul, abs_of_pos ht]; nlinarith
    · have : a.2 - (segPt a b t).2 = -(t * (b.2 - a.2)) := by simp [segPt]; ring
      rw [this, abs_neg, abs_mul, abs_of_pos ht]; nlinarith
 have near_b : ∀ s, (s = 1 ∨ s = 1 - t) → nearPt δ b (segPt a b s) := by
  intro s hs
  have hx : |b.1 - a.1| ≤ M := by dsimp [M]; linarith [le_max_left |b.1 - a.1| |b.2 - a.2|, le_max_left (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  have hy : |b.2 - a.2| ≤ M := by dsimp [M]; linarith [le_max_right |b.1 - a.1| |b.2 - a.2|, le_max_left (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  rcases hs with hs | hs
  · rw [hs, segPt_one]; exact ⟨by simp [le_of_lt hδ], by simp [le_of_lt hδ]⟩
  · rw [hs]; constructor
    · have : b.1 - (segPt a b (1 - t)).1 = t * (b.1 - a.1) := by simp [segPt]; ring
      rw [this, abs_mul, abs_of_pos ht]; nlinarith
    · have : b.2 - (segPt a b (1 - t)).2 = t * (b.2 - a.2) := by simp [segPt]; ring
      rw [this, abs_mul, abs_of_pos ht]; nlinarith
 have near_c : ∀ r, (r = 0 ∨ r = t) → nearPt δ c (segPt c d r) := by
  intro r hr
  have hx : |d.1 - c.1| ≤ M := by dsimp [M]; linarith [le_max_left |d.1 - c.1| |d.2 - c.2|, le_max_right (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  have hy : |d.2 - c.2| ≤ M := by dsimp [M]; linarith [le_max_right |d.1 - c.1| |d.2 - c.2|, le_max_right (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  rcases hr with hr | hr
  · rw [hr, segPt_zero]; exact ⟨by simp [le_of_lt hδ], by simp [le_of_lt hδ]⟩
  · rw [hr]; constructor
    · have : c.1 - (segPt c d t).1 = -(t * (d.1 - c.1)) := by simp [segPt]; ring
      rw [this, abs_neg, abs_mul, abs_of_pos ht]; nlinarith
    · have : c.2 - (segPt c d t).2 = -(t * (d.2 - c.2)) := by simp [segPt]; ring
      rw [this, abs_neg, abs_mul, abs_of_pos ht]; nlinarith
 have near_d : ∀ s, (s = 1 ∨ s = 1 - t) → nearPt δ d (segPt c d s) := by
  intro s hs
  have hx : |d.1 - c.1| ≤ M := by dsimp [M]; linarith [le_max_left |d.1 - c.1| |d.2 - c.2|, le_max_right (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  have hy : |d.2 - c.2| ≤ M := by dsimp [M]; linarith [le_max_right |d.1 - c.1| |d.2 - c.2|, le_max_right (max |b.1 - a.1| |b.2 - a.2|) (max |d.1 - c.1| |d.2 - c.2|)]
  rcases hs with hs | hs
  · rw [hs, segPt_one]; exact ⟨by simp [le_of_lt hδ], by simp [le_of_lt hδ]⟩
  · rw [hs]; constructor
    · have : d.1 - (segPt c d (1 - t)).1 = t * (d.1 - c.1) := by simp [segPt]; ring
      rw [this, abs_mul, abs_of_pos ht]; nlinarith
    · have : d.2 - (segPt c d (1 - t)).2 = t * (d.2 - c.2) := by simp [segPt]; ring
      rw [this, abs_mul, abs_of_pos ht]; nlinarith
 refine ⟨fun r₁ s₁ h1' r₂ s₂ h2' => ?_, h1.2.2.2.1, h1.2.2.2.2, ?_, ?_⟩
 · apply Hopen
   · exact near_a r₁ (by rcases h1' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
   · exact near_b s₁ (by rcases h1' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
   · exact near_c r₂ (by rcases h2' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
   · exact near_d s₂ (by rcases h2' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
 · rw [inter_comm]; exact h2.2.2.2.1
 · rw [inter_comm]; exact h2.2.2.2.2
def subdividePt (t : ℝ) (L : List Pt) (hL : 2 ≤ L.length) (k : ℕ) (hk : k < L.length + 2) : Pt :=
 if h0 : k = 0 then L[0]'(by omega)
 else if h1 : k = 1 then segPt (L[0]'(by omega)) (L[1]'(by omega)) t
 else if hm : k = L.length then segPt (L[L.length - 1]'(by omega)) (L[L.length - 2]'(by omega)) t
 else if hm1 : k = L.length + 1 then L[L.length - 1]'(by omega)
 else L[k - 1]'(by omega)
def subdivideList (t : ℝ) (L : List Pt) (hL : 2 ≤ L.length) : List Pt :=
 List.ofFn fun k : Fin (L.length + 2) => subdividePt t L hL k.1 k.2
lemma subdivideList_length (t : ℝ) (L : List Pt) (hL : 2 ≤ L.length) :
 (subdivideList t L hL).length = L.length + 2 :=
 List.length_ofFn
lemma subdivideList_getElem (t : ℝ) (L : List Pt) (hL : 2 ≤ L.length) (k : ℕ)
 (hk : k < (subdivideList t L hL).length) :
 (subdivideList t L hL)[k] =
  subdividePt t L hL k (by rw [subdivideList_length] at hk; exact hk) := by
 simp only [subdivideList, List.getElem_ofFn]
lemma subdivideList_reverse (t : ℝ) (L : List Pt) (hL : 2 ≤ L.length) :
 (subdivideList t L hL).reverse = subdivideList t L.reverse (by simpa using hL) := by
 apply List.ext_getElem
 · simp only [List.length_reverse, subdivideList_length]
 · intro k hk1 hk2
   have hk : k < L.length + 2 := by rw [subdivideList_length, List.length_reverse] at hk2; exact hk2
   rw [List.getElem_reverse, subdivideList_getElem, subdivideList_getElem]
   unfold subdividePt
   have hrevlen : L.reverse.length = L.length := List.length_reverse
   have hsublen : (subdivideList t L hL).length = L.length + 2 := subdivideList_length t L hL
   split_ifs <;> simp only [List.getElem_reverse] at *
   all_goals first
    | omega
    | (congr 1; omega)
    | (congr 1 <;> (congr 1; omega))
def subParentIdx (m i : ℕ) : ℕ :=
 if i = 0 then 0 else if i = m then m - 2 else i - 1
lemma subParentIdx_lt {m i : ℕ} (hm : 2 ≤ m) (hi : i + 1 < m + 2) :
 subParentIdx m i + 1 < m := by
 unfold subParentIdx; split_ifs <;> omega
def subSegParams (t : ℝ) (m i : ℕ) : ℝ × ℝ :=
 if i = 0 then (0, t)
 else if i = m then (1 - t, 1)
 else if m = 2 then (t, 1 - t)
 else if i = 1 then (t, 1)
 else if i = m - 1 then (0, 1 - t)
 else (0, 1)
lemma subSegParams_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) {m i : ℕ} (_hm : 2 ≤ m)
 (_hi : i + 1 < m + 2) :
 let p := subSegParams t m i
 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
 unfold subSegParams
 split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩
lemma subdivide_seg_eq (t : ℝ) (L : List Pt) (hL : 2 ≤ L.length) (i : ℕ)
 (hi : i + 1 < L.length + 2) :
 let i₀ := subParentIdx L.length i
 let hi₀ : i₀ + 1 < L.length := subParentIdx_lt hL hi
 let p := subSegParams t L.length i
 (subdivideList t L hL)[i]'(by rw [subdivideList_length]; omega) =
  segPt (L[i₀]'(by omega)) (L[i₀ + 1]'hi₀) p.1 ∧
 (subdivideList t L hL)[i + 1]'(by rw [subdivideList_length]; omega) =
  segPt (L[i₀]'(by omega)) (L[i₀ + 1]'hi₀) p.2 := by
 intro i₀ hi₀ p
 rw [subdivideList_getElem, subdivideList_getElem]
 have hpi : ∀ k (hk : i₀ = k),
  L[i₀]'(by omega) = L[k]'(by omega) ∧ L[i₀ + 1]'hi₀ = L[k + 1]'(by omega) := by
  intro k hk; exact ⟨by congr 1, by congr 1; omega⟩
 by_cases h0 : i = 0
 · subst h0
   have hi0 : i₀ = 0 := by simp [i₀, subParentIdx]
   have hp : p = (0, t) := by simp [p, subSegParams]
   obtain ⟨e1, e2⟩ := hpi 0 hi0
   rw [e1, e2, hp]; unfold subdividePt
   simp [segPt_zero]
 · by_cases hm : i = L.length
   · subst hm
     have hi0 : i₀ = L.length - 2 := by simp [i₀, subParentIdx, h0]
     have hp : p = (1 - t, 1) := by simp [p, subSegParams, h0]
     obtain ⟨e1, e2⟩ := hpi (L.length - 2) hi0
     rw [e1, e2, hp]; unfold subdividePt
     have hne1 : L.length ≠ 1 := by omega
     have hne0' : L.length + 1 ≠ 0 := by omega
     have hne1' : L.length + 1 ≠ 1 := by omega
     have hnem' : L.length + 1 ≠ L.length := by omega
     simp only [h0, hne1, ↓reduceDIte, hne0', hne1', hnem', segPt_one]
     constructor
     · rw [← segPt_symm]; congr 1; congr 1; omega
     · congr 1; omega
   · by_cases hm2 : L.length = 2
     · have hi1 : i = 1 := by omega
       subst hi1
       have hi0 : i₀ = 0 := by simp [i₀, subParentIdx, hm2]
       have hp : p = (t, 1 - t) := by simp [p, subSegParams, hm2]
       obtain ⟨e1, e2⟩ := hpi 0 hi0
       rw [e1, e2, hp]; unfold subdividePt
       have hne0 : (2 : ℕ) ≠ 0 := by omega
       have hne1 : (2 : ℕ) ≠ 1 := by omega
       simp only [Nat.one_ne_zero, ↓reduceDIte, hne0, hne1, hm2]
       constructor
       · trivial
       · rw [← segPt_symm]
     · by_cases hi1 : i = 1
       · subst hi1
         have hi0 : i₀ = 0 := by simp [i₀, subParentIdx, hm]
         have hp : p = (t, 1) := by simp [p, subSegParams, hm, hm2]
         obtain ⟨e1, e2⟩ := hpi 0 hi0
         rw [e1, e2, hp]; unfold subdividePt
         have hne0 : (2 : ℕ) ≠ 0 := by omega
         have hne1 : (2 : ℕ) ≠ 1 := by omega
         have hne2 : (2 : ℕ) ≠ L.length := by omega
         have hne3 : (2 : ℕ) ≠ L.length + 1 := by omega
         simp [hne0, hne1, hne2, hne3, segPt_one]
       · by_cases him1 : i = L.length - 1
         · subst him1
           have hi0 : i₀ = L.length - 2 := by dsimp only [i₀, subParentIdx]; split_ifs <;> omega
           have hp : p = (0, 1 - t) := by simp [p, subSegParams, h0, hm, hm2, hi1]
           obtain ⟨e1, e2⟩ := hpi (L.length - 2) hi0
           rw [e1, e2, hp]; unfold subdividePt
           have hnm1 : L.length - 1 ≠ L.length + 1 := by omega
           have heq : L.length - 1 + 1 = L.length := by omega
           have hne0L : L.length ≠ 0 := by omega
           have hne1L : L.length ≠ 1 := by omega
           simp only [h0, hi1, hm, hnm1, heq, hne0L, hne1L, ↓reduceDIte, segPt_zero]
           constructor
           · trivial
           · rw [← segPt_symm]; congr 1; congr 1; omega
         · have hi0 : i₀ = i - 1 := by simp [i₀, subParentIdx, h0, hm]
           have hp : p = (0, 1) := by simp [p, subSegParams, h0, hm, hm2, hi1, him1]
           obtain ⟨e1, e2⟩ := hpi (i - 1) hi0
           rw [e1, e2, hp]; unfold subdividePt
           have hne1 : i ≠ L.length + 1 := by omega
           have hne0' : i + 1 ≠ 0 := by omega
           have hne1' : i + 1 ≠ 1 := by omega
           have hnem' : i + 1 ≠ L.length := by omega
           have hnem1' : i + 1 ≠ L.length + 1 := by omega
           simp only [h0, hi1, hm, hne1, ↓reduceDIte, hne0', hne1', hnem', hnem1',
            segPt_zero, segPt_one]
           constructor
           · trivial
           · congr 1; omega
def SubdivideOk {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (t : ℝ) : Prop :=
 0 < t ∧ t < 1 / 3 ∧
 ∀ (d₁ d₂ : G.Dart), d₁.edge ≠ d₂.edge →
  ∀ (i₀ : ℕ) (hi₀ : i₀ + 1 < (SD.pts d₁).length) (j₀ : ℕ) (hj₀ : j₀ + 1 < (SD.pts d₂).length),
   SegCross (SD.pts d₁)[i₀] (SD.pts d₁)[i₀ + 1] (SD.pts d₂)[j₀] (SD.pts d₂)[j₀ + 1] →
   let a := (SD.pts d₁)[i₀]
   let b := (SD.pts d₁)[i₀ + 1]
   let c := (SD.pts d₂)[j₀]
   let d := (SD.pts d₂)[j₀ + 1]
   (∀ r₁ s₁, ((r₁ = 0 ∧ s₁ = 1) ∨ (r₁ = t ∧ s₁ = 1) ∨ (r₁ = 0 ∧ s₁ = 1 - t) ∨ (r₁ = t ∧ s₁ = 1 - t)) →
    ∀ r₂ s₂, ((r₂ = 0 ∧ s₂ = 1) ∨ (r₂ = t ∧ s₂ = 1) ∨ (r₂ = 0 ∧ s₂ = 1 - t) ∨ (r₂ = t ∧ s₂ = 1 - t)) →
     SegCross (segPt a b r₁) (segPt a b s₁) (segPt c d r₂) (segPt c d s₂)) ∧
   segClosed a (segPt a b t) ∩ segClosed c d = ∅ ∧
   segClosed (segPt a b (1 - t)) b ∩ segClosed c d = ∅ ∧
   segClosed a b ∩ segClosed c (segPt c d t) = ∅ ∧
   segClosed a b ∩ segClosed (segPt c d (1 - t)) d = ∅
lemma subdivide_segClosed_subset {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
 (d : G.Dart) (i : ℕ) (hi : i + 1 < (subdivideList t (SD.pts d) (SD.pts_len d)).length) :
 let i₀ := subParentIdx (SD.pts d).length i
 let hi₀ : i₀ + 1 < (SD.pts d).length := subParentIdx_lt (SD.pts_len d) (by rw [subdivideList_length] at hi; exact hi)
 segClosed ((subdivideList t (SD.pts d) (SD.pts_len d))[i]'(by omega))
  ((subdivideList t (SD.pts d) (SD.pts_len d))[i + 1]'hi) ⊆
  segClosed ((SD.pts d)[i₀]'(by omega)) ((SD.pts d)[i₀ + 1]'hi₀) := by
 intro i₀ hi₀
 have hhi : i + 1 < (SD.pts d).length + 2 := by rw [subdivideList_length] at hi; exact hi
 obtain ⟨h1, h2⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) i hhi
 obtain ⟨hb1, hb2, hb3⟩ := subSegParams_bounds ht0 ht1 (SD.pts_len d) hhi
 rw [h1, h2]
 exact segClosed_subseg_subset _ _ hb1 (le_of_lt hb2) hb3
lemma subdivide_avoids_verts {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3)
 (d : G.Dart) (i : ℕ) (hi : i + 1 < (subdivideList t (SD.pts d) (SD.pts_len d)).length) (v : V) :
 let L' := subdivideList t (SD.pts d) (SD.pts_len d)
 (v ≠ d.fst ∧ v ≠ d.snd → SD.pos v ∉ segClosed L'[i] L'[i + 1]) ∧
 (0 < i → SD.pos d.fst ∉ segClosed L'[i] L'[i + 1]) ∧
 (i + 2 < L'.length → SD.pos d.snd ∉ segClosed L'[i] L'[i + 1]) := by
 intro L'
 have hhi : i + 1 < (SD.pts d).length + 2 := by rw [subdivideList_length] at hi; exact hi
 set i₀ := subParentIdx (SD.pts d).length i
 have hi₀ : i₀ + 1 < (SD.pts d).length := subParentIdx_lt (SD.pts_len d) hhi
 have hsub := subdivide_segClosed_subset SD ht0 ht1 d i hi
 obtain ⟨heq1, heq2⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) i hhi
 obtain ⟨hb1, hb2, hb3⟩ := subSegParams_bounds ht0 ht1 (SD.pts_len d) hhi
 have hav := SD.avoids_verts d i₀ hi₀ v
 refine ⟨fun hv hmem => hav.1 hv (hsub hmem), fun hi_pos hmem => ?_, fun hi_lt hmem => ?_⟩
 · by_cases hi0 : 0 < i₀
   · exact hav.2.1 hi0 (hsub hmem)
   · have hi0' : subParentIdx (SD.pts d).length i = 0 := by omega
     have hp_pos : 0 < (subSegParams t (SD.pts d).length i).1 := by
      unfold subSegParams; unfold subParentIdx at hi0'
      have hL := SD.pts_len d
      split_ifs at hi0' ⊢ <;> first | omega | linarith
     have hhead : SD.pos d.fst = (SD.pts d)[0]'(by have := SD.pts_len d; omega) := by have := SD.pts_head d; rw [List.head_eq_getElem_zero] at this; exact this.symm
     dsimp only [L'] at hmem; rw [heq1, heq2] at hmem
     rcases hmem with ⟨u, ⟨hu0, hu1⟩, huEq⟩
     rw [segPt_segPt] at huEq
     have h0eq : segPt ((SD.pts d)[i₀]'(by omega)) ((SD.pts d)[i₀ + 1]'hi₀) 0 = SD.pos d.fst := by rw [segPt_zero, hhead]; congr 1
     rw [← h0eq] at huEq
     have := segPt_inj_of_ne (SD.seg_ne d i₀ hi₀) huEq
     nlinarith
 · by_cases hi0 : i₀ + 2 < (SD.pts d).length
   · exact hav.2.2 hi0 (hsub hmem)
   · have hi0' : subParentIdx (SD.pts d).length i = (SD.pts d).length - 2 := by omega
     have hi_lt' : i < (SD.pts d).length := by dsimp only [L'] at hi_lt; rw [subdivideList_length] at hi_lt; omega
     have hp_lt : (subSegParams t (SD.pts d).length i).2 < 1 := by
      unfold subSegParams; unfold subParentIdx at hi0'
      have hL := SD.pts_len d
      split_ifs at hi0' ⊢ <;> first | omega | linarith
     have hlast : SD.pos d.snd = (SD.pts d)[(SD.pts d).length - 1]'(by have := SD.pts_len d; omega) := by
      have h1 := SD.pts_head d.symm
      rw [List.head_eq_getElem_zero] at h1
      have h2 : (SD.pts d.symm)[0]'(by have := SD.pts_len d.symm; omega) =
       (SD.pts d)[(SD.pts d).length - 1]'(by have := SD.pts_len d; omega) := by
       simp only [SD.pts_symm, List.getElem_reverse]
       congr 1
      exact h1.symm.trans h2
     dsimp only [L'] at hmem; rw [heq1, heq2] at hmem
     rcases hmem with ⟨u, ⟨hu0, hu1⟩, huEq⟩
     rw [segPt_segPt] at huEq
     have h1eq : segPt ((SD.pts d)[i₀]'(by omega)) ((SD.pts d)[i₀ + 1]'hi₀) 1 = SD.pos d.snd := by rw [segPt_one, hlast]; congr 1; omega
     rw [← h1eq] at huEq
     have := segPt_inj_of_ne (SD.seg_ne d i₀ hi₀) huEq
     nlinarith
lemma subdivide_stub_or_mid {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) {t : ℝ} (hok : SubdivideOk SD t)
 (d₁ d₂ : G.Dart) (hne : d₁.edge ≠ d₂.edge)
 (i : ℕ) (hi : i + 1 < (subdivideList t (SD.pts d₁) (SD.pts_len d₁)).length)
 (j : ℕ) (hj : j + 1 < (subdivideList t (SD.pts d₂) (SD.pts_len d₂)).length) :
 let L₁' := subdivideList t (SD.pts d₁) (SD.pts_len d₁)
 let L₂' := subdivideList t (SD.pts d₂) (SD.pts_len d₂)
 let i₀ := subParentIdx (SD.pts d₁).length i
 let j₀ := subParentIdx (SD.pts d₂).length j
 let hi₀ : i₀ + 1 < (SD.pts d₁).length := subParentIdx_lt (SD.pts_len d₁) (by rw [subdivideList_length] at hi; exact hi)
 let hj₀ : j₀ + 1 < (SD.pts d₂).length := subParentIdx_lt (SD.pts_len d₂) (by rw [subdivideList_length] at hj; exact hj)
 SegCross (SD.pts d₁)[i₀] (SD.pts d₁)[i₀ + 1] (SD.pts d₂)[j₀] (SD.pts d₂)[j₀ + 1] →
 if (i = 0 ∨ i + 2 = L₁'.length ∨ j = 0 ∨ j + 2 = L₂'.length) then
  segClosed L₁'[i] L₁'[i + 1] ∩ segClosed L₂'[j] L₂'[j + 1] = ∅
 else
  SegCross L₁'[i] L₁'[i + 1] L₂'[j] L₂'[j + 1] := by
 intro L₁' L₂' i₀ j₀ hi₀ hj₀ hcr
 have hhi : i + 1 < (SD.pts d₁).length + 2 := by rw [subdivideList_length] at hi; exact hi
 have hhj : j + 1 < (SD.pts d₂).length + 2 := by rw [subdivideList_length] at hj; exact hj
 obtain ⟨h1a, h1b⟩ := subdivide_seg_eq t (SD.pts d₁) (SD.pts_len d₁) i hhi
 obtain ⟨h2a, h2b⟩ := subdivide_seg_eq t (SD.pts d₂) (SD.pts_len d₂) j hhj
 have hq := hok.2.2 d₁ d₂ hne i₀ hi₀ j₀ hj₀ hcr
 split_ifs with hst
 · rcases hst with rfl | him | rfl | hjm
   · have hsub2 := subdivide_segClosed_subset SD hok.1 hok.2.1 d₂ j hj
     have hp1 : subSegParams t (SD.pts d₁).length 0 = (0, t) := by simp [subSegParams]
     dsimp only [L₁', L₂'] at hsub2 ⊢
     rw [h1a, h1b, hp1, segPt_zero]
     exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_right _ hsub2).trans (subset_of_eq hq.2.1))
   · have him' : i = (SD.pts d₁).length := by dsimp only [L₁'] at him; rw [subdivideList_length] at him; omega
     have hsub2 := subdivide_segClosed_subset SD hok.1 hok.2.1 d₂ j hj
     have hp1 : subSegParams t (SD.pts d₁).length i = (1 - t, 1) := by unfold subSegParams; have := SD.pts_len d₁; split_ifs <;> first | (exfalso; omega) | rfl
     dsimp only [L₁', L₂'] at hsub2 ⊢
     rw [h1a, h1b, hp1, segPt_one]
     exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_right _ hsub2).trans (subset_of_eq hq.2.2.1))
   · have hsub1 := subdivide_segClosed_subset SD hok.1 hok.2.1 d₁ i hi
     have hp2 : subSegParams t (SD.pts d₂).length 0 = (0, t) := by simp [subSegParams]
     dsimp only [L₁', L₂'] at hsub1 ⊢
     rw [h2a, h2b, hp2, segPt_zero]
     exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_left _ hsub1).trans (subset_of_eq hq.2.2.2.1))
   · have hjm' : j = (SD.pts d₂).length := by dsimp only [L₂'] at hjm; rw [subdivideList_length] at hjm; omega
     have hsub1 := subdivide_segClosed_subset SD hok.1 hok.2.1 d₁ i hi
     have hp2 : subSegParams t (SD.pts d₂).length j = (1 - t, 1) := by unfold subSegParams; have := SD.pts_len d₂; split_ifs <;> first | (exfalso; omega) | rfl
     dsimp only [L₁', L₂'] at hsub1 ⊢
     rw [h2a, h2b, hp2, segPt_one]
     exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_left _ hsub1).trans (subset_of_eq hq.2.2.2.2))
 · push Not at hst
   have hi1 : 1 ≤ i := by omega
   have hi2 : i < (SD.pts d₁).length := by
    have hlen1 : L₁'.length = (SD.pts d₁).length + 2 := subdivideList_length t _ _
    omega
   have hj1 : 1 ≤ j := by omega
   have hj2 : j < (SD.pts d₂).length := by
    have hlen2 : L₂'.length = (SD.pts d₂).length + 2 := subdivideList_length t _ _
    omega
   have hmid : ∀ m k, 2 ≤ m → 1 ≤ k → k < m →
    let p := subSegParams t m k
    (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = t ∧ p.2 = 1) ∨ (p.1 = 0 ∧ p.2 = 1 - t) ∨ (p.1 = t ∧ p.2 = 1 - t) := by
    intro m k hm h1 h2; unfold subSegParams; split_ifs <;> simp_all <;> omega
   dsimp only [L₁', L₂']
   rw [h1a, h1b, h2a, h2b]
   exact hq.1 _ _ (hmid _ _ (SD.pts_len d₁) hi1 hi2) _ _ (hmid _ _ (SD.pts_len d₂) hj1 hj2)
noncomputable def subdivideDrawing {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (t : ℝ) (hok : SubdivideOk SD t) : SignedPolyDrawing G where
 pos := SD.pos
 pos_inj := SD.pos_inj
 pts := fun d => subdivideList t (SD.pts d) (SD.pts_len d)
 pts_symm := fun d => by
  rw [subdivideList_reverse]
  congr 1
  exact SD.pts_symm d
 pts_len := fun d => by rw [subdivideList_length]; have := SD.pts_len d; omega
 pts_head := fun d => by
  rw [List.head_eq_getElem_zero, subdivideList_getElem]
  simp only [subdividePt, ↓reduceDIte]
  have := SD.pts_head d; rwa [List.head_eq_getElem_zero] at this
 seg_ne := fun d i hi => by
  have hhi : i + 1 < (SD.pts d).length + 2 := by rw [subdivideList_length] at hi; exact hi
  obtain ⟨h1, h2⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) i hhi
  obtain ⟨_, hlt, _⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d) hhi
  rw [h1, h2]
  intro hEq
  have := segPt_inj_of_ne (SD.seg_ne d _ (subParentIdx_lt (SD.pts_len d) hhi)) hEq
  linarith
 consec_meet := fun d i hi => by
  have hhi2 : i + 2 < (SD.pts d).length + 2 := by rw [subdivideList_length] at hi; exact hi
  have hhi1 : i + 1 < (SD.pts d).length + 2 := by omega
  obtain ⟨h1a, h1b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) i hhi1
  obtain ⟨h2a, h2b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) (i + 1) hhi2
  obtain ⟨ha1, ha2, ha3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d) hhi1
  obtain ⟨hb1, hb2, hb3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d) hhi2
  set i₀ := subParentIdx (SD.pts d).length i
  set j₀ := subParentIdx (SD.pts d).length (i + 1)
  have hi₀ : i₀ + 1 < (SD.pts d).length := subParentIdx_lt (SD.pts_len d) hhi1
  have hj₀ : j₀ + 1 < (SD.pts d).length := subParentIdx_lt (SD.pts_len d) hhi2
  by_cases hsame : i₀ = j₀
  · have hpEq : (subSegParams t (SD.pts d).length i).2 = (subSegParams t (SD.pts d).length (i + 1)).1 := by
     have hL := SD.pts_len d
     dsimp only [i₀, j₀, subParentIdx] at hsame
     unfold subSegParams
     split_ifs at hsame ⊢ <;> first | (exfalso; omega) | rfl
    rw [h1a, h1b, h2b]
    have h2b' : segPt ((SD.pts d)[j₀]'(by omega)) ((SD.pts d)[j₀ + 1]'hj₀) (subSegParams t (SD.pts d).length (i + 1)).2 =
     segPt ((SD.pts d)[i₀]'(by omega)) ((SD.pts d)[i₀ + 1]'hi₀) (subSegParams t (SD.pts d).length (i + 1)).2 := by
     congr 1 <;> simp [hsame]
    rw [h2b']
    exact segMeetAt_subseg_consec (SD.seg_ne d i₀ hi₀) (le_of_lt ha2) (by rw [hpEq]; exact le_of_lt hb2)
  · have hj_succ : j₀ = i₀ + 1 := by
     dsimp only [i₀, j₀, subParentIdx] at hsame ⊢; have hL := SD.pts_len d
     split_ifs at hsame ⊢ <;> omega
    have hmid_pt : (subdivideList t (SD.pts d) (SD.pts_len d))[i + 1]'(by omega) = (SD.pts d)[i₀ + 1]'hi₀ := by
     have hp1 : (subSegParams t (SD.pts d).length i).2 = 1 := by
      have hL := SD.pts_len d
      dsimp only [i₀, j₀, subParentIdx] at hsame
      unfold subSegParams
      split_ifs at hsame ⊢ <;> first | (exfalso; omega) | rfl
     rw [h1b, hp1, segPt_one]
    have hsub1 := subdivide_segClosed_subset SD hok.1 hok.2.1 d i (by rw [subdivideList_length]; omega)
    have hsub2 := subdivide_segClosed_subset SD hok.1 hok.2.1 d (i + 1) hi
    have hcon := SD.consec_meet d i₀ (by omega)
    rintro x ⟨hx1, hx2⟩
    have hx1' := hsub1 hx1
    have hx2' := hsub2 hx2
    have hx2'' : x ∈ segClosed ((SD.pts d)[i₀ + 1]'hi₀) ((SD.pts d)[i₀ + 2]'(by omega)) := by
     have he1 : (SD.pts d)[j₀]'(by omega) = (SD.pts d)[i₀ + 1]'hi₀ := by congr 1
     have he2 : (SD.pts d)[j₀ + 1]'hj₀ = (SD.pts d)[i₀ + 2]'(by omega) := by congr 1; omega
     rw [← he1, ← he2]; exact hx2'
    rw [hmid_pt]
    exact hcon ⟨hx1', hx2''⟩
 self_disj := fun d i j hi hj hij => by
  have hhi : i + 1 < (SD.pts d).length + 2 := by rw [subdivideList_length] at hi; exact hi
  have hhj : j + 1 < (SD.pts d).length + 2 := by rw [subdivideList_length] at hj; exact hj
  set i₀ := subParentIdx (SD.pts d).length i
  set j₀ := subParentIdx (SD.pts d).length j
  have hi₀ : i₀ + 1 < (SD.pts d).length := subParentIdx_lt (SD.pts_len d) hhi
  have hj₀ : j₀ + 1 < (SD.pts d).length := subParentIdx_lt (SD.pts_len d) hhj
  have hsub1 := subdivide_segClosed_subset SD hok.1 hok.2.1 d i hi
  have hsub2 := subdivide_segClosed_subset SD hok.1 hok.2.1 d j hj
  by_cases h1 : i₀ + 1 < j₀
  · exact Set.eq_empty_of_subset_empty
     ((Set.inter_subset_inter hsub1 hsub2).trans (subset_of_eq (SD.self_disj d i₀ j₀ hi₀ hj₀ h1)))
  · by_cases h2 : i₀ = j₀
    · obtain ⟨h1a, h1b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) i hhi
      obtain ⟨h2a, h2b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) j hhj
      have hL2 : (SD.pts d).length = 2 ∧ i = 0 ∧ j = 2 := by
       dsimp only [i₀, j₀, subParentIdx] at h2; have hL := SD.pts_len d
       split_ifs at h2 <;> omega
      rcases hL2 with ⟨hL2, rfl, rfl⟩
      have hp1 : subSegParams t (SD.pts d).length 0 = (0, t) := by simp [subSegParams]
      have hp2 : subSegParams t (SD.pts d).length 2 = (1 - t, 1) := by simp [subSegParams, hL2]
      rw [h1a, h1b, h2a, h2b, hp1, hp2]
      have heq_idx : j₀ = i₀ := h2.symm
      have h2a' : segPt ((SD.pts d)[j₀]'(by omega)) ((SD.pts d)[j₀ + 1]'hj₀) (1 - t) =
       segPt ((SD.pts d)[i₀]'(by omega)) ((SD.pts d)[i₀ + 1]'hi₀) (1 - t) := by
       congr 1 <;> simp [heq_idx]
      have h2b' : segPt ((SD.pts d)[j₀]'(by omega)) ((SD.pts d)[j₀ + 1]'hj₀) 1 =
       segPt ((SD.pts d)[i₀]'(by omega)) ((SD.pts d)[i₀ + 1]'hi₀) 1 := by
       congr 1 <;> simp [heq_idx]
      rw [h2a', h2b']
      exact segClosed_subseg_disj (SD.seg_ne d i₀ hi₀) (le_of_lt hok.1) (by linarith [hok.2.1]) (by linarith [hok.1, hok.2.1])
    · have hj_succ : j₀ = i₀ + 1 := by
       dsimp only [i₀, j₀, subParentIdx] at h1 h2 ⊢; have hL := SD.pts_len d
       split_ifs at h1 h2 ⊢ <;> omega
      have hcon := SD.consec_meet d i₀ (by omega)
      have hor : (subSegParams t (SD.pts d).length i).2 < 1 ∨
       0 < (subSegParams t (SD.pts d).length j).1 := by
       have hL := SD.pts_len d
       dsimp only [i₀, j₀, subParentIdx] at hj_succ
       unfold subSegParams
       split_ifs at hj_succ ⊢ <;> first | omega | (left; linarith [hok.1, hok.2.1]) | (right; linarith [hok.1, hok.2.1])
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx1 hx2
      have hx1' := hsub1 hx1
      have hx2' : x ∈ segClosed ((SD.pts d)[i₀ + 1]'hi₀) ((SD.pts d)[i₀ + 2]'(by omega)) := by
       have he1 : (SD.pts d)[j₀]'(by omega) = (SD.pts d)[i₀ + 1]'hi₀ := by congr 1
       have he2 : (SD.pts d)[j₀ + 1]'hj₀ = (SD.pts d)[i₀ + 2]'(by omega) := by congr 1; omega
       rw [← he1, ← he2]; exact hsub2 hx2
      have hxeq : x = (SD.pts d)[i₀ + 1]'hi₀ := by simpa using hcon ⟨hx1', hx2'⟩
      rcases hor with hs_lt | hr_pos
      · obtain ⟨h1a, h1b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) i hhi
        obtain ⟨hb1, hb2, hb3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d) hhi
        rw [h1a, h1b] at hx1
        rcases hx1 with ⟨u, ⟨hu0, hu1⟩, huEq⟩
        rw [segPt_segPt] at huEq
        have h1pt : segPt ((SD.pts d)[i₀]'(by omega)) ((SD.pts d)[i₀ + 1]'hi₀) 1 = x := by rw [segPt_one, hxeq]
        rw [← h1pt] at huEq
        have := segPt_inj_of_ne (SD.seg_ne d i₀ hi₀) huEq
        nlinarith
      · obtain ⟨h2a, h2b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) j hhj
        obtain ⟨hb1, hb2, hb3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d) hhj
        rw [h2a, h2b] at hx2
        rcases hx2 with ⟨u, ⟨hu0, hu1⟩, huEq⟩
        rw [segPt_segPt] at huEq
        have h0pt : segPt ((SD.pts d)[j₀]'(by omega)) ((SD.pts d)[j₀ + 1]'hj₀) 0 = x := by rw [segPt_zero, hxeq]; congr 1
        rw [← h0pt] at huEq
        have := segPt_inj_of_ne (SD.seg_ne d j₀ hj₀) huEq
        nlinarith
 avoids_verts := subdivide_avoids_verts SD hok.1 hok.2.1
 inter_good := fun d₁ d₂ hne i hi j hj => by
  have hhi : i + 1 < (SD.pts d₁).length + 2 := by rw [subdivideList_length] at hi; exact hi
  have hhj : j + 1 < (SD.pts d₂).length + 2 := by rw [subdivideList_length] at hj; exact hj
  set i₀ := subParentIdx (SD.pts d₁).length i
  set j₀ := subParentIdx (SD.pts d₂).length j
  have hi₀ : i₀ + 1 < (SD.pts d₁).length := subParentIdx_lt (SD.pts_len d₁) hhi
  have hj₀ : j₀ + 1 < (SD.pts d₂).length := subParentIdx_lt (SD.pts_len d₂) hhj
  rcases SD.inter_good d₁ d₂ hne i₀ hi₀ j₀ hj₀ with hsub | hcr
  · left
    exact (Set.inter_subset_inter (subdivide_segClosed_subset SD hok.1 hok.2.1 d₁ i hi)
     (subdivide_segClosed_subset SD hok.1 hok.2.1 d₂ j hj)).trans hsub
  · have hsm := subdivide_stub_or_mid SD hok d₁ d₂ hne i hi j hj hcr
    split_ifs at hsm
    · left; rw [hsm]; exact empty_subset _
    · right; exact hsm
 sign := SD.sign
 exit_dx_ne := fun d => by
  rw [subdivideList_getElem]
  simp only [subdividePt, Nat.one_ne_zero, ↓reduceDIte, segPt]
  have hhead : SD.pos d.fst = (SD.pts d)[0]'(by have := SD.pts_len d; omega) := by have := SD.pts_head d; rw [List.head_eq_getElem_zero] at this; exact this.symm
  have hdx := SD.exit_dx_ne d
  rw [hhead] at hdx ⊢
  intro hEq
  have : t * (((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1 -
   ((SD.pts d)[0]'(by have := SD.pts_len d; omega)).1) = 0 := by linarith
  exact hdx (by linarith [(mul_eq_zero.mp this).resolve_left (ne_of_gt hok.1)])
 distinct_exit_slopes := fun d₁ d₂ hfst hne => by
  rw [subdivideList_getElem, subdivideList_getElem]
  simp only [subdividePt, Nat.one_ne_zero, ↓reduceDIte]
  have hhead1 : SD.pos d₁.fst = (SD.pts d₁)[0]'(by have := SD.pts_len d₁; omega) := by have := SD.pts_head d₁; rw [List.head_eq_getElem_zero] at this; exact this.symm
  have hhead2 : SD.pos d₁.fst = (SD.pts d₂)[0]'(by have := SD.pts_len d₂; omega) := by rw [hfst]; have := SD.pts_head d₂; rw [List.head_eq_getElem_zero] at this; exact this.symm
  have h1 : sub2 (segPt ((SD.pts d₁)[0]'(by have := SD.pts_len d₁; omega))
   ((SD.pts d₁)[1]'(by have := SD.pts_len d₁; omega)) t) (SD.pos d₁.fst) =
   smul2 t (sub2 ((SD.pts d₁)[1]'(by have := SD.pts_len d₁; omega)) (SD.pos d₁.fst)) := by
   rw [← hhead1]; ext <;> simp [sub2, segPt, smul2] <;> ring
  have h2 : sub2 (segPt ((SD.pts d₂)[0]'(by have := SD.pts_len d₂; omega))
   ((SD.pts d₂)[1]'(by have := SD.pts_len d₂; omega)) t) (SD.pos d₁.fst) =
   smul2 t (sub2 ((SD.pts d₂)[1]'(by have := SD.pts_len d₂; omega)) (SD.pos d₁.fst)) := by
   rw [← hhead2]; ext <;> simp [sub2, segPt, smul2] <;> ring
  have hside1 : ((SD.pos d₁.fst).1 < (segPt ((SD.pts d₁)[0]'(by have := SD.pts_len d₁; omega))
   ((SD.pts d₁)[1]'(by have := SD.pts_len d₁; omega)) t).1) ↔
   ((SD.pos d₁.fst).1 < ((SD.pts d₁)[1]'(by have := SD.pts_len d₁; omega)).1) := by
   rw [← hhead1]; simp only [segPt]
   have := hok.1; constructor <;> intro h <;> nlinarith
  have hside2 : ((SD.pos d₁.fst).1 < (segPt ((SD.pts d₂)[0]'(by have := SD.pts_len d₂; omega))
   ((SD.pts d₂)[1]'(by have := SD.pts_len d₂; omega)) t).1) ↔
   ((SD.pos d₁.fst).1 < ((SD.pts d₂)[1]'(by have := SD.pts_len d₂; omega)).1) := by
   rw [← hhead2]; simp only [segPt]
   have := hok.1; constructor <;> intro h <;> nlinarith
  intro hiff
  rw [h1, h2]
  have hcr : cross2 (smul2 t (sub2 ((SD.pts d₁)[1]'(by have := SD.pts_len d₁; omega)) (SD.pos d₁.fst)))
   (smul2 t (sub2 ((SD.pts d₂)[1]'(by have := SD.pts_len d₂; omega)) (SD.pos d₁.fst))) =
   t ^ 2 * cross2 (sub2 ((SD.pts d₁)[1]'(by have := SD.pts_len d₁; omega)) (SD.pos d₁.fst))
    (sub2 ((SD.pts d₂)[1]'(by have := SD.pts_len d₂; omega)) (SD.pos d₁.fst)) := by
   simp [cross2, smul2]; ring
  rw [hcr]
  exact mul_ne_zero (ne_of_gt (sq_pos_of_pos hok.1))
   (SD.distinct_exit_slopes d₁ d₂ hfst hne (hside1.symm.trans (hiff.trans hside2)))
 sign_compat := fun d => by
  have hside : ∀ e : G.Dart,
   ((SD.pos e.fst).1 < ((subdivideList t (SD.pts e) (SD.pts_len e))[1]'(by rw [subdivideList_length]; have := SD.pts_len e; omega)).1) ↔
   ((SD.pos e.fst).1 < ((SD.pts e)[1]'(by have := SD.pts_len e; omega)).1) := by
   intro e
   rw [subdivideList_getElem]
   simp only [subdividePt, Nat.one_ne_zero, ↓reduceDIte, segPt]
   have hhead : SD.pos e.fst = (SD.pts e)[0]'(by have := SD.pts_len e; omega) := by have := SD.pts_head e; rw [List.head_eq_getElem_zero] at this; exact this.symm
   rw [← hhead]
   have := hok.1; constructor <;> intro h <;> nlinarith
  have h1 : decide ((SD.pos d.fst).1 < ((subdivideList t (SD.pts d) (SD.pts_len d))[1]'(by rw [subdivideList_length]; have := SD.pts_len d; omega)).1) =
   decide ((SD.pos d.fst).1 < ((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1) :=
   Bool.eq_iff_iff.mpr (by simpa using hside d)
  have h2 : decide ((SD.pos d.snd).1 < ((subdivideList t (SD.pts d.symm) (SD.pts_len d.symm))[1]'(by rw [subdivideList_length]; have := SD.pts_len d.symm; omega)).1) =
   decide ((SD.pos d.snd).1 < ((SD.pts d.symm)[1]'(by have := SD.pts_len d.symm; omega)).1) :=
   Bool.eq_iff_iff.mpr (by simpa using hside d.symm)
  dsimp only
  rw [h1, h2]
  exact SD.sign_compat d
 non_shared_disj_or_cross := fun d₁ d₂ hne i hi j hj hns => by
  have hhi : i + 1 < (SD.pts d₁).length + 2 := by rw [subdivideList_length] at hi; exact hi
  have hhj : j + 1 < (SD.pts d₂).length + 2 := by rw [subdivideList_length] at hj; exact hj
  set i₀ := subParentIdx (SD.pts d₁).length i
  set j₀ := subParentIdx (SD.pts d₂).length j
  have hi₀ : i₀ + 1 < (SD.pts d₁).length := subParentIdx_lt (SD.pts_len d₁) hhi
  have hj₀ : j₀ + 1 < (SD.pts d₂).length := subParentIdx_lt (SD.pts_len d₂) hhj
  by_cases hcr : SegCross ((SD.pts d₁)[i₀]'(by omega)) ((SD.pts d₁)[i₀ + 1]'hi₀)
   ((SD.pts d₂)[j₀]'(by omega)) ((SD.pts d₂)[j₀ + 1]'hj₀)
  · have hsm := subdivide_stub_or_mid SD hok d₁ d₂ hne i hi j hj hcr
    split_ifs at hsm
    · exact Or.inl hsm
    · exact Or.inr hsm
  · left
    rcases SD.inter_good d₁ d₂ hne i₀ hi₀ j₀ hj₀ with hsub | hcr'
    · ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx1 hx2
      obtain ⟨v, hv⟩ := hsub ⟨subdivide_segClosed_subset SD hok.1 hok.2.1 d₁ i hi hx1,
       subdivide_segClosed_subset SD hok.1 hok.2.1 d₂ j hj hx2⟩
      subst hv
      have hav1 := subdivide_avoids_verts SD hok.1 hok.2.1 d₁ i hi v
      have hav2 := subdivide_avoids_verts SD hok.1 hok.2.1 d₂ j hj v
      by_cases hv1 : v = d₁.fst
      · subst hv1
        have hi0' : i = 0 := by by_contra hne0; exact hav1.2.1 (by omega) hx1
        by_cases hv2 : d₁.fst = d₂.fst
        · have hj0' : j = 0 := by by_contra hne0; rw [hv2] at hx2; exact hav2.2.1 (by omega) hx2
          exact hns (Or.inl ⟨hi0', hj0', hv2⟩)
        · by_cases hv2' : d₁.fst = d₂.snd
          · have hjm' : j + 2 = (subdivideList t (SD.pts d₂) (SD.pts_len d₂)).length := by
             by_contra hnem; rw [hv2'] at hx2; exact hav2.2.2 (by omega) hx2
            exact hns (Or.inr (Or.inl ⟨hi0', hjm', hv2'⟩))
          · exact hav2.1 ⟨hv2, hv2'⟩ hx2
      · by_cases hv1' : v = d₁.snd
        · subst hv1'
          have him' : i + 2 = (subdivideList t (SD.pts d₁) (SD.pts_len d₁)).length := by by_contra hnem; exact hav1.2.2 (by omega) hx1
          by_cases hv2 : d₁.snd = d₂.fst
          · have hj0' : j = 0 := by by_contra hne0; rw [hv2] at hx2; exact hav2.2.1 (by omega) hx2
            exact hns (Or.inr (Or.inr (Or.inl ⟨him', hj0', hv2⟩)))
          · by_cases hv2' : d₁.snd = d₂.snd
            · have hjm' : j + 2 = (subdivideList t (SD.pts d₂) (SD.pts_len d₂)).length := by
               by_contra hnem; rw [hv2'] at hx2; exact hav2.2.2 (by omega) hx2
              exact hns (Or.inr (Or.inr (Or.inr ⟨him', hjm', hv2'⟩)))
            · exact hav2.1 ⟨hv2, hv2'⟩ hx2
        · exact hav1.1 ⟨hv1, hv1'⟩ hx1
    · exact (hcr hcr').elim
lemma subdivideDrawing_no_stub {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (t : ℝ) (hok : SubdivideOk SD t)
 (d₁ d₂ : G.Dart) (hne : d₁.edge ≠ d₂.edge)
 (i : ℕ) (hi : i + 1 < ((subdivideDrawing SD t hok).pts d₁).length)
 (j : ℕ) (hj : j + 1 < ((subdivideDrawing SD t hok).pts d₂).length)
 (hst : i = 0 ∨ i + 2 = ((subdivideDrawing SD t hok).pts d₁).length ∨
  j = 0 ∨ j + 2 = ((subdivideDrawing SD t hok).pts d₂).length) :
 ¬ SegCross ((subdivideDrawing SD t hok).pts d₁)[i] ((subdivideDrawing SD t hok).pts d₁)[i + 1]
  ((subdivideDrawing SD t hok).pts d₂)[j] ((subdivideDrawing SD t hok).pts d₂)[j + 1] := by
 intro hsc
 have hpts : ∀ d, (subdivideDrawing SD t hok).pts d = subdivideList t (SD.pts d) (SD.pts_len d) :=
  fun _ => rfl
 have hhi : i + 1 < (SD.pts d₁).length + 2 := by have := hi; rw [hpts, subdivideList_length] at this; exact this
 have hhj : j + 1 < (SD.pts d₂).length + 2 := by have := hj; rw [hpts, subdivideList_length] at this; exact this
 obtain ⟨h1a, h1b⟩ := subdivide_seg_eq t (SD.pts d₁) (SD.pts_len d₁) i hhi
 obtain ⟨h2a, h2b⟩ := subdivide_seg_eq t (SD.pts d₂) (SD.pts_len d₂) j hhj
 obtain ⟨ha1, ha2, ha3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d₁) hhi
 obtain ⟨hb1, hb2, hb3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d₂) hhj
 have hsc' : SegCross
  ((subdivideList t (SD.pts d₁) (SD.pts_len d₁))[i]'(by rw [subdivideList_length]; omega))
  ((subdivideList t (SD.pts d₁) (SD.pts_len d₁))[i + 1]'(by rw [subdivideList_length]; omega))
  ((subdivideList t (SD.pts d₂) (SD.pts_len d₂))[j]'(by rw [subdivideList_length]; omega))
  ((subdivideList t (SD.pts d₂) (SD.pts_len d₂))[j + 1]'(by rw [subdivideList_length]; omega)) := hsc
 rw [h1a, h1b, h2a, h2b] at hsc'
 have hcr0 := segCross_of_subseg ha1 ha2 ha3 hb1 hb2 hb3 hsc'
 have hsm := subdivide_stub_or_mid SD hok d₁ d₂ hne i hi j hj hcr0
 have hst' : i = 0 ∨ i + 2 = (subdivideList t (SD.pts d₁) (SD.pts_len d₁)).length ∨
  j = 0 ∨ j + 2 = (subdivideList t (SD.pts d₂) (SD.pts_len d₂)).length := hst
 rw [if_pos hst'] at hsm
 exact not_segCross_of_disjoint hsm hsc
lemma subdivideDrawing_col_start {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (t : ℝ) (hok : SubdivideOk SD t) (d : G.Dart) :
 unitDir (((subdivideDrawing SD t hok).pts d)[0]'(by have := (subdivideDrawing SD t hok).pts_len d; omega))
  (((subdivideDrawing SD t hok).pts d)[1]'(by have := (subdivideDrawing SD t hok).pts_len d; omega)) =
 unitDir (((subdivideDrawing SD t hok).pts d)[1]'(by have := (subdivideDrawing SD t hok).pts_len d; omega))
  (((subdivideDrawing SD t hok).pts d)[2]'(by
   change 2 < (subdivideList t (SD.pts d) (SD.pts_len d)).length
   rw [subdivideList_length]; have := SD.pts_len d; omega)) := by
 have hhi0 : 0 + 1 < (SD.pts d).length + 2 := by have := SD.pts_len d; omega
 have hhi1 : 1 + 1 < (SD.pts d).length + 2 := by have := SD.pts_len d; omega
 obtain ⟨h0a, h0b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) 0 hhi0
 obtain ⟨_, h1b⟩ := subdivide_seg_eq t (SD.pts d) (SD.pts_len d) 1 hhi1
 have hp0 : subSegParams t (SD.pts d).length 0 = (0, t) := by simp [subSegParams]
 have hi0 : subParentIdx (SD.pts d).length 0 = 0 := by simp [subParentIdx]
 have hi1 : subParentIdx (SD.pts d).length 1 = 0 := by unfold subParentIdx; have := SD.pts_len d; split_ifs <;> omega
 obtain ⟨_, hlt1, _⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d) hhi1
 have hp1_fst : (subSegParams t (SD.pts d).length 1).1 = t := by
  unfold subSegParams; have hL := SD.pts_len d
  have h1 : (1 : ℕ) ≠ 0 := by omega
  have h2 : (1 : ℕ) ≠ (SD.pts d).length := by omega
  simp only [h1, h2, ↓reduceIte]
  split_ifs <;> rfl
 change unitDir
  ((subdivideList t (SD.pts d) (SD.pts_len d))[0]'(by rw [subdivideList_length]; omega))
  ((subdivideList t (SD.pts d) (SD.pts_len d))[1]'(by rw [subdivideList_length]; omega)) =
  unitDir
  ((subdivideList t (SD.pts d) (SD.pts_len d))[1]'(by rw [subdivideList_length]; omega))
  ((subdivideList t (SD.pts d) (SD.pts_len d))[2]'(by rw [subdivideList_length]; omega))
 rw [h0a, h0b, h1b]
 simp only [hi0, hi1, hp0]
 have hu0 : unitDir (segPt ((SD.pts d)[0]'(by have := SD.pts_len d; omega))
  ((SD.pts d)[0 + 1]'(by have := SD.pts_len d; omega)) 0)
  (segPt ((SD.pts d)[0]'(by have := SD.pts_len d; omega))
   ((SD.pts d)[0 + 1]'(by have := SD.pts_len d; omega)) t) =
  unitDir ((SD.pts d)[0]'(by have := SD.pts_len d; omega))
   ((SD.pts d)[0 + 1]'(by have := SD.pts_len d; omega)) :=
  unitDir_subseg (SD.seg_ne d 0 (by have := SD.pts_len d; omega)) hok.1
 have hu1 : unitDir (segPt ((SD.pts d)[0]'(by have := SD.pts_len d; omega))
  ((SD.pts d)[0 + 1]'(by have := SD.pts_len d; omega)) t)
  (segPt ((SD.pts d)[0]'(by have := SD.pts_len d; omega))
   ((SD.pts d)[0 + 1]'(by have := SD.pts_len d; omega)) (subSegParams t (SD.pts d).length 1).2) =
  unitDir ((SD.pts d)[0]'(by have := SD.pts_len d; omega))
   ((SD.pts d)[0 + 1]'(by have := SD.pts_len d; omega)) := by
  have hlt' : t < (subSegParams t (SD.pts d).length 1).2 := by linarith [hp1_fst, hlt1]
  exact unitDir_subseg (SD.seg_ne d 0 (by have := SD.pts_len d; omega)) hlt'
 rw [hu0, hu1]
open Classical in
lemma subdivideDrawing_degs {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (t : ℝ) (hok : SubdivideOk SD t) (v : V) :
 (subdivideDrawing SD t hok).leftDeg v = SD.leftDeg v ∧
 (subdivideDrawing SD t hok).rightDeg v = SD.rightDeg v := by
 have hpt1 : ∀ d : G.Dart, d.fst = v →
  (((subdivideDrawing SD t hok).pts d)[1]'(by have := (subdivideDrawing SD t hok).pts_len d; omega)).1 -
   (SD.pos v).1 =
  t * (((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1 - (SD.pos v).1) := by
  intro d hfst
  subst hfst
  have hlen : 1 < (subdivideList t (SD.pts d) (SD.pts_len d)).length := by rw [subdivideList_length]; have := SD.pts_len d; omega
  have heq : ((subdivideDrawing SD t hok).pts d)[1]'(by have := (subdivideDrawing SD t hok).pts_len d; omega) =
   (subdivideList t (SD.pts d) (SD.pts_len d))[1]'hlen := rfl
  rw [heq, subdivideList_getElem]
  simp only [subdividePt, Nat.one_ne_zero, ↓reduceDIte, segPt]
  have hhead : SD.pos d.fst = (SD.pts d)[0]'(by have := SD.pts_len d; omega) := by have := SD.pts_head d; rw [List.head_eq_getElem_zero] at this; exact this.symm
  rw [← hhead]; ring
 have ht0 := hok.1
 constructor
 · unfold SignedPolyDrawing.leftDeg
   congr 1; ext d
   simp only [Finset.mem_filter, Finset.mem_univ, true_and]
   constructor <;> rintro ⟨hfst, hlt⟩ <;> refine ⟨hfst, ?_⟩
   · have := hpt1 d hfst; change _ < (SD.pos v).1 at hlt; nlinarith
   · have := hpt1 d hfst
     change (((subdivideDrawing SD t hok).pts d)[1]'(by have := (subdivideDrawing SD t hok).pts_len d; omega)).1 < (SD.pos v).1
     nlinarith
 · unfold SignedPolyDrawing.rightDeg
   congr 1; ext d
   simp only [Finset.mem_filter, Finset.mem_univ, true_and]
   constructor <;> rintro ⟨hfst, hlt⟩ <;> refine ⟨hfst, ?_⟩
   · have := hpt1 d hfst; change (SD.pos v).1 < _ at hlt; nlinarith
   · have := hpt1 d hfst
     change (SD.pos v).1 < (((subdivideDrawing SD t hok).pts d)[1]'(by have := (subdivideDrawing SD t hok).pts_len d; omega)).1
     nlinarith
open Classical in
lemma subdivideDrawing_totalDartCross {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (t : ℝ) (hok : SubdivideOk SD t) :
 (subdivideDrawing SD t hok).toPolyDrawing.totalDartCross = SD.toPolyDrawing.totalDartCross := by
 unfold PolyDrawing.totalDartCross
 refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
 split_ifs with hne
 · unfold PolyDrawing.dartCrossCount
   have hlen1 : ((subdivideDrawing SD t hok).toPolyDrawing.pts d₁).length = (SD.toPolyDrawing.pts d₁).length + 2 :=
    subdivideList_length t _ _
   have hlen2 : ((subdivideDrawing SD t hok).toPolyDrawing.pts d₂).length = (SD.toPolyDrawing.pts d₂).length + 2 :=
    subdivideList_length t _ _
   have hd1_len : 2 ≤ (SD.toPolyDrawing.pts d₁).length := SD.pts_len d₁
   have hd2_len : 2 ≤ (SD.toPolyDrawing.pts d₂).length := SD.pts_len d₂
   refine Finset.card_bij (fun p hp =>
    (⟨p.1.1 - 1, by
     simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
     have hnot := fun hst => subdivideDrawing_no_stub SD t hok d₁ d₂ hne p.1.1
      (by have := p.1.2; omega) p.2.1 (by have := p.2.2; omega) hst hp
     have h1 : p.1.1 + 2 ≠ ((subdivideDrawing SD t hok).toPolyDrawing.pts d₁).length :=
      fun h => hnot (Or.inr (Or.inl h))
     have := p.1.2; omega⟩,
     ⟨p.2.1 - 1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hnot := fun hst => subdivideDrawing_no_stub SD t hok d₁ d₂ hne p.1.1
       (by have := p.1.2; omega) p.2.1 (by have := p.2.2; omega) hst hp
      have h2 : p.2.1 + 2 ≠ ((subdivideDrawing SD t hok).toPolyDrawing.pts d₂).length :=
       fun h => hnot (Or.inr (Or.inr (Or.inr h)))
      have := p.2.2; omega⟩)) ?_ ?_ ?_
   · intro p hp
     simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
     have hi_lt : p.1.1 + 1 < ((subdivideDrawing SD t hok).toPolyDrawing.pts d₁).length := by have := p.1.2; omega
     have hj_lt : p.2.1 + 1 < ((subdivideDrawing SD t hok).toPolyDrawing.pts d₂).length := by have := p.2.2; omega
     have hnotst : ¬ (p.1.1 = 0 ∨ p.1.1 + 2 = ((subdivideDrawing SD t hok).toPolyDrawing.pts d₁).length ∨
      p.2.1 = 0 ∨ p.2.1 + 2 = ((subdivideDrawing SD t hok).toPolyDrawing.pts d₂).length) :=
      fun hst => subdivideDrawing_no_stub SD t hok d₁ d₂ hne p.1.1 hi_lt p.2.1 hj_lt hst hp
     have hhi : p.1.1 + 1 < (SD.pts d₁).length + 2 := by change p.1.1 + 1 < (SD.toPolyDrawing.pts d₁).length + 2; omega
     have hhj : p.2.1 + 1 < (SD.pts d₂).length + 2 := by change p.2.1 + 1 < (SD.toPolyDrawing.pts d₂).length + 2; omega
     have hpi : subParentIdx (SD.pts d₁).length p.1.1 = p.1.1 - 1 := by
      change subParentIdx (SD.toPolyDrawing.pts d₁).length p.1.1 = p.1.1 - 1
      unfold subParentIdx; split_ifs <;> omega
     have hpj : subParentIdx (SD.pts d₂).length p.2.1 = p.2.1 - 1 := by
      change subParentIdx (SD.toPolyDrawing.pts d₂).length p.2.1 = p.2.1 - 1
      unfold subParentIdx; split_ifs <;> omega
     obtain ⟨h1a, h1b⟩ := subdivide_seg_eq t (SD.pts d₁) (SD.pts_len d₁) p.1.1 hhi
     obtain ⟨h2a, h2b⟩ := subdivide_seg_eq t (SD.pts d₂) (SD.pts_len d₂) p.2.1 hhj
     obtain ⟨ha1, ha2, ha3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d₁) hhi
     obtain ⟨hb1, hb2, hb3⟩ := subSegParams_bounds hok.1 hok.2.1 (SD.pts_len d₂) hhj
     have hp' : SegCross
      ((subdivideList t (SD.pts d₁) (SD.pts_len d₁))[p.1.1]'(by rw [subdivideList_length]; omega))
      ((subdivideList t (SD.pts d₁) (SD.pts_len d₁))[p.1.1 + 1]'(by rw [subdivideList_length]; omega))
      ((subdivideList t (SD.pts d₂) (SD.pts_len d₂))[p.2.1]'(by rw [subdivideList_length]; omega))
      ((subdivideList t (SD.pts d₂) (SD.pts_len d₂))[p.2.1 + 1]'(by rw [subdivideList_length]; omega)) := hp
     rw [h1a, h1b, h2a, h2b] at hp'
     have hcr := segCross_of_subseg ha1 ha2 ha3 hb1 hb2 hb3 hp'
     have he1 : (SD.pts d₁)[subParentIdx (SD.pts d₁).length p.1.1]'(by omega) = (SD.pts d₁)[p.1.1 - 1]'(by omega) := by congr 1
     have he2 : (SD.pts d₁)[subParentIdx (SD.pts d₁).length p.1.1 + 1]'(by omega) = (SD.pts d₁)[p.1.1 - 1 + 1]'(by omega) := by congr 1; omega
     have he3 : (SD.pts d₂)[subParentIdx (SD.pts d₂).length p.2.1]'(by omega) = (SD.pts d₂)[p.2.1 - 1]'(by omega) := by congr 1
     have he4 : (SD.pts d₂)[subParentIdx (SD.pts d₂).length p.2.1 + 1]'(by omega) = (SD.pts d₂)[p.2.1 - 1 + 1]'(by omega) := by congr 1; omega
     rw [← he1, ← he2, ← he3, ← he4]; exact hcr
   · intro p₁ hp₁ p₂ hp₂ hEq
     simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
     have hnot1 : ¬ (p₁.1.1 = 0 ∨ p₁.1.1 + 2 = ((subdivideDrawing SD t hok).toPolyDrawing.pts d₁).length ∨
      p₁.2.1 = 0 ∨ p₁.2.1 + 2 = ((subdivideDrawing SD t hok).toPolyDrawing.pts d₂).length) :=
      fun hst => subdivideDrawing_no_stub SD t hok d₁ d₂ hne p₁.1.1
       (by have := p₁.1.2; omega) p₁.2.1 (by have := p₁.2.2; omega) hst hp₁
     have hnot2 : ¬ (p₂.1.1 = 0 ∨ p₂.1.1 + 2 = ((subdivideDrawing SD t hok).toPolyDrawing.pts d₁).length ∨
      p₂.2.1 = 0 ∨ p₂.2.1 + 2 = ((subdivideDrawing SD t hok).toPolyDrawing.pts d₂).length) :=
      fun hst => subdivideDrawing_no_stub SD t hok d₁ d₂ hne p₂.1.1
       (by have := p₂.1.2; omega) p₂.2.1 (by have := p₂.2.2; omega) hst hp₂
     have h1 : p₁.1.1 - 1 = p₂.1.1 - 1 := congrArg (fun x => x.1.1) hEq
     have h2 : p₁.2.1 - 1 = p₂.2.1 - 1 := congrArg (fun x => x.2.1) hEq
     ext <;> omega
   · intro q hq
     simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
     have hq1 : q.1.1 + 1 < (SD.toPolyDrawing.pts d₁).length := by have := q.1.2; omega
     have hq2 : q.2.1 + 1 < (SD.toPolyDrawing.pts d₂).length := by have := q.2.2; omega
     have hi : q.1.1 + 1 < ((subdivideDrawing SD t hok).toPolyDrawing.pts d₁).length - 1 := by omega
     have hj : q.2.1 + 1 < ((subdivideDrawing SD t hok).toPolyDrawing.pts d₂).length - 1 := by omega
     refine ⟨(⟨q.1.1 + 1, hi⟩, ⟨q.2.1 + 1, hj⟩), ?_, by ext <;> simp⟩
     simp only [Finset.mem_filter, Finset.mem_univ, true_and]
     have hpi : subParentIdx (SD.pts d₁).length (q.1.1 + 1) = q.1.1 := by
      have h1 : q.1.1 + 1 ≠ 0 := by omega
      have h2 : q.1.1 + 1 ≠ (SD.pts d₁).length := by change q.1.1 + 1 ≠ (SD.toPolyDrawing.pts d₁).length; omega
      simp [subParentIdx, h1, h2]
     have hpj : subParentIdx (SD.pts d₂).length (q.2.1 + 1) = q.2.1 := by
      have h1 : q.2.1 + 1 ≠ 0 := by omega
      have h2 : q.2.1 + 1 ≠ (SD.pts d₂).length := by change q.2.1 + 1 ≠ (SD.toPolyDrawing.pts d₂).length; omega
      simp [subParentIdx, h1, h2]
     have hcr : SegCross
      ((SD.pts d₁)[subParentIdx (SD.pts d₁).length (q.1.1 + 1)]'(by rw [hpi]; exact Nat.lt_of_succ_lt hq1))
      ((SD.pts d₁)[subParentIdx (SD.pts d₁).length (q.1.1 + 1) + 1]'(by rw [hpi]; exact hq1))
      ((SD.pts d₂)[subParentIdx (SD.pts d₂).length (q.2.1 + 1)]'(by rw [hpj]; exact Nat.lt_of_succ_lt hq2))
      ((SD.pts d₂)[subParentIdx (SD.pts d₂).length (q.2.1 + 1) + 1]'(by rw [hpj]; exact hq2)) := by
      have he1 : (SD.pts d₁)[subParentIdx (SD.pts d₁).length (q.1.1 + 1)]'(by rw [hpi]; exact Nat.lt_of_succ_lt hq1) = (SD.pts d₁)[q.1.1]'(Nat.lt_of_succ_lt hq1) := by congr 1
      have he2 : (SD.pts d₁)[subParentIdx (SD.pts d₁).length (q.1.1 + 1) + 1]'(by rw [hpi]; exact hq1) = (SD.pts d₁)[q.1.1 + 1]'hq1 := by congr 1; omega
      have he3 : (SD.pts d₂)[subParentIdx (SD.pts d₂).length (q.2.1 + 1)]'(by rw [hpj]; exact Nat.lt_of_succ_lt hq2) = (SD.pts d₂)[q.2.1]'(Nat.lt_of_succ_lt hq2) := by congr 1
      have he4 : (SD.pts d₂)[subParentIdx (SD.pts d₂).length (q.2.1 + 1) + 1]'(by rw [hpj]; exact hq2) = (SD.pts d₂)[q.2.1 + 1]'hq2 := by congr 1; omega
      rw [he1, he2, he3, he4]; exact hq
     have hsm := subdivide_stub_or_mid SD hok d₁ d₂ hne (q.1.1 + 1)
      (by rw [subdivideList_length]; change q.1.1 + 1 + 1 < (SD.toPolyDrawing.pts d₁).length + 2; omega)
      (q.2.1 + 1)
      (by rw [subdivideList_length]; change q.2.1 + 1 + 1 < (SD.toPolyDrawing.pts d₂).length + 2; omega) hcr
     have hnotst : ¬ (q.1.1 + 1 = 0 ∨ q.1.1 + 1 + 2 = (subdivideList t (SD.pts d₁) (SD.pts_len d₁)).length ∨
      q.2.1 + 1 = 0 ∨ q.2.1 + 1 + 2 = (subdivideList t (SD.pts d₂) (SD.pts_len d₂)).length) := by
      rw [subdivideList_length, subdivideList_length]
      change ¬ (q.1.1 + 1 = 0 ∨ q.1.1 + 1 + 2 = (SD.toPolyDrawing.pts d₁).length + 2 ∨
       q.2.1 + 1 = 0 ∨ q.2.1 + 1 + 2 = (SD.toPolyDrawing.pts d₂).length + 2)
      omega
     rw [if_neg hnotst] at hsm
     exact hsm
 · rfl
open Classical in
lemma SignedPolyDrawing.exists_stubbed {V : Type} [Fintype V] [DecidableEq V]
 {G : SimpleGraph V} (SD : SignedPolyDrawing G) :
 ∃ (SDs : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SDs.pts d).length),
  SDs.pos = SD.pos ∧
  SDs.sign = SD.sign ∧
  (∀ v, SDs.leftDeg v = SD.leftDeg v ∧ SDs.rightDeg v = SD.rightDeg v) ∧
  SDs.toPolyDrawing.totalDartCross = SD.toPolyDrawing.totalDartCross ∧
  (∀ d, unitDir ((SDs.pts d)[0]'(by have := h4 d; omega))
   ((SDs.pts d)[1]'(by have := h4 d; omega)) =
   unitDir ((SDs.pts d)[1]'(by have := h4 d; omega))
    ((SDs.pts d)[2]'(by have := h4 d; omega))) ∧
  (∀ (d₁ d₂ : G.Dart), d₁.edge ≠ d₂.edge →
   ∀ (i : ℕ) (hi : i + 1 < (SDs.pts d₁).length) (j : ℕ) (hj : j + 1 < (SDs.pts d₂).length),
    (i = 0 ∨ i + 2 = (SDs.pts d₁).length ∨ j = 0 ∨ j + 2 = (SDs.pts d₂).length) →
    ¬ SegCross (SDs.pts d₁)[i] (SDs.pts d₁)[i + 1] (SDs.pts d₂)[j] (SDs.pts d₂)[j + 1]) := by
 let I := { q : (d₁ : G.Dart) × (d₂ : G.Dart) × Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1) //
  q.1.edge ≠ q.2.1.edge ∧
  SegCross
   ((SD.pts q.1)[q.2.2.1.1]'(by have := SD.pts_len q.1; omega))
   ((SD.pts q.1)[q.2.2.1.1 + 1]'(by have := SD.pts_len q.1; omega))
   ((SD.pts q.2.1)[q.2.2.2.1]'(by have := SD.pts_len q.2.1; omega))
   ((SD.pts q.2.1)[q.2.2.2.1 + 1]'(by have := SD.pts_len q.2.1; omega)) }
 let P : I → ℝ → Prop := fun q t =>
  t < 1 / 3 ∧
  (∀ t', 0 < t' → t' ≤ t →
   let a := (SD.pts q.1.1)[q.1.2.2.1.1]'(by have := SD.pts_len q.1.1; omega)
   let b := (SD.pts q.1.1)[q.1.2.2.1.1 + 1]'(by have := SD.pts_len q.1.1; omega)
   let c := (SD.pts q.1.2.1)[q.1.2.2.2.1]'(by have := SD.pts_len q.1.2.1; omega)
   let d := (SD.pts q.1.2.1)[q.1.2.2.2.1 + 1]'(by have := SD.pts_len q.1.2.1; omega)
   (∀ r₁ s₁, ((r₁ = 0 ∧ s₁ = 1) ∨ (r₁ = t' ∧ s₁ = 1) ∨ (r₁ = 0 ∧ s₁ = 1 - t') ∨ (r₁ = t' ∧ s₁ = 1 - t')) →
    ∀ r₂ s₂, ((r₂ = 0 ∧ s₂ = 1) ∨ (r₂ = t' ∧ s₂ = 1) ∨ (r₂ = 0 ∧ s₂ = 1 - t') ∨ (r₂ = t' ∧ s₂ = 1 - t')) →
     SegCross (segPt a b r₁) (segPt a b s₁) (segPt c d r₂) (segPt c d s₂)) ∧
   segClosed a (segPt a b t') ∩ segClosed c d = ∅ ∧
   segClosed (segPt a b (1 - t')) b ∩ segClosed c d = ∅ ∧
   segClosed a b ∩ segClosed c (segPt c d t') = ∅ ∧
   segClosed a b ∩ segClosed (segPt c d (1 - t')) d = ∅)
 obtain ⟨t₀, ht₀, hP⟩ := exists_pos_forall P
  (fun q r₁ r₂ _ hle h => ⟨lt_of_le_of_lt hle h.1, fun t' ht' ht'le => h.2 t' ht' (ht'le.trans hle)⟩)
  (fun q => by
   obtain ⟨r, hr, hrlt, H⟩ := segCross_double_subseg_exists q.2.2
   exact ⟨r, hr, hrlt, H⟩)
 set t := min t₀ (1 / 4)
 have hok : SubdivideOk SD t := by
  refine ⟨lt_min ht₀ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
   fun d₁ d₂ hne i₀ hi₀ j₀ hj₀ hcr => ?_⟩
  exact (hP ⟨⟨d₁, d₂, ⟨i₀, by omega⟩, ⟨j₀, by omega⟩⟩, hne, hcr⟩).2 t
   (lt_min ht₀ (by norm_num)) (min_le_left _ _)
 exact ⟨subdivideDrawing SD t hok,
  fun d => by change 4 ≤ (subdivideList t (SD.pts d) (SD.pts_len d)).length; rw [subdivideList_length]; have := SD.pts_len d; omega,
  rfl, rfl, subdivideDrawing_degs SD t hok,
  subdivideDrawing_totalDartCross SD t hok,
  subdivideDrawing_col_start SD t hok,
  subdivideDrawing_no_stub SD t hok⟩
open Set
def vSign {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (v : V) (b : Bool) : ℝ :=
 if (b == SD.sign v) then 1 else -1
lemma vSign_abs {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (v : V) (b : Bool) : |vSign SD v b| = 1 := by
 unfold vSign; split_ifs <;> simp
lemma vSign_not {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (v : V) (b : Bool) : vSign SD v (!b) = -vSign SD v b := by
 unfold vSign; cases b <;> cases SD.sign v <;> simp
lemma vSign_ne_of_ne {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (v : V) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
 vSign SD v b₁ = -vSign SD v b₂ := by
 have : b₁ = !b₂ := by cases b₁ <;> cases b₂ <;> simp_all
 rw [this, vSign_not]
def doublePos {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (p : V × Bool) : Pt :=
 ((SD.pos p.1).1, (SD.pos p.1).2 + vSign SD p.1 p.2 * ε)
def doubleSign {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (p : V × Bool) : Bool :=
 xor (SD.sign p.1) p.2
open Classical in
noncomputable def exitSide {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) : Bool :=
 decide ((SD.pos d.fst).1 < ((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1)
open Classical in
noncomputable def offBool {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) : Bool :=
 xor (xor (SD.sign d.fst) (exitSide SD d)) b
open Classical in
noncomputable def offSign {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) : ℝ :=
 if offBool SD d b then 1 else -1
lemma offBool_symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) :
 offBool SD d.symm b = !(offBool SD d b) := by
 have hsc := SD.sign_compat d
 unfold offBool exitSide
 have h1 : xor (SD.sign d.snd)
  (decide ((SD.pos d.snd).1 < ((SD.pts d.symm)[1]'(by have := SD.pts_len d.symm; omega)).1)) =
  !(xor (SD.sign d.fst)
  (decide ((SD.pos d.fst).1 < ((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1))) := by
  cases h : xor (SD.sign d.fst)
   (decide ((SD.pos d.fst).1 < ((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1)) <;>
  cases h' : xor (SD.sign d.snd)
   (decide ((SD.pos d.snd).1 < ((SD.pts d.symm)[1]'(by have := SD.pts_len d.symm; omega)).1)) <;>
  simp_all
 change xor (xor (SD.sign d.snd)
  (decide ((SD.pos d.snd).1 < ((SD.pts d.symm)[1]'(by have := SD.pts_len d.symm; omega)).1))) b = _
 rw [h1]
 cases xor (SD.sign d.fst)
  (decide ((SD.pos d.fst).1 < ((SD.pts d)[1]'(by have := SD.pts_len d; omega)).1)) <;>
 cases b <;> rfl
lemma offSign_symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) :
 offSign SD d.symm b = -offSign SD d b := by
 unfold offSign
 rw [offBool_symm]
 cases offBool SD d b <;> simp
lemma offSign_not {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) :
 offSign SD d (!b) = -offSign SD d b := by
 unfold offSign offBool
 cases xor (SD.sign d.fst) (exitSide SD d) <;> cases b <;> simp
lemma offSign_ne_zero {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) :
 offSign SD d b ≠ 0 := by
 unfold offSign; split_ifs <;> norm_num
lemma offSign_eq_vSign_mul {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) :
 offSign SD d b = vSign SD d.fst b * (if exitSide SD d then 1 else -1) := by
 unfold offSign offBool vSign
 cases SD.sign d.fst <;> cases exitSide SD d <;> cases b <;> norm_num
open Classical in
noncomputable def cSide {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (v : V) : Bool :=
 decide (SD.rightDeg v ≤ SD.leftDeg v)
open Classical in
noncomputable def cSideSign {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (v : V) : ℝ :=
 if cSide SD v then 1 else -1
open Classical in
noncomputable def cMid {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (δ : ℝ) (v : V) : Pt :=
 ((SD.pos v).1 + cSideSign SD v * δ, (SD.pos v).2)
noncomputable def wpMiter {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (k : ℕ)
 (hk1 : 1 ≤ k) (hk2 : k + 1 < (SD.pts d).length) : Pt :=
 miter (unitDir ((SD.pts d)[k - 1]'(by omega)) ((SD.pts d)[k]'(by omega)))
  (unitDir ((SD.pts d)[k]'(by omega)) ((SD.pts d)[k + 1]'hk2))
lemma wpMiter_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 (d : G.Dart) :
 wpMiter SD d 1 (le_refl 1) (by have := h4 d; omega) =
  rot90 (unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega))) := by
 unfold wpMiter
 have hEq := (hcol d).symm
 simp only [Nat.sub_self, Nat.reduceAdd]
 rw [hEq]
 exact miter_self (normSq2_unitDir (SD.seg_ne d 0 (by have := h4 d; omega)))
lemma wpMiter_symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (k : ℕ)
 (hk1 : 1 ≤ k) (hk2 : k + 1 < (SD.pts d).length) :
 wpMiter SD d.symm ((SD.pts d).length - 1 - k)
  (by omega) (by rw [SD.pts_symm, List.length_reverse]; omega) =
 smul2 (-1) (wpMiter SD d k hk1 hk2) := by
 unfold wpMiter
 have hlen : (SD.pts d.symm).length = (SD.pts d).length := by rw [SD.pts_symm, List.length_reverse]
 have hget : ∀ j (hj : j < (SD.pts d.symm).length),
  (SD.pts d.symm)[j]'hj = (SD.pts d)[(SD.pts d).length - 1 - j]'(by omega) := by
  intro j hj
  have := List.getElem_reverse (l := SD.pts d) (i := j) (by rw [List.length_reverse]; omega)
  simpa only [SD.pts_symm] using this
 rw [hget, hget, hget]
 have e1 : (SD.pts d)[(SD.pts d).length - 1 - ((SD.pts d).length - 1 - k - 1)]'(by omega) =
  (SD.pts d)[k + 1]'hk2 := by congr 1; omega
 have e2 : (SD.pts d)[(SD.pts d).length - 1 - ((SD.pts d).length - 1 - k)]'(by omega) =
  (SD.pts d)[k]'(by omega) := by congr 1; omega
 have e3 : (SD.pts d)[(SD.pts d).length - 1 - ((SD.pts d).length - 1 - k + 1)]'(by omega) =
  (SD.pts d)[k - 1]'(by omega) := by congr 1; omega
 rw [e1, e2, e3, unitDir_symm ((SD.pts d)[k]'(by omega)) ((SD.pts d)[k + 1]'hk2),
  unitDir_symm ((SD.pts d)[k - 1]'(by omega)) ((SD.pts d)[k]'(by omega))]
 exact miter_symm _ _
lemma dot2_wpMiter_left {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (k : ℕ)
 (hk1 : 1 ≤ k) (hk2 : k + 1 < (SD.pts d).length) :
 dot2 (wpMiter SD d k hk1 hk2)
  (rot90 (unitDir ((SD.pts d)[k - 1]'(by omega)) ((SD.pts d)[k]'(by omega)))) = 1 := by
 have hk_eq : k - 1 + 1 = k := by omega
 have hk_eq2 : k - 1 + 2 = k + 1 := by omega
 have hne1 : (SD.pts d)[k - 1]'(by omega) ≠ (SD.pts d)[k]'(by omega) := by have := SD.seg_ne d (k - 1) (by omega); convert this using 2; omega
 have hne2 : (SD.pts d)[k]'(by omega) ≠ (SD.pts d)[k + 1]'hk2 := SD.seg_ne d k hk2
 have hcon : SegMeetAt ((SD.pts d)[k - 1]'(by omega)) ((SD.pts d)[k]'(by omega))
  ((SD.pts d)[k]'(by omega)) ((SD.pts d)[k + 1]'hk2) ((SD.pts d)[k]'(by omega)) := by
  have := SD.consec_meet d (k - 1) (by omega)
  convert this using 1 <;> (congr 1; omega)
 exact dot2_miter_left (normSq2_unitDir hne1) (normSq2_unitDir hne2)
  (unitDir_add_ne_zero_of_consec_meet hne1 hne2 hcon)
lemma dot2_wpMiter_right {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (k : ℕ)
 (hk1 : 1 ≤ k) (hk2 : k + 1 < (SD.pts d).length) :
 dot2 (wpMiter SD d k hk1 hk2)
  (rot90 (unitDir ((SD.pts d)[k]'(by omega)) ((SD.pts d)[k + 1]'hk2))) = 1 := by
 have hne1 : (SD.pts d)[k - 1]'(by omega) ≠ (SD.pts d)[k]'(by omega) := by have := SD.seg_ne d (k - 1) (by omega); convert this using 2; omega
 have hne2 : (SD.pts d)[k]'(by omega) ≠ (SD.pts d)[k + 1]'hk2 := SD.seg_ne d k hk2
 have hcon : SegMeetAt ((SD.pts d)[k - 1]'(by omega)) ((SD.pts d)[k]'(by omega))
  ((SD.pts d)[k]'(by omega)) ((SD.pts d)[k + 1]'hk2) ((SD.pts d)[k]'(by omega)) := by
  have := SD.consec_meet d (k - 1) (by omega)
  convert this using 1 <;> (congr 1; omega)
 exact dot2_miter_right (normSq2_unitDir hne1) (normSq2_unitDir hne2)
  (unitDir_add_ne_zero_of_consec_meet hne1 hne2 hcon)
noncomputable def oldOffsetVec {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (d : G.Dart) (b : Bool) (k : ℕ) (hk : k < (SD.pts d).length) : Pt :=
 if h0 : k = 0 then (0, vSign SD d.fst b)
 else if hm : k = (SD.pts d).length - 1 then (0, vSign SD d.snd b)
 else smul2 (offSign SD d b) (wpMiter SD d k (by omega) (by omega))
noncomputable def oldOffsetPt {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) (k : ℕ) (hk : k < (SD.pts d).length) : Pt :=
 add2 ((SD.pts d)[k]'hk) (smul2 ε (oldOffsetVec SD d b k hk))
lemma oldOffsetPt_zero {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) :
 oldOffsetPt SD ε d b 0 (by have := SD.pts_len d; omega) = doublePos SD ε (d.fst, b) := by
 have hhead : (SD.pts d)[0]'(by have := SD.pts_len d; omega) = SD.pos d.fst := by have := SD.pts_head d; rwa [List.head_eq_getElem_zero] at this
 unfold oldOffsetPt oldOffsetVec doublePos
 simp only [↓reduceDIte, hhead]
 ext <;> simp [add2, smul2] <;> ring
lemma oldOffsetPt_last {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) :
 oldOffsetPt SD ε d b ((SD.pts d).length - 1) (by have := SD.pts_len d; omega) =
  doublePos SD ε (d.snd, b) := by
 have hlast : (SD.pts d)[(SD.pts d).length - 1]'(by have := SD.pts_len d; omega) = SD.pos d.snd := by
  have h1 := SD.pts_head d.symm
  rw [List.head_eq_getElem_zero] at h1
  have h2 : (SD.pts d.symm)[0]'(by have := SD.pts_len d.symm; omega) =
   (SD.pts d)[(SD.pts d).length - 1]'(by have := SD.pts_len d; omega) := by
   simp only [SD.pts_symm, List.getElem_reverse]; congr 1
  exact h2.symm.trans h1
 have hne0 : (SD.pts d).length - 1 ≠ 0 := by have := SD.pts_len d; omega
 unfold oldOffsetPt oldOffsetVec doublePos
 simp only [hne0, ↓reduceDIte, hlast]
 ext <;> simp [add2, smul2] <;> ring
lemma oldOffsetPt_interior {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) (k : ℕ)
 (hk1 : 1 ≤ k) (hk2 : k + 1 < (SD.pts d).length) :
 oldOffsetPt SD ε d b k (by omega) =
  add2 ((SD.pts d)[k]'(by omega)) (smul2 (offSign SD d b * ε) (wpMiter SD d k hk1 hk2)) := by
 have hne0 : k ≠ 0 := by omega
 have hnem : k ≠ (SD.pts d).length - 1 := by omega
 unfold oldOffsetPt oldOffsetVec
 simp only [hne0, hnem, ↓reduceDIte]
 ext <;> simp [add2, smul2] <;> ring
noncomputable def oldOffsetPts {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) : List Pt :=
 List.ofFn fun k : Fin (SD.pts d).length => oldOffsetPt SD ε d b k.1 k.2
lemma oldOffsetPts_length {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) :
 (oldOffsetPts SD ε d b).length = (SD.pts d).length :=
 List.length_ofFn
lemma oldOffsetPts_getElem {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) (k : ℕ)
 (hk : k < (oldOffsetPts SD ε d b).length) :
 (oldOffsetPts SD ε d b)[k] =
  oldOffsetPt SD ε d b k (by rw [oldOffsetPts_length] at hk; exact hk) := by
 simp only [oldOffsetPts, List.getElem_ofFn]
lemma oldOffsetPt_symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) (k : ℕ)
 (hk : k < (SD.pts d).length) :
 oldOffsetPt SD ε d.symm b ((SD.pts d).length - 1 - k)
  (by rw [SD.pts_symm, List.length_reverse]; omega) =
 oldOffsetPt SD ε d b k hk := by
 by_cases h0 : k = 0
 · subst h0
   have hlen : (SD.pts d.symm).length = (SD.pts d).length := by rw [SD.pts_symm, List.length_reverse]
   have hEq : oldOffsetPt SD ε d.symm b ((SD.pts d).length - 1 - 0)
    (by rw [SD.pts_symm, List.length_reverse]; omega) =
    oldOffsetPt SD ε d.symm b ((SD.pts d.symm).length - 1) (by omega) := by
    congr 1; omega
   rw [hEq, oldOffsetPt_last, oldOffsetPt_zero]; rfl
 · by_cases hm : k = (SD.pts d).length - 1
   · subst hm
     have hEq : oldOffsetPt SD ε d.symm b ((SD.pts d).length - 1 - ((SD.pts d).length - 1))
      (by rw [SD.pts_symm, List.length_reverse]; omega) =
      oldOffsetPt SD ε d.symm b 0 (by have := SD.pts_len d.symm; omega) := by
      congr 1; omega
     rw [hEq, oldOffsetPt_zero, oldOffsetPt_last]; rfl
   · have hk1 : 1 ≤ k := by omega
     have hk2 : k + 1 < (SD.pts d).length := by omega
     have hlen : (SD.pts d.symm).length = (SD.pts d).length := by rw [SD.pts_symm, List.length_reverse]
     rw [oldOffsetPt_interior SD ε d.symm b ((SD.pts d).length - 1 - k) (by omega) (by omega),
      oldOffsetPt_interior SD ε d b k hk1 hk2]
     have hpt : (SD.pts d.symm)[(SD.pts d).length - 1 - k]'(by omega) = (SD.pts d)[k]'hk := by
      have := List.getElem_reverse (l := SD.pts d) (i := (SD.pts d).length - 1 - k) (by rw [List.length_reverse]; omega)
      have hidx : (SD.pts d).length - 1 - ((SD.pts d).length - 1 - k) = k := by omega
      simpa only [SD.pts_symm, hidx] using this
     rw [hpt, wpMiter_symm SD d k hk1 hk2, offSign_symm]
     ext <;> simp [add2, smul2] <;> ring
lemma oldOffsetPts_reverse {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε : ℝ) (d : G.Dart) (b : Bool) :
 (oldOffsetPts SD ε d b).reverse = oldOffsetPts SD ε d.symm b := by
 apply List.ext_getElem
 · simp only [List.length_reverse, oldOffsetPts_length, SD.pts_symm]
 · intro k hk1 hk2
   have hlen : (SD.pts d.symm).length = (SD.pts d).length := by rw [SD.pts_symm, List.length_reverse]
   have hk : k < (SD.pts d).length := by rw [oldOffsetPts_length, hlen] at hk2; exact hk2
   rw [List.getElem_reverse, oldOffsetPts_getElem, oldOffsetPts_getElem]
   have hidx : (oldOffsetPts SD ε d b).length - 1 - k = (SD.pts d).length - 1 - k := by rw [oldOffsetPts_length]
   have h1 : oldOffsetPt SD ε d b ((oldOffsetPts SD ε d b).length - 1 - k) (by omega) =
    oldOffsetPt SD ε d b ((SD.pts d).length - 1 - k) (by omega) := by congr 1
   rw [h1]
   have hsym := oldOffsetPt_symm SD ε d b ((SD.pts d).length - 1 - k) (by omega)
   have hk' : (SD.pts d).length - 1 - ((SD.pts d).length - 1 - k) = k := by omega
   have h2 : oldOffsetPt SD ε d.symm b ((SD.pts d).length - 1 - ((SD.pts d).length - 1 - k))
    (by rw [SD.pts_symm, List.length_reverse]; omega) =
    oldOffsetPt SD ε d.symm b k (by omega) := by congr 1
   rw [← h2, hsym]
def toOldDart {V : Type} {G : SimpleGraph V} (D : (boxK2 G).Dart) (h : D.fst.2 = D.snd.2) :
 G.Dart :=
 ⟨(D.fst.1, D.snd.1), by
  rcases D.adj with ⟨_, hadj⟩ | ⟨_, hne⟩
  · exact hadj
  · exact (hne h).elim⟩
lemma toOldDart_symm {V : Type} {G : SimpleGraph V} (D : (boxK2 G).Dart) (h : D.fst.2 = D.snd.2) :
 (toOldDart D h).symm = toOldDart D.symm h.symm := rfl
lemma boxK2_vert_eq_of_ne {V : Type} {G : SimpleGraph V} (D : (boxK2 G).Dart)
 (h : D.fst.2 ≠ D.snd.2) :
 D.fst.1 = D.snd.1 ∧ D.snd.2 = !(D.fst.2) := by
 rcases D.adj with ⟨hb, _⟩ | ⟨hv, hne⟩
 · exact (h hb).elim
 · refine ⟨hv, ?_⟩
   cases h1 : D.fst.2 <;> cases h2 : D.snd.2 <;> simp_all
noncomputable def doublePts {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (D : (boxK2 G).Dart) : List Pt :=
 if h : D.fst.2 = D.snd.2 then
  oldOffsetPts SD ε (toOldDart D h) D.fst.2
 else
  [doublePos SD ε D.fst, cMid SD δ D.fst.1, doublePos SD ε D.snd]
lemma doublePts_symm {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (D : (boxK2 G).Dart) :
 doublePts SD ε δ D.symm = (doublePts SD ε δ D).reverse := by
 unfold doublePts
 by_cases h : D.fst.2 = D.snd.2
 · have hs : D.symm.fst.2 = D.symm.snd.2 := h.symm
   simp only [h, hs, ↓reduceDIte]
   rw [oldOffsetPts_reverse]
   congr 1
 · have hs : D.symm.fst.2 ≠ D.symm.snd.2 := fun heq => h heq.symm
   simp only [h, hs, ↓reduceDIte, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
   have hv := (boxK2_vert_eq_of_ne D h).1
   change [doublePos SD ε D.snd, cMid SD δ D.snd.1, doublePos SD ε D.fst] =
    [doublePos SD ε D.snd, cMid SD δ D.fst.1, doublePos SD ε D.fst]
   rw [hv]
structure DoubleEpsOk {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length) (ε : ℝ) : Prop where
 eps_pos : 0 < ε
 pos_sep : ∀ u v : V, u ≠ v →
  4 * ε < |(SD.pos u).1 - (SD.pos v).1| ∨ 4 * ε < |(SD.pos u).2 - (SD.pos v).2|
 stub_len : ∀ d : G.Dart,
  ε < norm2 (sub2 ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[0]'(by have := h4 d; omega)))
 stub_dx : ∀ (d : G.Dart) (b : Bool),
  let p := SD.pos d.fst
  let q' := oldOffsetPt SD ε d b 1 (by have := h4 d; omega)
  ((p.1 < ((SD.pts d)[1]'(by have := h4 d; omega)).1) → p.1 < q'.1) ∧
  ((((SD.pts d)[1]'(by have := h4 d; omega)).1 < p.1) → q'.1 < p.1)
 mid_len : ∀ (d : G.Dart) (b : Bool) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 2 < (SD.pts d).length),
  let u := unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'(by omega))
  let w₁ := wpMiter SD d i hi1 (by omega)
  let w₂ := wpMiter SD d (i + 1) (by omega) hi2
  0 < norm2 (sub2 ((SD.pts d)[i + 1]'(by omega)) ((SD.pts d)[i]'(by omega))) +
   (offSign SD d b * ε) * (dot2 w₂ u - dot2 w₁ u)
 self_disj : ∀ (d : G.Dart) (b₁ b₂ : Bool) (i j : ℕ)
  (hi : i + 1 < (SD.pts d).length) (hj : j + 1 < (SD.pts d).length),
  i + 1 < j →
  segClosed (oldOffsetPt SD ε d b₁ i (by omega)) (oldOffsetPt SD ε d b₁ (i + 1) hi) ∩
  segClosed (oldOffsetPt SD ε d b₂ j (by omega)) (oldOffsetPt SD ε d b₂ (j + 1) hj) = ∅
 vert_avoid : ∀ (v : V) (d : G.Dart) (b : Bool) (i : ℕ) (hi : i + 1 < (SD.pts d).length),
  SD.pos v ∉ segClosed ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi) →
  ∀ p₁ p₂ : Pt, nearPt ε (SD.pos v) p₁ → nearPt ε (SD.pos v) p₂ →
  segClosed p₁ p₂ ∩
  segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi) = ∅
 non_shared : ∀ (d₁ d₂ : G.Dart), d₁.edge ≠ d₂.edge →
  ∀ (b₁ b₂ : Bool) (i : ℕ) (hi : i + 1 < (SD.pts d₁).length) (j : ℕ) (hj : j + 1 < (SD.pts d₂).length),
   ¬ ((i = 0 ∧ j = 0 ∧ d₁.fst = d₂.fst) ∨
    (i = 0 ∧ j + 2 = (SD.pts d₂).length ∧ d₁.fst = d₂.snd) ∨
    (i + 2 = (SD.pts d₁).length ∧ j = 0 ∧ d₁.snd = d₂.fst) ∨
    (i + 2 = (SD.pts d₁).length ∧ j + 2 = (SD.pts d₂).length ∧ d₁.snd = d₂.snd)) →
   (segClosed ((SD.pts d₁)[i]'(by omega)) ((SD.pts d₁)[i + 1]'hi) ∩
    segClosed ((SD.pts d₂)[j]'(by omega)) ((SD.pts d₂)[j + 1]'hj) = ∅ →
    segClosed (oldOffsetPt SD ε d₁ b₁ i (by omega)) (oldOffsetPt SD ε d₁ b₁ (i + 1) hi) ∩
    segClosed (oldOffsetPt SD ε d₂ b₂ j (by omega)) (oldOffsetPt SD ε d₂ b₂ (j + 1) hj) = ∅) ∧
   (SegCross ((SD.pts d₁)[i]'(by omega)) ((SD.pts d₁)[i + 1]'hi)
    ((SD.pts d₂)[j]'(by omega)) ((SD.pts d₂)[j + 1]'hj) →
    SegCross (oldOffsetPt SD ε d₁ b₁ i (by omega)) (oldOffsetPt SD ε d₁ b₁ (i + 1) hi)
     (oldOffsetPt SD ε d₂ b₂ j (by omega)) (oldOffsetPt SD ε d₂ b₂ (j + 1) hj))
 same_side_slope : ∀ (d₁ d₂ : G.Dart), d₁.fst = d₂.fst → d₁ ≠ d₂ →
  (((SD.pos d₁.fst).1 < ((SD.pts d₁)[1]'(by have := h4 d₁; omega)).1) ↔
   ((SD.pos d₁.fst).1 < ((SD.pts d₂)[1]'(by have := h4 d₂; omega)).1)) →
  ∀ b : Bool,
  cross2 (sub2 (oldOffsetPt SD ε d₁ b 1 (by have := h4 d₁; omega)) (doublePos SD ε (d₁.fst, b)))
   (sub2 (oldOffsetPt SD ε d₂ b 1 (by have := h4 d₂; omega)) (doublePos SD ε (d₁.fst, b))) ≠ 0
 same_side_opp : ∀ (d₁ d₂ : G.Dart), d₁.fst = d₂.fst → d₁ ≠ d₂ →
  let p := SD.pos d₁.fst
  let q₁ := (SD.pts d₁)[1]'(by have := h4 d₁; omega)
  let q₂ := (SD.pts d₂)[1]'(by have := h4 d₂; omega)
  0 < (q₁.1 - p.1) * (q₂.1 - p.1) →
  (q₁.1 - p.1) * orient2 p q₁ q₂ < 0 →
  ∀ b₁ b₂ : Bool, b₁ ≠ b₂ →
  if vSign SD d₁.fst b₁ = 1 then
   segClosed (doublePos SD ε (d₁.fst, b₁)) (oldOffsetPt SD ε d₁ b₁ 1 (by have := h4 d₁; omega)) ∩
   segClosed (doublePos SD ε (d₂.fst, b₂)) (oldOffsetPt SD ε d₂ b₂ 1 (by have := h4 d₂; omega)) = ∅
  else
   SegCross (doublePos SD ε (d₁.fst, b₁)) (oldOffsetPt SD ε d₁ b₁ 1 (by have := h4 d₁; omega))
    (doublePos SD ε (d₂.fst, b₂)) (oldOffsetPt SD ε d₂ b₂ 1 (by have := h4 d₂; omega))
structure DoubleDeltaOk {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length) (ε δ : ℝ) : Prop where
 delta_pos : 0 < δ
 delta_le_eps : δ ≤ ε
 carc_stub : ∀ (d : G.Dart),
  exitSide SD d = cSide SD d.fst →
  let v := d.fst
  let b_top := oldOffsetPt SD ε d (SD.sign v) 1 (by have := h4 d; omega)
  let b_bot := oldOffsetPt SD ε d (!(SD.sign v)) 1 (by have := h4 d; omega)
  let p_t := doublePos SD ε (v, SD.sign v)
  let p_b := doublePos SD ε (v, !(SD.sign v))
  let m := cMid SD δ v
  cross2 (sub2 b_top p_t) (sub2 m p_t) ≠ 0 ∧
  cross2 (sub2 b_bot p_b) (sub2 m p_b) ≠ 0 ∧
  segClosed p_t b_top ∩ segClosed m p_b = ∅ ∧
  segClosed p_b b_bot ∩ segClosed p_t m = ∅
lemma exists_oldOffsetPt_near {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ρ : ℝ) (hρ : 0 < ρ) :
 ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
  ∀ (d : G.Dart) (b : Bool) (k : ℕ) (hk : k < (SD.pts d).length),
   nearPt ρ ((SD.pts d)[k]'hk) (oldOffsetPt SD ε d b k hk) := by
 classical
 let ι := (d : G.Dart) × Bool × Fin (SD.pts d).length
 let P : ι → ℝ → Prop := fun q ε₀ =>
  ∀ ε, 0 < ε → ε ≤ ε₀ →
   nearPt ρ ((SD.pts q.1)[q.2.2.1]'q.2.2.2) (oldOffsetPt SD ε q.1 q.2.1 q.2.2.1 q.2.2.2)
 obtain ⟨ε₀, hε₀, H⟩ := exists_pos_forall P
  (fun q r₁ r₂ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
  (fun q => by
   set w := oldOffsetVec SD q.1 q.2.1 q.2.2.1 q.2.2.2
   set M := max |w.1| |w.2| + 1
   have hM : 0 < M := by positivity
   refine ⟨ρ / M, div_pos hρ hM, fun ε hε hεle => ?_⟩
   have hεM : ε * M ≤ ρ := by
    calc ε * M ≤ (ρ / M) * M := by nlinarith
     _ = ρ := by field_simp
   have h1 : ε * |w.1| ≤ ρ := by
    have : |w.1| ≤ M := by dsimp [M]; linarith [le_max_left |w.1| |w.2|]
    nlinarith
   have h2 : ε * |w.2| ≤ ρ := by
    have : |w.2| ≤ M := by dsimp [M]; linarith [le_max_right |w.1| |w.2|]
    nlinarith
   exact nearPt_add2_smul2 _ w (le_of_lt hε) h1 h2)
 exact ⟨ε₀, hε₀, fun ε hε hεle d b k hk => H ⟨d, b, ⟨k, hk⟩⟩ ε hε hεle⟩
open Classical in
lemma exists_doubleEpsOk {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega))) :
 ∃ ε : ℝ, DoubleEpsOk SD h4 ε := by
 have h1 : ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ u v : V, u ≠ v →
  4 * ε < |(SD.pos u).1 - (SD.pos v).1| ∨ 4 * ε < |(SD.pos u).2 - (SD.pos v).2| := by
  let P : V × V → ℝ → Prop := fun uv ε₀ =>
   ∀ ε, 0 < ε → ε ≤ ε₀ → uv.1 ≠ uv.2 →
    4 * ε < |(SD.pos uv.1).1 - (SD.pos uv.2).1| ∨ 4 * ε < |(SD.pos uv.1).2 - (SD.pos uv.2).2|
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 hne => h ε hε (hε1.trans hle) hne)
   (fun ⟨u, v⟩ => by
    by_cases huv : u = v
    · exact ⟨1, one_pos, fun _ _ _ hne => (hne huv).elim⟩
    · have hne : SD.pos u ≠ SD.pos v := fun h => huv (SD.pos_inj h)
      by_cases hx : (SD.pos u).1 ≠ (SD.pos v).1
      · refine ⟨|(SD.pos u).1 - (SD.pos v).1| / 8, by positivity, fun ε _ hle _ => Or.inl ?_⟩
        have hpos : 0 < |(SD.pos u).1 - (SD.pos v).1| := abs_pos.mpr (sub_ne_zero.mpr hx)
        linarith
      · push Not at hx
        have hy : (SD.pos u).2 ≠ (SD.pos v).2 := fun h => hne (Prod.ext hx h)
        refine ⟨|(SD.pos u).2 - (SD.pos v).2| / 8, by positivity, fun ε _ hle _ => Or.inr ?_⟩
        have hpos : 0 < |(SD.pos u).2 - (SD.pos v).2| := abs_pos.mpr (sub_ne_zero.mpr hy)
        linarith)
  exact ⟨r, hr, fun ε hε hle u v hne => H (u, v) ε hε hle hne⟩
 have h2 : ∃ ε₂ > 0, ∀ ε, 0 < ε → ε ≤ ε₂ →
  (∀ d : G.Dart, ε < norm2 (sub2 ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[0]'(by have := h4 d; omega)))) ∧
  (∀ (d : G.Dart) (b : Bool),
   let p := SD.pos d.fst
   let q' := oldOffsetPt SD ε d b 1 (by have := h4 d; omega)
   ((p.1 < ((SD.pts d)[1]'(by have := h4 d; omega)).1) → p.1 < q'.1) ∧
   ((((SD.pts d)[1]'(by have := h4 d; omega)).1 < p.1) → q'.1 < p.1)) := by
  let P : G.Dart × Bool → ℝ → Prop := fun db ε₀ =>
   ∀ ε, 0 < ε → ε ≤ ε₀ →
    ε < norm2 (sub2 ((SD.pts db.1)[1]'(by have := h4 db.1; omega)) ((SD.pts db.1)[0]'(by have := h4 db.1; omega))) ∧
    (((SD.pos db.1.fst).1 < ((SD.pts db.1)[1]'(by have := h4 db.1; omega)).1) →
     (SD.pos db.1.fst).1 < (oldOffsetPt SD ε db.1 db.2 1 (by have := h4 db.1; omega)).1) ∧
    ((((SD.pts db.1)[1]'(by have := h4 db.1; omega)).1 < (SD.pos db.1.fst).1) →
     (oldOffsetPt SD ε db.1 db.2 1 (by have := h4 db.1; omega)).1 < (SD.pos db.1.fst).1)
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
   (fun ⟨d, b⟩ => by
    set L := norm2 (sub2 ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[0]'(by have := h4 d; omega)))
    have hL : 0 < L := norm2_pos (sub2_ne_zero (SD.seg_ne d 0 (by have := h4 d; omega)))
    set dx := ((SD.pts d)[1]'(by have := h4 d; omega)).1 - (SD.pos d.fst).1
    have hdx : dx ≠ 0 := sub_ne_zero.mpr (SD.exit_dx_ne d)
    set w := oldOffsetVec SD d b 1 (by have := h4 d; omega)
    set M := |w.1| + 1
    have hM : 0 < M := by positivity
    set r₀ := min (L / 2) (|dx| / (2 * M))
    refine ⟨r₀, lt_min (by linarith) (div_pos (abs_pos.mpr hdx) (by linarith)), fun ε hε hle => ?_⟩
    have hεL : ε < L := lt_of_le_of_lt (hle.trans (min_le_left _ _)) (by linarith)
    have hεw : ε * |w.1| ≤ |dx| / 2 := by
     have h1' : ε ≤ |dx| / (2 * M) := hle.trans (min_le_right _ _)
     have h2' : |w.1| ≤ M := by dsimp [M]; linarith
     calc ε * |w.1| ≤ ε * M := by nlinarith
      _ ≤ (|dx| / (2 * M)) * M := by nlinarith
      _ = |dx| / 2 := by field_simp
    have hqx : (oldOffsetPt SD ε d b 1 (by have := h4 d; omega)).1 =
     ((SD.pts d)[1]'(by have := h4 d; omega)).1 + ε * w.1 := rfl
    refine ⟨hεL, fun hlt => ?_, fun hlt => ?_⟩
    · rw [hqx]
      have hdxp : 0 < dx := sub_pos.mpr hlt
      have habs : |dx| = dx := abs_of_pos hdxp
      have hneg : -(ε * w.1) ≤ ε * |w.1| := by have := mul_le_mul_of_nonneg_left (neg_le_abs w.1) (le_of_lt hε); linarith
      linarith
    · rw [hqx]
      have hdxn : dx < 0 := sub_neg.mpr hlt
      have habs : |dx| = -dx := abs_of_neg hdxn
      have hpos : ε * w.1 ≤ ε * |w.1| := mul_le_mul_of_nonneg_left (le_abs_self w.1) (le_of_lt hε)
      linarith)
  exact ⟨r, hr, fun ε hε hle => ⟨fun d => (H (d, true) ε hε hle).1, fun d b => (H (d, b) ε hε hle).2⟩⟩
 have h3 : ∃ ε₃ > 0, ∀ ε, 0 < ε → ε ≤ ε₃ →
  ∀ (d : G.Dart) (b : Bool) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 2 < (SD.pts d).length),
   let u := unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'(by omega))
   let w₁ := wpMiter SD d i hi1 (by omega)
   let w₂ := wpMiter SD d (i + 1) (by omega) hi2
   0 < norm2 (sub2 ((SD.pts d)[i + 1]'(by omega)) ((SD.pts d)[i]'(by omega))) +
    (offSign SD d b * ε) * (dot2 w₂ u - dot2 w₁ u) := by
  let ι := { q : (d : G.Dart) × Bool × Fin (SD.pts d).length // 1 ≤ q.2.2.1 ∧ q.2.2.1 + 2 < (SD.pts q.1).length }
  let P : ι → ℝ → Prop := fun q ε₀ =>
   ∀ ε, 0 < ε → ε ≤ ε₀ →
    let u := unitDir ((SD.pts q.1.1)[q.1.2.2.1]'(by omega)) ((SD.pts q.1.1)[q.1.2.2.1 + 1]'(by omega))
    let w₁ := wpMiter SD q.1.1 q.1.2.2.1 q.2.1 (by omega)
    let w₂ := wpMiter SD q.1.1 (q.1.2.2.1 + 1) (by omega) q.2.2
    0 < norm2 (sub2 ((SD.pts q.1.1)[q.1.2.2.1 + 1]'(by omega)) ((SD.pts q.1.1)[q.1.2.2.1]'(by omega))) +
     (offSign SD q.1.1 q.1.2.1 * ε) * (dot2 w₂ u - dot2 w₁ u)
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
   (fun q => by
    rcases q with ⟨⟨d, b, ⟨i, hi⟩⟩, hi1, hi2⟩
    simp only at hi1 hi2
    set u := unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'(by omega))
    set w₁ := wpMiter SD d i hi1 (by omega)
    set w₂ := wpMiter SD d (i + 1) (by omega) hi2
    set L := norm2 (sub2 ((SD.pts d)[i + 1]'(by omega)) ((SD.pts d)[i]'(by omega)))
    have hL : 0 < L := norm2_pos (sub2_ne_zero (SD.seg_ne d i (by omega)))
    set c := offSign SD d b * (dot2 w₂ u - dot2 w₁ u)
    set r₀ := L / (2 * (|c| + 1))
    refine ⟨r₀, div_pos hL (by positivity), fun ε hε hle => ?_⟩
    have hbd : ε * |c| ≤ L / 2 := by
     have h1' : 0 < |c| + 1 := by positivity
     have h2' : ε * (2 * (|c| + 1)) ≤ L := by
      calc ε * (2 * (|c| + 1)) ≤ r₀ * (2 * (|c| + 1)) := by nlinarith
       _ = L := by dsimp [r₀]; field_simp
     nlinarith [abs_nonneg c]
    have hEq : (offSign SD d b * ε) * (dot2 w₂ u - dot2 w₁ u) = ε * c := by dsimp [c]; ring
    change 0 < L + (offSign SD d b * ε) * (dot2 w₂ u - dot2 w₁ u)
    rw [hEq]
    have : -(ε * c) ≤ ε * |c| := by have := mul_le_mul_of_nonneg_left (neg_le_abs c) (le_of_lt hε); linarith
    linarith)
  exact ⟨r, hr, fun ε hε hle d b i hi1 hi2 => H ⟨⟨d, b, ⟨i, by omega⟩⟩, hi1, hi2⟩ ε hε hle⟩
 have h4' : ∃ ε₄ > 0, ∀ ε, 0 < ε → ε ≤ ε₄ →
  ∀ (d : G.Dart) (b₁ b₂ : Bool) (i j : ℕ)
   (hi : i + 1 < (SD.pts d).length) (hj : j + 1 < (SD.pts d).length),
  i + 1 < j →
  segClosed (oldOffsetPt SD ε d b₁ i (by omega)) (oldOffsetPt SD ε d b₁ (i + 1) hi) ∩
  segClosed (oldOffsetPt SD ε d b₂ j (by omega)) (oldOffsetPt SD ε d b₂ (j + 1) hj) = ∅ := by
  let ι := { q : (d : G.Dart) × Bool × Bool × Fin ((SD.pts d).length - 1) × Fin ((SD.pts d).length - 1) //
   q.2.2.2.1.1 + 1 < q.2.2.2.2.1 }
  let P : ι → ℝ → Prop := fun q ε₀ =>
   ∀ ε, 0 < ε → ε ≤ ε₀ →
    segClosed (oldOffsetPt SD ε q.1.1 q.1.2.1 q.1.2.2.2.1.1 (by have := SD.pts_len q.1.1; omega))
     (oldOffsetPt SD ε q.1.1 q.1.2.1 (q.1.2.2.2.1.1 + 1) (by have := SD.pts_len q.1.1; omega)) ∩
    segClosed (oldOffsetPt SD ε q.1.1 q.1.2.2.1 q.1.2.2.2.2.1 (by have := SD.pts_len q.1.1; omega))
     (oldOffsetPt SD ε q.1.1 q.1.2.2.1 (q.1.2.2.2.2.1 + 1) (by have := SD.pts_len q.1.1; omega)) = ∅
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
   (fun q => by
    have hdisj := SD.self_disj q.1.1 q.1.2.2.2.1.1 q.1.2.2.2.2.1
     (by have := SD.pts_len q.1.1; omega) (by have := SD.pts_len q.1.1; omega) q.2
    obtain ⟨ρ, hρ, Hopen⟩ := segClosed_disjoint_open _ _ _ _ hdisj
    obtain ⟨r₀, hr₀, Hnear⟩ := exists_oldOffsetPt_near SD ρ hρ
    exact ⟨r₀, hr₀, fun ε hε hle => Hopen _ _ _ _
     (Hnear ε hε hle _ _ _ _) (Hnear ε hε hle _ _ _ _)
     (Hnear ε hε hle _ _ _ _) (Hnear ε hε hle _ _ _ _)⟩)
  exact ⟨r, hr, fun ε hε hle d b₁ b₂ i j hi hj hij =>
   H ⟨⟨d, b₁, b₂, ⟨i, by omega⟩, ⟨j, by omega⟩⟩, hij⟩ ε hε hle⟩
 have h5 : ∃ ε₅ > 0, ∀ ε, 0 < ε → ε ≤ ε₅ →
  ∀ (v : V) (d : G.Dart) (b : Bool) (i : ℕ) (hi : i + 1 < (SD.pts d).length),
   SD.pos v ∉ segClosed ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi) →
   ∀ p₁ p₂ : Pt, nearPt ε (SD.pos v) p₁ → nearPt ε (SD.pos v) p₂ →
   segClosed p₁ p₂ ∩
   segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi) = ∅ := by
  let ι := { q : V × (d : G.Dart) × Bool × Fin ((SD.pts d).length - 1) //
   SD.pos q.1 ∉ segClosed ((SD.pts q.2.1)[q.2.2.2.1]'(by have := SD.pts_len q.2.1; omega))
    ((SD.pts q.2.1)[q.2.2.2.1 + 1]'(by have := SD.pts_len q.2.1; omega)) }
  let P : ι → ℝ → Prop := fun q ε₀ =>
   ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∀ p₁ p₂ : Pt, nearPt ε (SD.pos q.1.1) p₁ → nearPt ε (SD.pos q.1.1) p₂ →
    segClosed p₁ p₂ ∩
    segClosed (oldOffsetPt SD ε q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 (by have := SD.pts_len q.1.2.1; omega))
     (oldOffsetPt SD ε q.1.2.1 q.1.2.2.1 (q.1.2.2.2.1 + 1) (by have := SD.pts_len q.1.2.1; omega)) = ∅
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
   (fun q => by
    have hdisj : segClosed (SD.pos q.1.1) (SD.pos q.1.1) ∩
     segClosed ((SD.pts q.1.2.1)[q.1.2.2.2.1]'(by have := SD.pts_len q.1.2.1; omega))
      ((SD.pts q.1.2.1)[q.1.2.2.2.1 + 1]'(by have := SD.pts_len q.1.2.1; omega)) = ∅ := by
     ext x
     simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
     rintro ⟨u, -, rfl⟩ hx2
     have : segPt (SD.pos q.1.1) (SD.pos q.1.1) u = SD.pos q.1.1 := by ext <;> simp [segPt] <;> ring
     rw [this] at hx2
     exact q.2 hx2
    obtain ⟨ρ, hρ, Hopen⟩ := segClosed_disjoint_open _ _ _ _ hdisj
    obtain ⟨r₀, hr₀, Hnear⟩ := exists_oldOffsetPt_near SD ρ hρ
    refine ⟨min r₀ ρ, lt_min hr₀ hρ, fun ε hε hle p₁ p₂ hp₁ hp₂ => ?_⟩
    exact Hopen _ _ _ _
     (nearPt_weaken (hle.trans (min_le_right _ _)) hp₁)
     (nearPt_weaken (hle.trans (min_le_right _ _)) hp₂)
     (Hnear ε hε (hle.trans (min_le_left _ _)) _ _ _ _)
     (Hnear ε hε (hle.trans (min_le_left _ _)) _ _ _ _))
  exact ⟨r, hr, fun ε hε hle v d b i hi hav p₁ p₂ hp₁ hp₂ =>
   H ⟨⟨v, d, b, ⟨i, by omega⟩⟩, hav⟩ ε hε hle p₁ p₂ hp₁ hp₂⟩
 have h6 : ∃ ε₆ > 0, ∀ ε, 0 < ε → ε ≤ ε₆ →
  ∀ (d₁ d₂ : G.Dart), d₁.edge ≠ d₂.edge →
  ∀ (b₁ b₂ : Bool) (i : ℕ) (hi : i + 1 < (SD.pts d₁).length) (j : ℕ) (hj : j + 1 < (SD.pts d₂).length),
   ¬ ((i = 0 ∧ j = 0 ∧ d₁.fst = d₂.fst) ∨
    (i = 0 ∧ j + 2 = (SD.pts d₂).length ∧ d₁.fst = d₂.snd) ∨
    (i + 2 = (SD.pts d₁).length ∧ j = 0 ∧ d₁.snd = d₂.fst) ∨
    (i + 2 = (SD.pts d₁).length ∧ j + 2 = (SD.pts d₂).length ∧ d₁.snd = d₂.snd)) →
   (segClosed ((SD.pts d₁)[i]'(by omega)) ((SD.pts d₁)[i + 1]'hi) ∩
    segClosed ((SD.pts d₂)[j]'(by omega)) ((SD.pts d₂)[j + 1]'hj) = ∅ →
    segClosed (oldOffsetPt SD ε d₁ b₁ i (by omega)) (oldOffsetPt SD ε d₁ b₁ (i + 1) hi) ∩
    segClosed (oldOffsetPt SD ε d₂ b₂ j (by omega)) (oldOffsetPt SD ε d₂ b₂ (j + 1) hj) = ∅) ∧
   (SegCross ((SD.pts d₁)[i]'(by omega)) ((SD.pts d₁)[i + 1]'hi)
    ((SD.pts d₂)[j]'(by omega)) ((SD.pts d₂)[j + 1]'hj) →
    SegCross (oldOffsetPt SD ε d₁ b₁ i (by omega)) (oldOffsetPt SD ε d₁ b₁ (i + 1) hi)
     (oldOffsetPt SD ε d₂ b₂ j (by omega)) (oldOffsetPt SD ε d₂ b₂ (j + 1) hj)) := by
  let ι := (d₁ : G.Dart) × (d₂ : G.Dart) × Bool × Bool × Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1)
  let P : ι → ℝ → Prop := fun q ε₀ =>
   ∀ ε, 0 < ε → ε ≤ ε₀ →
    let a := (SD.pts q.1)[q.2.2.2.2.1.1]'(by have := SD.pts_len q.1; omega)
    let b := (SD.pts q.1)[q.2.2.2.2.1.1 + 1]'(by have := SD.pts_len q.1; omega)
    let c := (SD.pts q.2.1)[q.2.2.2.2.2.1]'(by have := SD.pts_len q.2.1; omega)
    let d := (SD.pts q.2.1)[q.2.2.2.2.2.1 + 1]'(by have := SD.pts_len q.2.1; omega)
    let a' := oldOffsetPt SD ε q.1 q.2.2.1 q.2.2.2.2.1.1 (by have := SD.pts_len q.1; omega)
    let b' := oldOffsetPt SD ε q.1 q.2.2.1 (q.2.2.2.2.1.1 + 1) (by have := SD.pts_len q.1; omega)
    let c' := oldOffsetPt SD ε q.2.1 q.2.2.2.1 q.2.2.2.2.2.1 (by have := SD.pts_len q.2.1; omega)
    let d' := oldOffsetPt SD ε q.2.1 q.2.2.2.1 (q.2.2.2.2.2.1 + 1) (by have := SD.pts_len q.2.1; omega)
    (segClosed a b ∩ segClosed c d = ∅ → segClosed a' b' ∩ segClosed c' d' = ∅) ∧
    (SegCross a b c d → SegCross a' b' c' d')
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
   (fun q => by
    by_cases hdisj : segClosed ((SD.pts q.1)[q.2.2.2.2.1.1]'(by have := SD.pts_len q.1; omega))
     ((SD.pts q.1)[q.2.2.2.2.1.1 + 1]'(by have := SD.pts_len q.1; omega)) ∩
     segClosed ((SD.pts q.2.1)[q.2.2.2.2.2.1]'(by have := SD.pts_len q.2.1; omega))
     ((SD.pts q.2.1)[q.2.2.2.2.2.1 + 1]'(by have := SD.pts_len q.2.1; omega)) = ∅
    · obtain ⟨ρ, hρ, Hopen⟩ := segClosed_disjoint_open _ _ _ _ hdisj
      obtain ⟨r₀, hr₀, Hnear⟩ := exists_oldOffsetPt_near SD ρ hρ
      exact ⟨r₀, hr₀, fun ε hε hle => ⟨fun _ => Hopen _ _ _ _
       (Hnear ε hε hle _ _ _ _) (Hnear ε hε hle _ _ _ _)
       (Hnear ε hε hle _ _ _ _) (Hnear ε hε hle _ _ _ _),
       fun hsc => (not_segCross_of_disjoint hdisj hsc).elim⟩⟩
    · by_cases hcr : SegCross ((SD.pts q.1)[q.2.2.2.2.1.1]'(by have := SD.pts_len q.1; omega))
       ((SD.pts q.1)[q.2.2.2.2.1.1 + 1]'(by have := SD.pts_len q.1; omega))
       ((SD.pts q.2.1)[q.2.2.2.2.2.1]'(by have := SD.pts_len q.2.1; omega))
       ((SD.pts q.2.1)[q.2.2.2.2.2.1 + 1]'(by have := SD.pts_len q.2.1; omega))
      · obtain ⟨ρ, hρ, Hopen⟩ := segCross_open _ _ _ _ hcr
        obtain ⟨r₀, hr₀, Hnear⟩ := exists_oldOffsetPt_near SD ρ hρ
        exact ⟨r₀, hr₀, fun ε hε hle => ⟨fun h => (hdisj h).elim, fun _ => Hopen _ _ _ _
         (Hnear ε hε hle _ _ _ _) (Hnear ε hε hle _ _ _ _)
         (Hnear ε hε hle _ _ _ _) (Hnear ε hε hle _ _ _ _)⟩⟩
      · exact ⟨1, one_pos, fun _ _ _ => ⟨fun h => (hdisj h).elim, fun h => (hcr h).elim⟩⟩)
  exact ⟨r, hr, fun ε hε hle d₁ d₂ _ b₁ b₂ i hi j hj _ =>
   H ⟨d₁, d₂, b₁, b₂, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ ε hε hle⟩
 have h7 : ∃ ε₇ > 0, ∀ ε, 0 < ε → ε ≤ ε₇ →
  ∀ (d₁ d₂ : G.Dart), d₁.fst = d₂.fst → d₁ ≠ d₂ →
  (((SD.pos d₁.fst).1 < ((SD.pts d₁)[1]'(by have := h4 d₁; omega)).1) ↔
   ((SD.pos d₁.fst).1 < ((SD.pts d₂)[1]'(by have := h4 d₂; omega)).1)) →
  ∀ b : Bool,
  cross2 (sub2 (oldOffsetPt SD ε d₁ b 1 (by have := h4 d₁; omega)) (doublePos SD ε (d₁.fst, b)))
   (sub2 (oldOffsetPt SD ε d₂ b 1 (by have := h4 d₂; omega)) (doublePos SD ε (d₁.fst, b))) ≠ 0 := by
  let ι := G.Dart × G.Dart × Bool
  let P : ι → ℝ → Prop := fun q ε₀ =>
   ∀ ε, 0 < ε → ε ≤ ε₀ →
    q.1.fst = q.2.1.fst → q.1 ≠ q.2.1 →
    (((SD.pos q.1.fst).1 < ((SD.pts q.1)[1]'(by have := h4 q.1; omega)).1) ↔
     ((SD.pos q.1.fst).1 < ((SD.pts q.2.1)[1]'(by have := h4 q.2.1; omega)).1)) →
    cross2 (sub2 (oldOffsetPt SD ε q.1 q.2.2 1 (by have := h4 q.1; omega)) (doublePos SD ε (q.1.fst, q.2.2)))
     (sub2 (oldOffsetPt SD ε q.2.1 q.2.2 1 (by have := h4 q.2.1; omega)) (doublePos SD ε (q.1.fst, q.2.2))) ≠ 0
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
   (fun ⟨d₁, d₂, b⟩ => by
    by_cases hcond : d₁.fst = d₂.fst ∧ d₁ ≠ d₂ ∧
     (((SD.pos d₁.fst).1 < ((SD.pts d₁)[1]'(by have := h4 d₁; omega)).1) ↔
      ((SD.pos d₁.fst).1 < ((SD.pts d₂)[1]'(by have := h4 d₂; omega)).1))
    · rcases hcond with ⟨hfst, hne, hside⟩
      have hcr := SD.distinct_exit_slopes d₁ d₂ hfst hne hside
      set p := SD.pos d₁.fst
      set q₁ := (SD.pts d₁)[1]'(by have := h4 d₁; omega)
      set q₂ := (SD.pts d₂)[1]'(by have := h4 d₂; omega)
      have ho : orient2 p q₁ q₂ ≠ 0 := hcr
      set M := 2 * (|q₁.1 - p.1| + |q₁.2 - p.2| + |q₂.1 - p.1| + |q₂.2 - p.2|) + 8
      have hM : 0 < M := by positivity
      set ρ := min 1 (|orient2 p q₁ q₂| / (2 * M))
      have hρ : 0 < ρ := lt_min one_pos (div_pos (abs_pos.mpr ho) (by linarith))
      obtain ⟨r₀, hr₀, Hnear⟩ := exists_oldOffsetPt_near SD ρ hρ
      refine ⟨r₀, hr₀, fun ε hε hle _ _ _ => ?_⟩
      have hp_eq : doublePos SD ε (d₁.fst, b) = oldOffsetPt SD ε d₁ b 0 (by have := h4 d₁; omega) :=
       (oldOffsetPt_zero SD ε d₁ b).symm
      have hhead : (SD.pts d₁)[0]'(by have := h4 d₁; omega) = p := by have := SD.pts_head d₁; rwa [List.head_eq_getElem_zero] at this
      have hnp : nearPt ρ p (doublePos SD ε (d₁.fst, b)) := by rw [hp_eq, ← hhead]; exact Hnear ε hε hle d₁ b 0 (by have := h4 d₁; omega)
      have hbd := orient2_cont_bound p q₁ q₂
       (doublePos SD ε (d₁.fst, b))
       (oldOffsetPt SD ε d₁ b 1 (by have := h4 d₁; omega))
       (oldOffsetPt SD ε d₂ b 1 (by have := h4 d₂; omega))
       ρ (le_of_lt hρ) (min_le_left _ _) hnp
       (Hnear ε hε hle d₁ b 1 (by have := h4 d₁; omega))
       (Hnear ε hε hle d₂ b 1 (by have := h4 d₂; omega))
      have hρM : ρ * M ≤ |orient2 p q₁ q₂| / 2 := by
       have : ρ ≤ |orient2 p q₁ q₂| / (2 * M) := min_le_right _ _
       calc ρ * M ≤ (|orient2 p q₁ q₂| / (2 * M)) * M := by nlinarith
        _ = |orient2 p q₁ q₂| / 2 := by field_simp
      have hdiff : |orient2 p q₁ q₂ - orient2 (doublePos SD ε (d₁.fst, b))
       (oldOffsetPt SD ε d₁ b 1 (by have := h4 d₁; omega))
       (oldOffsetPt SD ε d₂ b 1 (by have := h4 d₂; omega))| ≤ |orient2 p q₁ q₂| / 2 :=
       hbd.trans hρM
      intro hz
      have hz' : orient2 (doublePos SD ε (d₁.fst, b))
       (oldOffsetPt SD ε d₁ b 1 (by have := h4 d₁; omega))
       (oldOffsetPt SD ε d₂ b 1 (by have := h4 d₂; omega)) = 0 := hz
      rw [hz', sub_zero] at hdiff
      have : 0 < |orient2 p q₁ q₂| := abs_pos.mpr ho
      linarith
    · exact ⟨1, one_pos, fun _ _ _ h1' h2' h3' => (hcond ⟨h1', h2', h3'⟩).elim⟩)
  exact ⟨r, hr, fun ε hε hle d₁ d₂ hfst hne hside b => H (d₁, d₂, b) ε hε hle hfst hne hside⟩
 have h8 : ∃ ε₈ : ℝ, ε₈ > 0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₈ →
  ∀ (d₁ d₂ : G.Dart), d₁.fst = d₂.fst → d₁ ≠ d₂ →
  let p := SD.pos d₁.fst
  let q₁ := (SD.pts d₁)[1]'(by have := h4 d₁; omega)
  let q₂ := (SD.pts d₂)[1]'(by have := h4 d₂; omega)
  0 < (q₁.1 - p.1) * (q₂.1 - p.1) →
  (q₁.1 - p.1) * orient2 p q₁ q₂ < 0 →
  ∀ b₁ b₂ : Bool, b₁ ≠ b₂ →
  if vSign SD d₁.fst b₁ = 1 then
   segClosed (doublePos SD ε (d₁.fst, b₁)) (oldOffsetPt SD ε d₁ b₁ 1 (by have := h4 d₁; omega)) ∩
   segClosed (doublePos SD ε (d₂.fst, b₂)) (oldOffsetPt SD ε d₂ b₂ 1 (by have := h4 d₂; omega)) = ∅
  else
   SegCross (doublePos SD ε (d₁.fst, b₁)) (oldOffsetPt SD ε d₁ b₁ 1 (by have := h4 d₁; omega))
    (doublePos SD ε (d₂.fst, b₂)) (oldOffsetPt SD ε d₂ b₂ 1 (by have := h4 d₂; omega)) := by
  let ι := G.Dart × G.Dart
  let P : ι → ℝ → Prop := fun q ε₀ =>
   ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    q.1.fst = q.2.fst → q.1 ≠ q.2 →
    let p := SD.pos q.1.fst
    let q₁ := (SD.pts q.1)[1]'(by have := h4 q.1; omega)
    let q₂ := (SD.pts q.2)[1]'(by have := h4 q.2; omega)
    0 < (q₁.1 - p.1) * (q₂.1 - p.1) →
    (q₁.1 - p.1) * orient2 p q₁ q₂ < 0 →
    ∀ b₁ b₂ : Bool, b₁ ≠ b₂ →
    if vSign SD q.1.fst b₁ = 1 then
     segClosed (doublePos SD ε (q.1.fst, b₁)) (oldOffsetPt SD ε q.1 b₁ 1 (by have := h4 q.1; omega)) ∩
     segClosed (doublePos SD ε (q.2.fst, b₂)) (oldOffsetPt SD ε q.2 b₂ 1 (by have := h4 q.2; omega)) = ∅
    else
     SegCross (doublePos SD ε (q.1.fst, b₁)) (oldOffsetPt SD ε q.1 b₁ 1 (by have := h4 q.1; omega))
      (doublePos SD ε (q.2.fst, b₂)) (oldOffsetPt SD ε q.2 b₂ 1 (by have := h4 q.2; omega))
  obtain ⟨r, hr, H⟩ := exists_pos_forall P
   (fun _ _ _ _ hle h ε hε hε1 => h ε hε (hε1.trans hle))
   (fun ⟨d₁, d₂⟩ => by
    by_cases hcond : d₁.fst = d₂.fst ∧ d₁ ≠ d₂ ∧
     (0 : ℝ) < (((SD.pts d₁)[1]'(by have := h4 d₁; omega)).1 - (SD.pos d₁.fst).1) *
      (((SD.pts d₂)[1]'(by have := h4 d₂; omega)).1 - (SD.pos d₁.fst).1) ∧
     (((SD.pts d₁)[1]'(by have := h4 d₁; omega)).1 - (SD.pos d₁.fst).1) *
      orient2 (SD.pos d₁.fst) ((SD.pts d₁)[1]'(by have := h4 d₁; omega))
       ((SD.pts d₂)[1]'(by have := h4 d₂; omega)) < 0
    · rcases hcond with ⟨hfst, hne, hside, habove⟩
      set p := SD.pos d₁.fst
      set q₁ := (SD.pts d₁)[1]'(by have := h4 d₁; omega)
      set q₂ := (SD.pts d₂)[1]'(by have := h4 d₂; omega)
      set n₁ := smul2 (if exitSide SD d₁ then 1 else -1) (wpMiter SD d₁ 1 (le_refl 1) (by have := h4 d₁; omega))
      set n₂ := smul2 (if exitSide SD d₂ then 1 else -1) (wpMiter SD d₂ 1 (le_refl 1) (by have := h4 d₂; omega))
      obtain ⟨r₀, hr₀, Hss⟩ := stub_same_side_opp_copy p q₁ q₂ n₁ n₂ hside habove
      refine ⟨r₀, hr₀, fun ε hε hle _ _ _ _ b₁ b₂ hbne => ?_⟩
      obtain ⟨hdisj, hcr⟩ := Hss ε hε hle
      have hq1_eq : ∀ b, oldOffsetPt SD ε d₁ b 1 (by have := h4 d₁; omega) =
       add2 q₁ (smul2 (vSign SD d₁.fst b * ε) n₁) := by
       intro b
       rw [oldOffsetPt_interior SD ε d₁ b 1 (le_refl 1) (by have := h4 d₁; omega),
        offSign_eq_vSign_mul]
       ext <;> simp [q₁, n₁, add2, smul2] <;> ring
      have hq2_eq : ∀ b, oldOffsetPt SD ε d₂ b 1 (by have := h4 d₂; omega) =
       add2 q₂ (smul2 (vSign SD d₁.fst b * ε) n₂) := by
       intro b
       rw [oldOffsetPt_interior SD ε d₂ b 1 (le_refl 1) (by have := h4 d₂; omega),
        offSign_eq_vSign_mul, ← hfst]
       ext <;> simp [q₂, n₂, add2, smul2] <;> ring
      have hv2 : vSign SD d₁.fst b₂ = -vSign SD d₁.fst b₁ := vSign_ne_of_ne SD d₁.fst hbne.symm
      split_ifs with hv1
      · have hv2' : vSign SD d₁.fst b₂ = -1 := by linarith
        rw [hq1_eq, hq2_eq, ← hfst]
        unfold doublePos
        rw [hv1, hv2']
        simpa [p, one_mul, neg_one_mul, sub_eq_add_neg] using hdisj
      · have hv1' : vSign SD d₁.fst b₁ = -1 := by
         unfold vSign at hv1 ⊢; split_ifs at hv1 ⊢
         · exact (hv1 rfl).elim
         · rfl
        have hv2' : vSign SD d₁.fst b₂ = 1 := by linarith
        rw [hq1_eq, hq2_eq, ← hfst]
        unfold doublePos
        rw [hv1', hv2']
        simpa [p, one_mul, neg_one_mul, sub_eq_add_neg] using hcr
    · exact ⟨1, one_pos, fun _ _ _ h1' h2' h3' h4'' => (hcond ⟨h1', h2', h3', h4''⟩).elim⟩)
  exact ⟨r, hr, fun ε hε hle d₁ d₂ hfst hne hside habove b₁ b₂ hbne =>
   H (d₁, d₂) ε hε hle hfst hne hside habove b₁ b₂ hbne⟩
 obtain ⟨ε₁, hε₁, H₁⟩ := h1
 obtain ⟨ε₂, hε₂, H₂⟩ := h2
 obtain ⟨ε₃, hε₃, H₃⟩ := h3
 obtain ⟨ε₄, hε₄, H₄⟩ := h4'
 obtain ⟨ε₅, hε₅, H₅⟩ := h5
 obtain ⟨ε₆, hε₆, H₆⟩ := h6
 obtain ⟨ε₇, hε₇, H₇⟩ := h7
 obtain ⟨ε₈, hε₈, H₈⟩ := h8
 set ε := min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (min ε₅ ε₆) (min ε₇ ε₈))
 have hε : 0 < ε :=
  lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)) (lt_min (lt_min hε₅ hε₆) (lt_min hε₇ hε₈))
 refine ⟨ε, ⟨hε,
  H₁ ε hε (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)),
  (H₂ ε hε (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))).1,
  (H₂ ε hε (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))).2,
  H₃ ε hε (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)),
  H₄ ε hε (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)),
  H₅ ε hε (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)),
  H₆ ε hε (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)),
  H₇ ε hε (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)),
  H₈ ε hε (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))⟩⟩
open Classical in
lemma exists_doubleDeltaOk {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε) :
 ∃ δ : ℝ, DoubleDeltaOk SD h4 ε δ := by
 let P : G.Dart → ℝ → Prop := fun d δ₀ =>
  ∀ δ, 0 < δ → δ ≤ δ₀ →
   exitSide SD d = cSide SD d.fst →
   let v := d.fst
   let b_top := oldOffsetPt SD ε d (SD.sign v) 1 (by have := h4 d; omega)
   let b_bot := oldOffsetPt SD ε d (!(SD.sign v)) 1 (by have := h4 d; omega)
   let p_t := doublePos SD ε (v, SD.sign v)
   let p_b := doublePos SD ε (v, !(SD.sign v))
   let m := cMid SD δ v
   cross2 (sub2 b_top p_t) (sub2 m p_t) ≠ 0 ∧
   cross2 (sub2 b_bot p_b) (sub2 m p_b) ≠ 0 ∧
   segClosed p_t b_top ∩ segClosed m p_b = ∅ ∧
   segClosed p_b b_bot ∩ segClosed p_t m = ∅
 obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall P
  (fun _ _ _ _ hle h δ hδ hδ1 => h δ hδ (hδ1.trans hle))
  (fun d => by
   by_cases hside : exitSide SD d = cSide SD d.fst
   · set v := d.fst
     set p := SD.pos v
     set b_top := oldOffsetPt SD ε d (SD.sign v) 1 (by have := h4 d; omega)
     set b_bot := oldOffsetPt SD ε d (!(SD.sign v)) 1 (by have := h4 d; omega)
     set s_c := cSideSign SD v
     have hs : s_c = 1 ∨ s_c = -1 := by dsimp [s_c, cSideSign]; split_ifs <;> simp
     have htop_bot : 0 < s_c * (b_top.1 - p.1) ∧ 0 < s_c * (b_bot.1 - p.1) := by
      have hdx_top := hε.stub_dx d (SD.sign v)
      have hdx_bot := hε.stub_dx d (!(SD.sign v))
      dsimp [s_c, cSideSign]
      by_cases hc : cSide SD v = true
      · rw [hc, if_pos rfl]
        have hex : exitSide SD d = true := hside.trans hc
        have hlt : p.1 < ((SD.pts d)[1]'(by have := h4 d; omega)).1 := by unfold exitSide at hex; exact of_decide_eq_true hex
        exact ⟨by linarith [hdx_top.1 hlt], by linarith [hdx_bot.1 hlt]⟩
      · have hcf : cSide SD v = false := Bool.eq_false_iff.mpr hc
        rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hex : exitSide SD d = false := hside.trans hcf
        have hne := SD.exit_dx_ne d
        have hnot : ¬ (p.1 < ((SD.pts d)[1]'(by have := h4 d; omega)).1) := by unfold exitSide at hex; exact of_decide_eq_false hex
        have hlt : ((SD.pts d)[1]'(by have := h4 d; omega)).1 < p.1 :=
         lt_of_le_of_ne (not_lt.mp hnot) hne
        exact ⟨by linarith [hdx_top.2 hlt], by linarith [hdx_bot.2 hlt]⟩
     obtain ⟨r, hr, Hc⟩ := carc_vs_stub_same_side p b_top b_bot hε.eps_pos hs htop_bot.1 htop_bot.2
     refine ⟨r, hr, fun δ hδ hδle _ => ?_⟩
     have hpt : doublePos SD ε (v, SD.sign v) = (p.1, p.2 + ε) := by unfold doublePos vSign; simp [p]
     have hpb : doublePos SD ε (v, !(SD.sign v)) = (p.1, p.2 - ε) := by unfold doublePos vSign; cases SD.sign v <;> simp [p, sub_eq_add_neg]
     have hm : cMid SD δ v = (p.1 + s_c * δ, p.2) := rfl
     have hres := Hc δ hδ hδle
     dsimp only at hres ⊢
     rw [hpt, hpb, hm]
     exact hres
   · exact ⟨1, one_pos, fun _ _ _ h => (hside h).elim⟩)
 set δ := min δ₀ ε
 exact ⟨δ, ⟨lt_min hδ₀ hε.eps_pos, min_le_right _ _,
  fun d hside => H d δ (lt_min hδ₀ hε.eps_pos) (min_le_left _ _) hside⟩⟩
open Set
lemma doublePos_near {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) {ε : ℝ} (hε : 0 < ε) (v : V) (b : Bool) :
 nearPt ε (SD.pos v) (doublePos SD ε (v, b)) := by
 constructor
 · simp [doublePos, le_of_lt hε]
 · have : (SD.pos v).2 - (doublePos SD ε (v, b)).2 = -(vSign SD v b * ε) := by
    simp [doublePos]
   rw [this, abs_neg, abs_mul, vSign_abs, one_mul, abs_of_pos hε]
lemma cMid_near {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) (v : V) :
 nearPt ε (SD.pos v) (cMid SD δ v) := by
 have hcs : |cSideSign SD v| = 1 := by unfold cSideSign; split_ifs <;> simp
 constructor
 · have : (SD.pos v).1 - (cMid SD δ v).1 = -(cSideSign SD v * δ) := by simp [cMid]
   rw [this, abs_neg, abs_mul, hcs, one_mul, abs_of_pos hδ]; exact hδε
 · simp [cMid]; linarith
lemma nearPt_seg_disj_of_pos_sep {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε) {u v : V} (hne : u ≠ v)
 {a b c d : Pt}
 (ha : nearPt ε (SD.pos u) a) (hb : nearPt ε (SD.pos u) b)
 (hc : nearPt ε (SD.pos v) c) (hd : nearPt ε (SD.pos v) d) :
 segClosed a b ∩ segClosed c d = ∅ := by
 ext x
 simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨s, ⟨hs0, hs1⟩, hEq⟩
 have h1 := segPt_dist_le (SD.pos u) (SD.pos u) a b t ht0 ht1 ε ha hb
 have h2 := segPt_dist_le (SD.pos v) (SD.pos v) c d s hs0 hs1 ε hc hd
 have hpu : segPt (SD.pos u) (SD.pos u) t = SD.pos u := by ext <;> simp [segPt] <;> ring
 have hpv : segPt (SD.pos v) (SD.pos v) s = SD.pos v := by ext <;> simp [segPt] <;> ring
 rw [hpu] at h1; rw [hpv] at h2
 rw [hEq] at h2
 rcases hε.pos_sep u v hne with hx | hy
 · have htri : |(SD.pos u).1 - (SD.pos v).1| ≤
    |(SD.pos u).1 - (segPt a b t).1| + |(SD.pos v).1 - (segPt a b t).1| := by
    have : (SD.pos u).1 - (SD.pos v).1 =
     ((SD.pos u).1 - (segPt a b t).1) - ((SD.pos v).1 - (segPt a b t).1) := by ring
    rw [this]; exact abs_sub _ _
   linarith [h1.1, h2.1, hε.eps_pos]
 · have htri : |(SD.pos u).2 - (SD.pos v).2| ≤
    |(SD.pos u).2 - (segPt a b t).2| + |(SD.pos v).2 - (segPt a b t).2| := by
    have : (SD.pos u).2 - (SD.pos v).2 =
     ((SD.pos u).2 - (segPt a b t).2) - ((SD.pos v).2 - (segPt a b t).2) := by ring
    rw [this]; exact abs_sub _ _
   linarith [h1.2, h2.2, hε.eps_pos]
lemma doublePos_inj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε) :
 Function.Injective (doublePos SD ε) := by
 intro ⟨u, b₁⟩ ⟨v, b₂⟩ hEq
 by_cases huv : u = v
 · subst huv
   have hy := congrArg Prod.snd hEq
   simp only [doublePos] at hy
   have hvs : vSign SD u b₁ = vSign SD u b₂ := by
    have : (vSign SD u b₁ - vSign SD u b₂) * ε = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right (ne_of_gt hε.eps_pos)]
   have hb : b₁ = b₂ := by
    by_contra hbne
    have hneg := vSign_ne_of_ne SD u hbne
    have habs := vSign_abs SD u b₂
    rcases eq_or_eq_neg_of_abs_eq (by rw [habs] : |vSign SD u b₂| = 1) with h | h <;> linarith
   exact Prod.ext rfl hb
 · exfalso
   have hdisj := nearPt_seg_disj_of_pos_sep SD h4 hε huv
    (doublePos_near SD hε.eps_pos u b₁) (doublePos_near SD hε.eps_pos u b₁)
    (doublePos_near SD hε.eps_pos v b₂) (doublePos_near SD hε.eps_pos v b₂)
   have hmem : doublePos SD ε (u, b₁) ∈
    segClosed (doublePos SD ε (u, b₁)) (doublePos SD ε (u, b₁)) ∩
    segClosed (doublePos SD ε (v, b₂)) (doublePos SD ε (v, b₂)) :=
    ⟨⟨0, ⟨le_refl _, zero_le_one⟩, segPt_zero _ _⟩,
     ⟨0, ⟨le_refl _, zero_le_one⟩, by rw [segPt_zero, hEq]⟩⟩
   rw [hdisj] at hmem; exact hmem
lemma old_stub_dx_ne {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε) (d : G.Dart) (b : Bool) :
 (oldOffsetPt SD ε d b 1 (by have := h4 d; omega)).1 ≠ (doublePos SD ε (d.fst, b)).1 := by
 have hdx := hε.stub_dx d b
 rcases lt_or_gt_of_ne (SD.exit_dx_ne d) with hlt | hgt
 · exact ne_of_lt (hdx.2 hlt)
 · exact ne_of_gt (hdx.1 hgt)
lemma old_stub_side_iff {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε) (d : G.Dart) (b : Bool) :
 ((doublePos SD ε (d.fst, b)).1 < (oldOffsetPt SD ε d b 1 (by have := h4 d; omega)).1) ↔
 ((SD.pos d.fst).1 < ((SD.pts d)[1]'(by have := h4 d; omega)).1) := by
 have hdx := hε.stub_dx d b
 change ((SD.pos d.fst).1 < (oldOffsetPt SD ε d b 1 (by have := h4 d; omega)).1) ↔ _
 constructor
 · intro hlt
   rcases lt_or_gt_of_ne (SD.exit_dx_ne d) with h1 | h2
   · exfalso; linarith [hdx.2 h1]
   · exact h2
 · exact hdx.1
lemma old_seg_ne {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε)
 (d : G.Dart) (b : Bool) (i : ℕ) (hi : i + 1 < (SD.pts d).length) :
 oldOffsetPt SD ε d b i (by omega) ≠ oldOffsetPt SD ε d b (i + 1) hi := by
 by_cases h0 : i = 0
 · subst h0
   rw [oldOffsetPt_zero]
   intro hEq
   exact old_stub_dx_ne SD h4 hε d b (congrArg Prod.fst hEq).symm
 · by_cases hm : i + 2 = (SD.pts d).length
   · have hlen : (SD.pts d.symm).length = (SD.pts d).length := by rw [SD.pts_symm, List.length_reverse]
     have hs1 : oldOffsetPt SD ε d b i (by omega) =
      oldOffsetPt SD ε d.symm b 1 (by have := h4 d.symm; omega) := by
      rw [← oldOffsetPt_symm SD ε d b i (by omega)]
      congr 1; omega
     have hs2 : oldOffsetPt SD ε d b (i + 1) hi =
      oldOffsetPt SD ε d.symm b 0 (by have := h4 d.symm; omega) := by
      rw [← oldOffsetPt_symm SD ε d b (i + 1) hi]
      congr 1; omega
     rw [hs1, hs2, oldOffsetPt_zero]
     intro hEq
     exact old_stub_dx_ne SD h4 hε d.symm b (congrArg Prod.fst hEq)
   · have hi1 : 1 ≤ i := by omega
     have hi2 : i + 2 < (SD.pts d).length := by omega
     rw [oldOffsetPt_interior SD ε d b i hi1 (by omega),
      oldOffsetPt_interior SD ε d b (i + 1) (by omega) hi2]
     have hpar := offset_seg_parallel (s := offSign SD d b * ε) (SD.seg_ne d i hi)
      (dot2_wpMiter_right SD d i hi1 (by omega))
      (by
       have := dot2_wpMiter_left SD d (i + 1) (by omega) hi2
       simpa only [Nat.add_sub_cancel] using this)
     have hml := hε.mid_len d b i hi1 hi2
     have hu := normSq2_unitDir (SD.seg_ne d i hi)
     intro hEq
     have h0' : sub2 (add2 ((SD.pts d)[i + 1]'hi) (smul2 (offSign SD d b * ε) (wpMiter SD d (i + 1) (by omega) hi2)))
      (add2 ((SD.pts d)[i]'(by omega)) (smul2 (offSign SD d b * ε) (wpMiter SD d i hi1 (by omega)))) = (0, 0) := by
      rw [hEq]; ext <;> simp [sub2]
     rw [hpar] at h0'
     have hns : normSq2 (smul2 (norm2 (sub2 ((SD.pts d)[i + 1]'hi) ((SD.pts d)[i]'(by omega))) +
      offSign SD d b * ε * (dot2 (wpMiter SD d (i + 1) (by omega) hi2) (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi)) -
       dot2 (wpMiter SD d i hi1 (by omega)) (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi))))
      (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi))) = 0 := by
      rw [h0']; simp [normSq2]
     have hns' : normSq2 (smul2 (norm2 (sub2 ((SD.pts d)[i + 1]'hi) ((SD.pts d)[i]'(by omega))) +
      offSign SD d b * ε * (dot2 (wpMiter SD d (i + 1) (by omega) hi2) (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi)) -
       dot2 (wpMiter SD d i hi1 (by omega)) (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi))))
      (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi))) =
      (norm2 (sub2 ((SD.pts d)[i + 1]'hi) ((SD.pts d)[i]'(by omega))) +
      offSign SD d b * ε * (dot2 (wpMiter SD d (i + 1) (by omega) hi2) (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi)) -
       dot2 (wpMiter SD d i hi1 (by omega)) (unitDir ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi)))) ^ 2 * 1 := by
      rw [← hu]; simp [normSq2, smul2]; ring
     rw [hns', mul_one] at hns
     nlinarith
lemma old_consec_meet {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε)
 (d : G.Dart) (b : Bool) (i : ℕ) (hi : i + 2 < (SD.pts d).length) :
 SegMeetAt (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) (by omega))
  (oldOffsetPt SD ε d b (i + 1) (by omega)) (oldOffsetPt SD ε d b (i + 2) hi)
  (oldOffsetPt SD ε d b (i + 1) (by omega)) := by
 by_cases h0 : i = 0
 · subst h0
   have hhead : (SD.pts d)[0]'(by have := h4 d; omega) = SD.pos d.fst := by have := SD.pts_head d; rwa [List.head_eq_getElem_zero] at this
   rw [oldOffsetPt_zero,
    oldOffsetPt_interior SD ε d b 1 (le_refl 1) (by omega),
    oldOffsetPt_interior SD ε d b 2 (by omega) (by have := h4 d; omega),
    wpMiter_one SD h4 hcol d]
   have hml := hε.mid_len d b 1 (le_refl 1) (by have := h4 d; omega)
   rw [wpMiter_one SD h4 hcol d] at hml
   have hdp : doublePos SD ε (d.fst, b) =
    (((SD.pts d)[0]'(by have := h4 d; omega)).1, ((SD.pts d)[0]'(by have := h4 d; omega)).2 + vSign SD d.fst b * ε) := by
    rw [hhead]; rfl
   rw [hdp]
   exact stub_to_mid_same_meetAt (s := offSign SD d b) (SD.seg_ne d 0 (by omega))
    (SD.seg_ne d 1 (by omega)) (hcol d)
    (vSign_abs SD d.fst b) hε.eps_pos (hε.stub_len d)
    (by have := dot2_wpMiter_left SD d 2 (by omega) (by have := h4 d; omega); simpa only [Nat.add_sub_cancel] using this)
    (by dsimp only at hml; rw [hcol d] at hml; exact hml)
 · by_cases hm : i + 3 = (SD.pts d).length
   · have hlen : (SD.pts d.symm).length = (SD.pts d).length := by rw [SD.pts_symm, List.length_reverse]
     have hs0 : oldOffsetPt SD ε d b i (by omega) =
      oldOffsetPt SD ε d.symm b 2 (by have := h4 d.symm; omega) := by
      rw [← oldOffsetPt_symm SD ε d b i (by omega)]; congr 1; omega
     have hs1 : oldOffsetPt SD ε d b (i + 1) (by omega) =
      oldOffsetPt SD ε d.symm b 1 (by have := h4 d.symm; omega) := by
      rw [← oldOffsetPt_symm SD ε d b (i + 1) (by omega)]; congr 1; omega
     have hs2 : oldOffsetPt SD ε d b (i + 2) hi =
      oldOffsetPt SD ε d.symm b 0 (by have := h4 d.symm; omega) := by
      rw [← oldOffsetPt_symm SD ε d b (i + 2) hi]; congr 1; omega
     rw [hs0, hs1, hs2]
     have hhead : (SD.pts d.symm)[0]'(by have := h4 d.symm; omega) = SD.pos d.symm.fst := by have := SD.pts_head d.symm; rwa [List.head_eq_getElem_zero] at this
     rw [oldOffsetPt_zero,
      oldOffsetPt_interior SD ε d.symm b 1 (le_refl 1) (by have := h4 d.symm; omega),
      oldOffsetPt_interior SD ε d.symm b 2 (by omega) (by have := h4 d.symm; omega),
      wpMiter_one SD h4 hcol d.symm]
     have hml := hε.mid_len d.symm b 1 (le_refl 1) (by have := h4 d.symm; omega)
     rw [wpMiter_one SD h4 hcol d.symm] at hml
     have hdp : doublePos SD ε (d.symm.fst, b) =
      (((SD.pts d.symm)[0]'(by have := h4 d.symm; omega)).1,
       ((SD.pts d.symm)[0]'(by have := h4 d.symm; omega)).2 + vSign SD d.symm.fst b * ε) := by
      rw [hhead]; rfl
     rw [hdp]
     have hsm := stub_to_mid_same_meetAt (s := offSign SD d.symm b)
      (SD.seg_ne d.symm 0 (by have := h4 d.symm; omega))
      (SD.seg_ne d.symm 1 (by have := h4 d.symm; omega)) (hcol d.symm)
      (vSign_abs SD d.symm.fst b) hε.eps_pos (hε.stub_len d.symm)
      (by have := dot2_wpMiter_left SD d.symm 2 (by omega) (by have := h4 d.symm; omega); simpa only [Nat.add_sub_cancel] using this)
      (by dsimp only at hml; rw [hcol d.symm] at hml; exact hml)
     have hsm' := segMeetAt_symm_left (segMeetAt_symm_right hsm)
     unfold SegMeetAt at hsm' ⊢
     rw [inter_comm]
     exact hsm'
   · have hi1 : 1 ≤ i := by omega
     have hi3 : i + 3 < (SD.pts d).length := by omega
     rw [oldOffsetPt_interior SD ε d b i hi1 (by omega),
      oldOffsetPt_interior SD ε d b (i + 1) (by omega) (by omega),
      oldOffsetPt_interior SD ε d b (i + 2) (by omega) hi3]
     have hpar1 := offset_seg_parallel (s := offSign SD d b * ε) (SD.seg_ne d i (by omega))
      (dot2_wpMiter_right SD d i hi1 (by omega))
      (by have := dot2_wpMiter_left SD d (i + 1) (by omega) (by omega); simpa only [Nat.add_sub_cancel] using this)
     have hpar2 := offset_seg_parallel (s := offSign SD d b * ε) (SD.seg_ne d (i + 1) (by omega))
      (dot2_wpMiter_right SD d (i + 1) (by omega) (by omega))
      (by
       have h := dot2_wpMiter_left SD d (i + 2) (by omega) hi3
       have he1 : (SD.pts d)[i + 2 - 1]'(by omega) = (SD.pts d)[i + 1]'(by omega) := by congr 1
       have he2 : (SD.pts d)[i + 2]'(by omega) = (SD.pts d)[i + 1 + 1]'(by omega) := by congr 1
       rw [he1, he2] at h; exact h)
     exact segMeetAt_of_dir
      (hε.mid_len d b i hi1 (by omega))
      (hε.mid_len d b (i + 1) (by omega) hi3)
      (normSq2_unitDir (SD.seg_ne d i (by omega)))
      (normSq2_unitDir (SD.seg_ne d (i + 1) (by omega)))
      (unitDir_add_ne_zero_of_consec_meet (SD.seg_ne d i (by omega)) (SD.seg_ne d (i + 1) (by omega))
       (SD.consec_meet d i hi))
      hpar1 hpar2
lemma old_same_dart_opp_disj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε)
 (d : G.Dart) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
 (i : ℕ) (hi : i + 1 < (SD.pts d).length)
 (j : ℕ) (hj : j + 1 < (SD.pts d).length) :
 segClosed (oldOffsetPt SD ε d b₁ i (by omega)) (oldOffsetPt SD ε d b₁ (i + 1) hi) ∩
 segClosed (oldOffsetPt SD ε d b₂ j (by omega)) (oldOffsetPt SD ε d b₂ (j + 1) hj) = ∅ := by
 have hb2 : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
 subst hb2
 have hoff_neg : offSign SD d (!b₁) = -offSign SD d b₁ := offSign_not SD d b₁
 have hsame_idx : ∀ (e : G.Dart) (c : Bool) (k : ℕ) (hk : k + 1 < (SD.pts e).length),
  segClosed (oldOffsetPt SD ε e c k (by omega)) (oldOffsetPt SD ε e c (k + 1) hk) ∩
  segClosed (oldOffsetPt SD ε e (!c) k (by omega)) (oldOffsetPt SD ε e (!c) (k + 1) hk) = ∅ := by
  intro e c k hk
  by_cases hk0 : k = 0
  · subst hk0
    have hhead : (SD.pts e)[0]'(by have := h4 e; omega) = SD.pos e.fst := by have := SD.pts_head e; rwa [List.head_eq_getElem_zero] at this
    rw [oldOffsetPt_zero, oldOffsetPt_zero,
     oldOffsetPt_interior SD ε e c 1 (le_refl 1) (by have := h4 e; omega),
     oldOffsetPt_interior SD ε e (!c) 1 (le_refl 1) (by have := h4 e; omega),
     wpMiter_one SD h4 hcol e, offSign_eq_vSign_mul, offSign_eq_vSign_mul, vSign_not]
    have hst := stub_same_edge_disjoint hε.eps_pos (SD.exit_dx_ne e)
    have hs_eq : (if exitSide SD e then (1 : ℝ) else -1) =
     (if (SD.pos e.fst).1 < ((SD.pts e)[1]'(by have := h4 e; omega)).1 then 1 else -1) := by
     unfold exitSide; split_ifs with h1 h2 <;> simp_all
    rw [hs_eq]
    have hv : vSign SD e.fst c = 1 ∨ vSign SD e.fst c = -1 := by unfold vSign; split_ifs <;> simp
    rcases hv with hv1 | hv2
    · rw [doublePos, doublePos, vSign_not, hv1]
      convert hst using 2 <;> (ext <;> simp [add2, smul2, hhead] <;> ring)
    · rw [doublePos, doublePos, vSign_not, hv2, inter_comm]
      convert hst using 2 <;> (ext <;> simp [add2, smul2, hhead] <;> ring)
  · by_cases hkm : k + 2 = (SD.pts e).length
    · have hlen : (SD.pts e.symm).length = (SD.pts e).length := by rw [SD.pts_symm, List.length_reverse]
      have he1 : oldOffsetPt SD ε e c k (by omega) = oldOffsetPt SD ε e.symm c 1 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e c k (by omega)]; congr 1; omega
      have he2 : oldOffsetPt SD ε e c (k + 1) hk = oldOffsetPt SD ε e.symm c 0 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e c (k + 1) hk]; congr 1; omega
      have he3 : oldOffsetPt SD ε e (!c) k (by omega) = oldOffsetPt SD ε e.symm (!c) 1 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e (!c) k (by omega)]; congr 1; omega
      have he4 : oldOffsetPt SD ε e (!c) (k + 1) hk = oldOffsetPt SD ε e.symm (!c) 0 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e (!c) (k + 1) hk]; congr 1; omega
      rw [he1, he2, he3, he4,
       segClosed_symm (oldOffsetPt SD ε e.symm c 0 _) (oldOffsetPt SD ε e.symm c 1 _),
       segClosed_symm (oldOffsetPt SD ε e.symm (!c) 0 _) (oldOffsetPt SD ε e.symm (!c) 1 _)]
      have hhead : (SD.pts e.symm)[0]'(by have := h4 e.symm; omega) = SD.pos e.symm.fst := by have := SD.pts_head e.symm; rwa [List.head_eq_getElem_zero] at this
      rw [oldOffsetPt_zero, oldOffsetPt_zero,
       oldOffsetPt_interior SD ε e.symm c 1 (le_refl 1) (by have := h4 e.symm; omega),
       oldOffsetPt_interior SD ε e.symm (!c) 1 (le_refl 1) (by have := h4 e.symm; omega),
       wpMiter_one SD h4 hcol e.symm, offSign_eq_vSign_mul, offSign_eq_vSign_mul, vSign_not]
      have hst := stub_same_edge_disjoint hε.eps_pos (SD.exit_dx_ne e.symm)
      have hs_eq : (if exitSide SD e.symm then (1 : ℝ) else -1) =
       (if (SD.pos e.symm.fst).1 < ((SD.pts e.symm)[1]'(by have := h4 e.symm; omega)).1 then 1 else -1) := by
       unfold exitSide
       by_cases hlt : (SD.pos e.symm.fst).1 < ((SD.pts e.symm)[1]'(by have := h4 e.symm; omega)).1 <;>
        simp [hlt]
      rw [hs_eq]
      have hv : vSign SD e.symm.fst c = 1 ∨ vSign SD e.symm.fst c = -1 := by unfold vSign; split_ifs <;> simp
      rcases hv with hv1 | hv2
      · rw [doublePos, doublePos, vSign_not, hv1]
        by_cases hlt : (SD.pos e.symm.fst).1 < ((SD.pts e.symm)[1]'(by have := h4 e.symm; omega)).1
        · simp only [hlt, ↓reduceIte] at hst ⊢
          convert hst using 2 <;> (ext <;> simp [add2, smul2, hhead] <;> ring)
        · simp only [hlt, ↓reduceIte] at hst ⊢
          convert hst using 2 <;> (ext <;> simp [add2, smul2, hhead] <;> ring)
      · rw [doublePos, doublePos, vSign_not, hv2, inter_comm]
        by_cases hlt : (SD.pos e.symm.fst).1 < ((SD.pts e.symm)[1]'(by have := h4 e.symm; omega)).1
        · simp only [hlt, ↓reduceIte] at hst ⊢
          convert hst using 2 <;> (ext <;> simp [add2, smul2, hhead] <;> ring)
        · simp only [hlt, ↓reduceIte] at hst ⊢
          convert hst using 2 <;> (ext <;> simp [add2, smul2, hhead] <;> ring)
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k + 2 < (SD.pts e).length := by omega
      rw [oldOffsetPt_interior SD ε e c k hk1 (by omega),
       oldOffsetPt_interior SD ε e c (k + 1) (by omega) hk2,
       oldOffsetPt_interior SD ε e (!c) k hk1 (by omega),
       oldOffsetPt_interior SD ε e (!c) (k + 1) (by omega) hk2,
       offSign_not]
      have ho : offSign SD e c = 1 ∨ offSign SD e c = -1 := by unfold offSign; split_ifs <;> simp
      rcases ho with ho1 | ho2
      · rw [ho1, one_mul, neg_one_mul]
        exact offset_same_seg_disjoint hε.eps_pos (SD.seg_ne e k hk)
         (dot2_wpMiter_right SD e k hk1 (by omega))
         (by have := dot2_wpMiter_left SD e (k + 1) (by omega) hk2; simpa only [Nat.add_sub_cancel] using this)
      · rw [ho2, neg_one_mul, neg_neg, one_mul, inter_comm]
        exact offset_same_seg_disjoint hε.eps_pos (SD.seg_ne e k hk)
         (dot2_wpMiter_right SD e k hk1 (by omega))
         (by have := dot2_wpMiter_left SD e (k + 1) (by omega) hk2; simpa only [Nat.add_sub_cancel] using this)
 have hadj_idx : ∀ (e : G.Dart) (c : Bool) (k : ℕ) (hk : k + 2 < (SD.pts e).length),
  segClosed (oldOffsetPt SD ε e c k (by omega)) (oldOffsetPt SD ε e c (k + 1) (by omega)) ∩
  segClosed (oldOffsetPt SD ε e (!c) (k + 1) (by omega)) (oldOffsetPt SD ε e (!c) (k + 2) hk) = ∅ := by
  intro e c k hk
  by_cases hk0 : k = 0
  · subst hk0
    have hhead : (SD.pts e)[0]'(by have := h4 e; omega) = SD.pos e.fst := by have := SD.pts_head e; rwa [List.head_eq_getElem_zero] at this
    rw [oldOffsetPt_zero,
     oldOffsetPt_interior SD ε e c 1 (le_refl 1) (by have := h4 e; omega),
     oldOffsetPt_interior SD ε e (!c) 1 (le_refl 1) (by have := h4 e; omega),
     oldOffsetPt_interior SD ε e (!c) 2 (by omega) (by have := h4 e; omega),
     wpMiter_one SD h4 hcol e, offSign_not]
    have hml := hε.mid_len e (!c) 1 (le_refl 1) (by have := h4 e; omega)
    rw [wpMiter_one SD h4 hcol e, offSign_not] at hml
    have hdp : doublePos SD ε (e.fst, c) =
     (((SD.pts e)[0]'(by have := h4 e; omega)).1, ((SD.pts e)[0]'(by have := h4 e; omega)).2 + vSign SD e.fst c * ε) := by
     rw [hhead]; rfl
    rw [hdp]
    exact stub_to_mid_opp_disjoint (SD.seg_ne e 0 (by omega)) (SD.seg_ne e 1 (by omega)) (hcol e)
     (vSign_abs SD e.fst c) (offSign_ne_zero SD e c) hε.eps_pos (hε.stub_len e)
     (by have := dot2_wpMiter_left SD e 2 (by omega) (by have := h4 e; omega); simpa only [Nat.add_sub_cancel] using this)
     (by dsimp only at hml; rw [hcol e] at hml; exact hml)
  · by_cases hkm : k + 3 = (SD.pts e).length
    · have hlen : (SD.pts e.symm).length = (SD.pts e).length := by rw [SD.pts_symm, List.length_reverse]
      have hs0 : oldOffsetPt SD ε e c k (by omega) = oldOffsetPt SD ε e.symm c 2 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e c k (by omega)]; congr 1; omega
      have hs1 : oldOffsetPt SD ε e c (k + 1) (by omega) = oldOffsetPt SD ε e.symm c 1 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e c (k + 1) (by omega)]; congr 1; omega
      have hs2 : oldOffsetPt SD ε e (!c) (k + 1) (by omega) = oldOffsetPt SD ε e.symm (!c) 1 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e (!c) (k + 1) (by omega)]; congr 1; omega
      have hs3 : oldOffsetPt SD ε e (!c) (k + 2) hk = oldOffsetPt SD ε e.symm (!c) 0 (by have := h4 e.symm; omega) := by rw [← oldOffsetPt_symm SD ε e (!c) (k + 2) hk]; congr 1; omega
      rw [hs0, hs1, hs2, hs3, inter_comm,
       segClosed_symm (oldOffsetPt SD ε e.symm (!c) 0 _) (oldOffsetPt SD ε e.symm (!c) 1 _),
       segClosed_symm (oldOffsetPt SD ε e.symm c 1 _) (oldOffsetPt SD ε e.symm c 2 _)]
      have hhead : (SD.pts e.symm)[0]'(by have := h4 e.symm; omega) = SD.pos e.symm.fst := by have := SD.pts_head e.symm; rwa [List.head_eq_getElem_zero] at this
      rw [oldOffsetPt_zero,
       oldOffsetPt_interior SD ε e.symm (!c) 1 (le_refl 1) (by have := h4 e.symm; omega),
       oldOffsetPt_interior SD ε e.symm c 1 (le_refl 1) (by have := h4 e.symm; omega),
       oldOffsetPt_interior SD ε e.symm c 2 (by omega) (by have := h4 e.symm; omega),
       wpMiter_one SD h4 hcol e.symm]
      have hml := hε.mid_len e.symm c 1 (le_refl 1) (by have := h4 e.symm; omega)
      have hneg_off : -offSign SD e.symm (!c) = offSign SD e.symm c := by rw [offSign_not]; ring
      rw [wpMiter_one SD h4 hcol e.symm, ← hneg_off] at hml
      have hdp : doublePos SD ε (e.symm.fst, !c) =
       (((SD.pts e.symm)[0]'(by have := h4 e.symm; omega)).1,
        ((SD.pts e.symm)[0]'(by have := h4 e.symm; omega)).2 + vSign SD e.symm.fst (!c) * ε) := by
       rw [hhead]; rfl
      rw [hdp, ← hneg_off]
      exact stub_to_mid_opp_disjoint (SD.seg_ne e.symm 0 (by have := h4 e.symm; omega))
       (SD.seg_ne e.symm 1 (by have := h4 e.symm; omega)) (hcol e.symm)
       (vSign_abs SD e.symm.fst (!c)) (offSign_ne_zero SD e.symm (!c)) hε.eps_pos (hε.stub_len e.symm)
       (by have := dot2_wpMiter_left SD e.symm 2 (by omega) (by have := h4 e.symm; omega); simpa only [Nat.add_sub_cancel] using this)
       (by dsimp only at hml; rw [hcol e.symm] at hml; exact hml)
    · have hk1 : 1 ≤ k := by omega
      have hk3 : k + 3 < (SD.pts e).length := by omega
      rw [oldOffsetPt_interior SD ε e c k hk1 (by omega),
       oldOffsetPt_interior SD ε e c (k + 1) (by omega) (by omega),
       oldOffsetPt_interior SD ε e (!c) (k + 1) (by omega) (by omega),
       oldOffsetPt_interior SD ε e (!c) (k + 2) (by omega) hk3,
       offSign_not]
      have hml1 := hε.mid_len e c k hk1 (by omega)
      have hml2 := hε.mid_len e (!c) (k + 1) (by omega) hk3
      rw [offSign_not] at hml2
      have ho : offSign SD e c = 1 ∨ offSign SD e c = -1 := by unfold offSign; split_ifs <;> simp
      rcases ho with ho1 | ho2
      · rw [ho1, one_mul] at hml1
        rw [ho1, neg_one_mul] at hml2
        rw [ho1, one_mul, neg_one_mul]
        exact offset_consec_opposite_disjoint hε.eps_pos
         (SD.seg_ne e k (by omega)) (SD.seg_ne e (k + 1) (by omega)) (SD.consec_meet e k hk)
         (dot2_wpMiter_right SD e k hk1 (by omega))
         (by
          have h := dot2_wpMiter_left SD e (k + 2) (by omega) hk3
          have he1 : (SD.pts e)[k + 2 - 1]'(by omega) = (SD.pts e)[k + 1]'(by omega) := by congr 1
          have he2 : (SD.pts e)[k + 2]'(by omega) = (SD.pts e)[k + 1 + 1]'(by omega) := by congr 1
          rw [he1, he2] at h; exact h)
         (by simpa [wpMiter, Nat.add_sub_cancel] using hml1)
         (by simpa [wpMiter, Nat.add_sub_cancel] using hml2)
      · have hlen : (SD.pts e.symm).length = (SD.pts e).length := by rw [SD.pts_symm, List.length_reverse]
        rw [← oldOffsetPt_interior SD ε e c k hk1 (by omega),
         ← oldOffsetPt_interior SD ε e c (k + 1) (by omega) (by omega),
         ← offSign_not SD e c,
         ← oldOffsetPt_interior SD ε e (!c) (k + 1) (by omega) (by omega),
         ← oldOffsetPt_interior SD ε e (!c) (k + 2) (by omega) hk3]
        set k' := (SD.pts e).length - 3 - k
        have hk'1 : 1 ≤ k' := by omega
        have hk'3 : k' + 3 < (SD.pts e.symm).length := by omega
        have hs0 : oldOffsetPt SD ε e c k (by omega) = oldOffsetPt SD ε e.symm c (k' + 2) (by omega) := by rw [← oldOffsetPt_symm SD ε e c k (by omega)]; congr 1; omega
        have hs1 : oldOffsetPt SD ε e c (k + 1) (by omega) = oldOffsetPt SD ε e.symm c (k' + 1) (by omega) := by rw [← oldOffsetPt_symm SD ε e c (k + 1) (by omega)]; congr 1; omega
        have hs2 : oldOffsetPt SD ε e (!c) (k + 1) (by omega) = oldOffsetPt SD ε e.symm (!c) (k' + 1) (by omega) := by rw [← oldOffsetPt_symm SD ε e (!c) (k + 1) (by omega)]; congr 1; omega
        have hs3 : oldOffsetPt SD ε e (!c) (k + 2) hk = oldOffsetPt SD ε e.symm (!c) k' (by omega) := by rw [← oldOffsetPt_symm SD ε e (!c) (k + 2) hk]; congr 1; omega
        rw [hs0, hs1, hs2, hs3, inter_comm,
         segClosed_symm (oldOffsetPt SD ε e.symm (!c) k' _) (oldOffsetPt SD ε e.symm (!c) (k' + 1) _),
         segClosed_symm (oldOffsetPt SD ε e.symm c (k' + 1) _) (oldOffsetPt SD ε e.symm c (k' + 2) _)]
        rw [oldOffsetPt_interior SD ε e.symm (!c) k' hk'1 (by omega),
         oldOffsetPt_interior SD ε e.symm (!c) (k' + 1) (by omega) (by omega),
         oldOffsetPt_interior SD ε e.symm c (k' + 1) (by omega) (by omega),
         oldOffsetPt_interior SD ε e.symm c (k' + 2) (by omega) hk'3]
        have ho' : offSign SD e.symm (!c) = -1 := by rw [offSign_symm, offSign_not, ho2]; ring
        have ho'' : offSign SD e.symm c = 1 := by rw [offSign_symm, ho2]; ring
        set u₁ := unitDir ((SD.pts e.symm)[k']'(by omega)) ((SD.pts e.symm)[k' + 1]'(by omega))
        set u₂ := unitDir ((SD.pts e.symm)[k' + 1]'(by omega)) ((SD.pts e.symm)[k' + 2]'(by omega))
        have hu₁ := normSq2_unitDir (SD.seg_ne e.symm k' (by omega))
        have hu₂ := normSq2_unitDir (SD.seg_ne e.symm (k' + 1) (by omega))
        have hsum := unitDir_add_ne_zero_of_consec_meet (SD.seg_ne e.symm k' (by omega))
         (SD.seg_ne e.symm (k' + 1) (by omega)) (SD.consec_meet e.symm k' (by omega))
        have h1d := one_add_dot2_pos_of_unit hu₁ hu₂ hsum
        set w₁ := wpMiter SD e.symm k' hk'1 (by omega)
        set w₂ := wpMiter SD e.symm (k' + 1) (by omega) (by omega)
        set w₃ := wpMiter SD e.symm (k' + 2) (by omega) hk'3
        have hw₂_eq : w₂ = miter u₁ u₂ := by dsimp [w₂, wpMiter, u₁, u₂]
        have hw₂_l : dot2 w₂ (rot90 u₁) = 1 := by rw [hw₂_eq]; exact dot2_miter_left hu₁ hu₂ hsum
        have hw₂_r : dot2 w₂ (rot90 u₂) = 1 := by rw [hw₂_eq]; exact dot2_miter_right hu₁ hu₂ hsum
        have hw₂_sum : dot2 w₂ (add2 u₁ u₂) = 0 := by rw [hw₂_eq]; exact dot2_miter_sum u₁ u₂
        have hlen1 := hε.mid_len e.symm (!c) k' hk'1 (by omega)
        have hlen2 := hε.mid_len e.symm c (k' + 1) (by omega) hk'3
        have hpar1 := offset_seg_parallel (s := offSign SD e.symm (!c) * ε) (SD.seg_ne e.symm k' (by omega))
         (dot2_wpMiter_right SD e.symm k' hk'1 (by omega))
         (by have := dot2_wpMiter_left SD e.symm (k' + 1) (by omega) (by omega); simpa only [Nat.add_sub_cancel] using this)
        have hpar2 := offset_seg_parallel (s := offSign SD e.symm c * ε) (SD.seg_ne e.symm (k' + 1) (by omega))
         (dot2_wpMiter_right SD e.symm (k' + 1) (by omega) (by omega))
         (by
          have h := dot2_wpMiter_left SD e.symm (k' + 2) (by omega) hk'3
          have he1 : (SD.pts e.symm)[k' + 2 - 1]'(by omega) = (SD.pts e.symm)[k' + 1]'(by omega) := by congr 1
          have he2 : (SD.pts e.symm)[k' + 2]'(by omega) = (SD.pts e.symm)[k' + 1 + 1]'(by omega) := by congr 1
          rw [he1, he2] at h; exact h)
        set q₀ := (SD.pts e.symm)[k' + 1]'(by omega)
        set vsep := add2 u₁ u₂
        have hdu1 : dot2 u₁ vsep = 1 + dot2 u₁ u₂ := by
         have : dot2 u₁ vsep = normSq2 u₁ + dot2 u₁ u₂ := by simp [dot2, add2, normSq2, vsep]; ring
         rw [this, hu₁]
        have hdu2 : dot2 u₂ vsep = 1 + dot2 u₁ u₂ := by
         have : dot2 u₂ vsep = normSq2 u₂ + dot2 u₁ u₂ := by simp [dot2, add2, normSq2, vsep]; ring
         rw [this, hu₂]
        have hne_pts : add2 q₀ (smul2 (offSign SD e.symm (!c) * ε) w₂) ≠
         add2 q₀ (smul2 (offSign SD e.symm c * ε) w₂) := by
         intro hEq
         have h1 : dot2 (sub2 (add2 q₀ (smul2 (offSign SD e.symm (!c) * ε) w₂)) q₀) (rot90 u₁) = -ε := by
          have : dot2 (sub2 (add2 q₀ (smul2 (offSign SD e.symm (!c) * ε) w₂)) q₀) (rot90 u₁) =
           (offSign SD e.symm (!c) * ε) * dot2 w₂ (rot90 u₁) := by simp [sub2, add2, smul2, dot2]; ring
          rw [this, ho', hw₂_l]; ring
         have h2 : dot2 (sub2 (add2 q₀ (smul2 (offSign SD e.symm c * ε) w₂)) q₀) (rot90 u₁) = ε := by
          have : dot2 (sub2 (add2 q₀ (smul2 (offSign SD e.symm c * ε) w₂)) q₀) (rot90 u₁) =
           (offSign SD e.symm c * ε) * dot2 w₂ (rot90 u₁) := by simp [sub2, add2, smul2, dot2]; ring
          rw [this, ho'', hw₂_l]; ring
         rw [hEq] at h1; linarith [hε.eps_pos]
        let p₁ := add2 ((SD.pts e.symm)[k']'(by omega)) (smul2 (offSign SD e.symm (!c) * ε) w₁)
        let p₂ := add2 q₀ (smul2 (offSign SD e.symm (!c) * ε) w₂)
        let p₃ := add2 q₀ (smul2 (offSign SD e.symm c * ε) w₂)
        let p₄ := add2 ((SD.pts e.symm)[k' + 2]'(by omega)) (smul2 (offSign SD e.symm c * ε) w₃)
        refine segClosed_disjoint_of_halfspace p₁ p₂ p₃ p₄ q₀ vsep ?_ ?_ hne_pts
        · rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hx : sub2 (segPt p₁ p₂ t) q₀ =
           add2 (smul2 (offSign SD e.symm (!c) * ε) w₂)
            (smul2 (-(1 - t)) (sub2 p₂ p₁)) := by
           ext <;> simp [p₁, p₂, segPt, sub2, add2, smul2] <;> ring
          have hdotx : dot2 (sub2 (segPt p₁ p₂ t) q₀) vsep =
           -(1 - t) * (norm2 (sub2 q₀ ((SD.pts e.symm)[k']'(by omega))) +
            (offSign SD e.symm (!c) * ε) * (dot2 w₂ u₁ - dot2 w₁ u₁)) * (1 + dot2 u₁ u₂) := by
           rw [hx]; dsimp only [p₁, p₂]; rw [hpar1]
           have : dot2 (add2 (smul2 (offSign SD e.symm (!c) * ε) w₂)
            (smul2 (-(1 - t)) (smul2 (norm2 (sub2 q₀ ((SD.pts e.symm)[k']'(by omega))) +
             (offSign SD e.symm (!c) * ε) * (dot2 w₂ u₁ - dot2 w₁ u₁)) u₁))) vsep =
            (offSign SD e.symm (!c) * ε) * dot2 w₂ vsep +
            (-(1 - t)) * (norm2 (sub2 q₀ ((SD.pts e.symm)[k']'(by omega))) +
             (offSign SD e.symm (!c) * ε) * (dot2 w₂ u₁ - dot2 w₁ u₁)) * dot2 u₁ vsep := by
            simp [dot2, add2, smul2]; ring
           rw [this, hw₂_sum, hdu1]; ring
          rw [hdotx]
          have hprod : 0 < (norm2 (sub2 q₀ ((SD.pts e.symm)[k']'(by omega))) +
           (offSign SD e.symm (!c) * ε) * (dot2 w₂ u₁ - dot2 w₁ u₁)) * (1 + dot2 u₁ u₂) :=
           mul_pos hlen1 h1d
          set L1 := norm2 (sub2 q₀ ((SD.pts e.symm)[k']'(by omega))) +
           (offSign SD e.symm (!c) * ε) * (dot2 w₂ u₁ - dot2 w₁ u₁)
          constructor
          · have : -(1 - t) * L1 * (1 + dot2 u₁ u₂) = -(1 - t) * (L1 * (1 + dot2 u₁ u₂)) := by ring
            rw [this]; nlinarith only [ht1, hprod]
          · intro h0; have : 1 - t = 0 := by nlinarith only [h0, hprod]
            have ht1' : t = 1 := by linarith
            rw [ht1', segPt_one]
        · rintro y ⟨s, ⟨hs0, hs1⟩, rfl⟩
          have hy : sub2 (segPt p₃ p₄ s) q₀ =
           add2 (smul2 (offSign SD e.symm c * ε) w₂)
            (smul2 s (sub2 p₄ p₃)) := by
           ext <;> simp [p₃, p₄, segPt, sub2, add2, smul2] <;> ring
          set L2 := norm2 (sub2 ((SD.pts e.symm)[k' + 2]'(by omega)) q₀) +
           (offSign SD e.symm c * ε) * (dot2 w₃ u₂ - dot2 w₂ u₂)
          have hdoty : dot2 (sub2 (segPt p₃ p₄ s) q₀) vsep =
           s * L2 * (1 + dot2 u₁ u₂) := by
           rw [hy]; dsimp only [p₃, p₄]; rw [hpar2]
           have : dot2 (add2 (smul2 (offSign SD e.symm c * ε) w₂)
            (smul2 s (smul2 L2 u₂))) vsep =
            (offSign SD e.symm c * ε) * dot2 w₂ vsep +
            s * L2 * dot2 u₂ vsep := by
            simp [dot2, add2, smul2]; ring
           rw [this, hw₂_sum, hdu2]; ring
          rw [hdoty]
          have hprod : 0 < L2 * (1 + dot2 u₁ u₂) := mul_pos hlen2 h1d
          constructor
          · have : s * L2 * (1 + dot2 u₁ u₂) = s * (L2 * (1 + dot2 u₁ u₂)) := by ring
            rw [this]; nlinarith only [hs0, hprod]
          · intro h0; have hs0' : s = 0 := by nlinarith only [h0, hprod]
            rw [hs0', segPt_zero]
 by_cases h1 : i + 1 < j
 · exact hε.self_disj d b₁ (!b₁) i j hi hj h1
 · by_cases h2 : j + 1 < i
   · rw [inter_comm]; exact hε.self_disj d (!b₁) b₁ j i hj hi h2
   · by_cases h3 : i = j
     · subst h3; exact hsame_idx d b₁ i hi
     · by_cases h4' : j = i + 1
       · subst h4'; exact hadj_idx d b₁ i hj
       · have h5 : i = j + 1 := by omega
         subst h5; rw [inter_comm]
         have := hadj_idx d (!b₁) j hi
         simpa only [Bool.not_not] using this
lemma carc_vs_incident_stub {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε δ : ℝ} (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ)
 (d : G.Dart) (b_old b_carc : Bool) :
 let v := d.fst
 let stubA := doublePos SD ε (v, b_old)
 let stubB := oldOffsetPt SD ε d b_old 1 (by have := h4 d; omega)
 let cP := doublePos SD ε (v, b_carc)
 let cQ := doublePos SD ε (v, !b_carc)
 let m := cMid SD δ v
 (if b_old = b_carc then
  SegMeetAt stubA stubB cP m stubA ∧ segClosed stubA stubB ∩ segClosed m cQ = ∅
  else
   segClosed stubA stubB ∩ segClosed cP m = ∅ ∧ SegMeetAt stubA stubB m cQ stubA) := by
 intro v stubA stubB cP cQ m
 by_cases hsame : exitSide SD d = cSide SD v
 · have hcs := hδ.carc_stub d hsame
   have hcases : (b_old = SD.sign v ∧ b_carc = SD.sign v) ∨
    (b_old = SD.sign v ∧ b_carc = !(SD.sign v)) ∨
    (b_old = !(SD.sign v) ∧ b_carc = SD.sign v) ∨
    (b_old = !(SD.sign v) ∧ b_carc = !(SD.sign v)) := by
    cases b_old <;> cases b_carc <;> cases SD.sign v <;> simp
   rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   · simp only [↓reduceIte]
     exact ⟨segMeetAt_of_noncollinear _ _ _ hcs.1, hcs.2.2.1⟩
   · have hne : SD.sign v ≠ !(SD.sign v) := by cases SD.sign v <;> simp
     simp only [hne, ↓reduceIte]
     dsimp only [stubA, stubB, cP, cQ, m]
     simp only [Bool.not_not]
     exact ⟨by rw [segClosed_symm m _]; exact hcs.2.2.1,
      segMeetAt_symm_right (segMeetAt_of_noncollinear _ _ _ hcs.1)⟩
   · have hne : (!(SD.sign v)) ≠ SD.sign v := by cases SD.sign v <;> simp
     rw [if_neg hne]
     dsimp only [stubA, stubB, cP, cQ, m]
     exact ⟨hcs.2.2.2, segMeetAt_symm_right (segMeetAt_of_noncollinear _ _ _ hcs.2.1)⟩
   · rw [if_pos rfl]
     dsimp only [stubA, stubB, cP, cQ, m]
     exact ⟨segMeetAt_of_noncollinear _ _ _ hcs.2.1,
      by rw [segClosed_symm _ m]; simp only [Bool.not_not]; exact hcs.2.2.2⟩
 · -- Opposite sides of `x = (SD.pos v).1`!
   have hdx := hε.stub_dx d b_old
   have hne_pts : ∀ c₁ c₂ : Bool, c₁ ≠ c₂ → doublePos SD ε (v, c₁) ≠ doublePos SD ε (v, c₂) :=
    fun c₁ c₂ hne hEq => hne (congrArg Prod.snd (doublePos_inj SD h4 hε hEq))
   have hc_cases : (cSide SD v = true ∧ exitSide SD d = false) ∨
    (cSide SD v = false ∧ exitSide SD d = true) := by
    cases h1 : cSide SD v <;> cases h2 : exitSide SD d <;> simp_all
   rcases hc_cases with ⟨hcT, heF⟩ | ⟨hcF, heT⟩
   · have hlt_stub : stubB.1 < (SD.pos v).1 := by
      have hnot : ¬ ((SD.pos v).1 < ((SD.pts d)[1]'(by have := h4 d; omega)).1) := by unfold exitSide at heF; exact of_decide_eq_false heF
      exact hdx.2 (lt_of_le_of_ne (not_lt.mp hnot) (SD.exit_dx_ne d))
     have hgt_m : (SD.pos v).1 < m.1 := by dsimp [m, cMid, cSideSign]; rw [hcT]; simp [hδ.delta_pos]
     split_ifs with hb
     · subst hb
       have h1 := seg_opp_side_x (a := cP) (b := m) (c := stubA) (d := stubB) (x₀ := (SD.pos v).1) rfl hgt_m rfl hlt_stub
       have h2 := seg_opp_side_x (a := cQ) (b := m) (c := stubA) (d := stubB) (x₀ := (SD.pos v).1) rfl hgt_m rfl hlt_stub
       refine ⟨?_, ?_⟩
       · unfold SegMeetAt; rw [inter_comm]; exact h1.1 rfl
       · rw [inter_comm, segClosed_symm cQ m]
         exact h2.2 (hne_pts (!b_old) b_old (by cases b_old <;> simp))
     · have hbq : b_old = !b_carc := by cases b_old <;> cases b_carc <;> simp_all
       have h1 := seg_opp_side_x (a := cP) (b := m) (c := stubA) (d := stubB) (x₀ := (SD.pos v).1) rfl hgt_m rfl hlt_stub
       have h2 := seg_opp_side_x (a := cQ) (b := m) (c := stubA) (d := stubB) (x₀ := (SD.pos v).1) rfl hgt_m rfl hlt_stub
       refine ⟨?_, ?_⟩
       · rw [inter_comm]; exact h1.2 (hne_pts b_carc b_old (Ne.symm hb))
       · unfold SegMeetAt; rw [inter_comm, segClosed_symm cQ m]
         have heq : cQ = stubA := by simp [cQ, stubA, hbq]
         have h := h2.1 heq
         rwa [heq] at h ⊢
   · have hgt_stub : (SD.pos v).1 < stubB.1 := by
      have hlt : (SD.pos v).1 < ((SD.pts d)[1]'(by have := h4 d; omega)).1 := by unfold exitSide at heT; exact of_decide_eq_true heT
      exact hdx.1 hlt
     have hlt_m : m.1 < (SD.pos v).1 := by dsimp [m, cMid, cSideSign]; rw [hcF]; simp [hδ.delta_pos]
     split_ifs with hb
     · subst hb
       have h1 := seg_opp_side_x (a := stubA) (b := stubB) (c := cP) (d := m) (x₀ := (SD.pos v).1) rfl hgt_stub rfl hlt_m
       have h2 := seg_opp_side_x (a := stubA) (b := stubB) (c := cQ) (d := m) (x₀ := (SD.pos v).1) rfl hgt_stub rfl hlt_m
       refine ⟨h1.1 rfl, ?_⟩
       rw [segClosed_symm cQ m]
       exact h2.2 (hne_pts b_old (!b_old) (by cases b_old <;> simp))
     · have hbq : b_old = !b_carc := by cases b_old <;> cases b_carc <;> simp_all
       have h1 := seg_opp_side_x (a := stubA) (b := stubB) (c := cP) (d := m) (x₀ := (SD.pos v).1) rfl hgt_stub rfl hlt_m
       have h2 := seg_opp_side_x (a := stubA) (b := stubB) (c := cQ) (d := m) (x₀ := (SD.pos v).1) rfl hgt_stub rfl hlt_m
       refine ⟨h1.2 (hne_pts b_old b_carc hb), ?_⟩
       unfold SegMeetAt; rw [segClosed_symm cQ m]
       exact h2.1 (by simp [cQ, stubA, hbq])
lemma old_start_stubs_inter {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε)
 (d₁ d₂ : G.Dart) (hfst : d₁.fst = d₂.fst) (hne : d₁ ≠ d₂) (b₁ b₂ : Bool) :
 let a₁ := doublePos SD ε (d₁.fst, b₁)
 let b₁' := oldOffsetPt SD ε d₁ b₁ 1 (by have := h4 d₁; omega)
 let a₂ := doublePos SD ε (d₂.fst, b₂)
 let b₂' := oldOffsetPt SD ε d₂ b₂ 1 (by have := h4 d₂; omega)
 if b₁ = b₂ then
  SegMeetAt a₁ b₁' a₂ b₂' a₁
 else if exitSide SD d₁ ≠ exitSide SD d₂ then
  segClosed a₁ b₁' ∩ segClosed a₂ b₂' = ∅
 else
  segClosed a₁ b₁' ∩ segClosed a₂ b₂' = ∅ ∨ SegCross a₁ b₁' a₂ b₂' := by
 intro a₁ b₁' a₂ b₂'
 have hdx1 := hε.stub_dx d₁ b₁
 have hdx2 := hε.stub_dx d₂ b₂
 split_ifs with hb hside
 · subst hb
   by_cases hsame : exitSide SD d₁ = exitSide SD d₂
   · have hiff : ((SD.pos d₁.fst).1 < ((SD.pts d₁)[1]'(by have := h4 d₁; omega)).1) ↔
      ((SD.pos d₁.fst).1 < ((SD.pts d₂)[1]'(by have := h4 d₂; omega)).1) := by
      unfold exitSide at hsame
      rw [← hfst] at hsame
      exact (Bool.eq_iff_iff.mp hsame).symm.symm |> fun h => by simpa using h
     have hcr := hε.same_side_slope d₁ d₂ hfst hne hiff b₁
     have ha_eq : a₂ = a₁ := by simp [a₁, a₂, hfst]
     rw [ha_eq]
     exact segMeetAt_of_noncollinear _ _ _ hcr
   · have hc : (exitSide SD d₁ = true ∧ exitSide SD d₂ = false) ∨
      (exitSide SD d₁ = false ∧ exitSide SD d₂ = true) := by
      cases h1 : exitSide SD d₁ <;> cases h2 : exitSide SD d₂ <;> simp_all
     have ha_eq : a₂ = a₁ := by simp [a₁, a₂, hfst]
     rcases hc with ⟨h1T, h2F⟩ | ⟨h1F, h2T⟩
     · have hgt1 : (SD.pos d₁.fst).1 < b₁'.1 :=
        hdx1.1 (by unfold exitSide at h1T; exact of_decide_eq_true h1T)
       have hlt2 : b₂'.1 < (SD.pos d₁.fst).1 := by rw [hfst]; exact hdx2.2 (lt_of_le_of_ne (not_lt.mp (by unfold exitSide at h2F; exact of_decide_eq_false h2F)) (SD.exit_dx_ne d₂))
       exact (seg_opp_side_x (a := a₁) (b := b₁') (c := a₂) (d := b₂') (x₀ := (SD.pos d₁.fst).1)
        rfl hgt1 (by simp [a₂, doublePos, hfst]) hlt2).1 ha_eq.symm
     · have hlt1 : b₁'.1 < (SD.pos d₁.fst).1 :=
        hdx1.2 (lt_of_le_of_ne (not_lt.mp (by unfold exitSide at h1F; exact of_decide_eq_false h1F)) (SD.exit_dx_ne d₁))
       have hgt2 : (SD.pos d₁.fst).1 < b₂'.1 := by rw [hfst]; exact hdx2.1 (by unfold exitSide at h2T; exact of_decide_eq_true h2T)
       unfold SegMeetAt; rw [inter_comm]
       have h := (seg_opp_side_x (a := a₂) (b := b₂') (c := a₁) (d := b₁') (x₀ := (SD.pos d₁.fst).1)
        (by simp [a₂, doublePos, hfst]) hgt2 rfl hlt1).1 ha_eq
       rwa [ha_eq] at h ⊢
 · have hc : (exitSide SD d₁ = true ∧ exitSide SD d₂ = false) ∨
    (exitSide SD d₁ = false ∧ exitSide SD d₂ = true) := by
    cases h1 : exitSide SD d₁ <;> cases h2 : exitSide SD d₂ <;> simp_all
   have hane : a₁ ≠ a₂ := fun hEq => hb (congrArg Prod.snd (doublePos_inj SD h4 hε hEq))
   rcases hc with ⟨h1T, h2F⟩ | ⟨h1F, h2T⟩
   · have hgt1 : (SD.pos d₁.fst).1 < b₁'.1 :=
      hdx1.1 (by unfold exitSide at h1T; exact of_decide_eq_true h1T)
     have hlt2 : b₂'.1 < (SD.pos d₁.fst).1 := by rw [hfst]; exact hdx2.2 (lt_of_le_of_ne (not_lt.mp (by unfold exitSide at h2F; exact of_decide_eq_false h2F)) (SD.exit_dx_ne d₂))
     exact (seg_opp_side_x (a := a₁) (b := b₁') (c := a₂) (d := b₂') (x₀ := (SD.pos d₁.fst).1)
      rfl hgt1 (by simp [a₂, doublePos, hfst]) hlt2).2 hane
   · have hlt1 : b₁'.1 < (SD.pos d₁.fst).1 :=
      hdx1.2 (lt_of_le_of_ne (not_lt.mp (by unfold exitSide at h1F; exact of_decide_eq_false h1F)) (SD.exit_dx_ne d₁))
     have hgt2 : (SD.pos d₁.fst).1 < b₂'.1 := by rw [hfst]; exact hdx2.1 (by unfold exitSide at h2T; exact of_decide_eq_true h2T)
     rw [inter_comm]
     exact (seg_opp_side_x (a := a₂) (b := b₂') (c := a₁) (d := b₁') (x₀ := (SD.pos d₁.fst).1)
      (by simp [a₂, doublePos, hfst]) hgt2 rfl hlt1).2 hane.symm
 · push Not at hside
   set p := SD.pos d₁.fst
   set q₁ := (SD.pts d₁)[1]'(by have := h4 d₁; omega)
   set q₂ := (SD.pts d₂)[1]'(by have := h4 d₂; omega)
   have hiff : (p.1 < q₁.1) ↔ (p.1 < q₂.1) := by
    unfold exitSide at hside; rw [← hfst] at hside
    simpa using Bool.eq_iff_iff.mp hside
   have hpos_prod : 0 < (q₁.1 - p.1) * (q₂.1 - p.1) := by
    rcases lt_or_gt_of_ne (SD.exit_dx_ne d₁) with h1 | h1
    · have hq2ne : q₂.1 ≠ p.1 := by dsimp only [p, q₂]; rw [hfst]; exact SD.exit_dx_ne d₂
      have h2 : q₂.1 < p.1 := lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt h1) (hiff.mpr h))) hq2ne
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h2 : p.1 < q₂.1 := hiff.mp h1
      exact mul_pos (by linarith) (by linarith)
   have ho : orient2 p q₁ q₂ ≠ 0 := SD.distinct_exit_slopes d₁ d₂ hfst hne hiff
   have hdx1_ne : q₁.1 - p.1 ≠ 0 := sub_ne_zero.mpr (SD.exit_dx_ne d₁)
   rcases lt_or_gt_of_ne (mul_ne_zero hdx1_ne ho) with habove | hbelow
   · have hres := hε.same_side_opp d₁ d₂ hfst hne hpos_prod habove b₁ b₂ hb
     split_ifs at hres
     · exact Or.inl hres
     · exact Or.inr hres
   · have hsym : orient2 p q₂ q₁ = -orient2 p q₁ q₂ := by simp [orient2, cross2]; ring
     have habove2 : (q₂.1 - p.1) * orient2 p q₂ q₁ < 0 := by
      have hmul : ((q₁.1 - p.1) * (q₂.1 - p.1)) * ((q₁.1 - p.1) * orient2 p q₁ q₂) > 0 :=
       mul_pos hpos_prod hbelow
      have hEq : ((q₁.1 - p.1) * (q₂.1 - p.1)) * ((q₁.1 - p.1) * orient2 p q₁ q₂) =
       -(q₁.1 - p.1) ^ 2 * ((q₂.1 - p.1) * orient2 p q₂ q₁) := by rw [hsym]; ring
      have hsq : 0 < (q₁.1 - p.1) ^ 2 := sq_pos_of_ne_zero hdx1_ne
      nlinarith
     have hres := hε.same_side_opp d₂ d₁ hfst.symm hne.symm
      (by rw [← hfst, mul_comm]; exact hpos_prod) (by rw [← hfst]; exact habove2) b₂ b₁ (Ne.symm hb)
     split_ifs at hres
     · exact Or.inl (by rw [inter_comm]; exact hres)
     · exact Or.inr ((segCross_symm _ _ _ _).mp hres)
lemma dart_edge_eq_iff {V : Type} {G : SimpleGraph V} {d₁ d₂ : G.Dart} :
 d₁.edge = d₂.edge ↔ d₁ = d₂ ∨ d₁ = d₂.symm := by
 constructor
 · intro h
   simp only [SimpleGraph.Dart.edge, Sym2.eq_iff] at h
   rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
   · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
 · rintro (rfl | rfl) <;> simp
noncomputable def carcPt {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (v : V) (b : Bool) (k : ℕ) : Pt :=
 if k = 0 then doublePos SD ε (v, b)
 else if k = 1 then cMid SD δ v
 else doublePos SD ε (v, !b)
lemma carcList_getElem {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (D : (boxK2 G).Dart) (h : D.fst.2 ≠ D.snd.2)
 (k : ℕ) (hk : k < ([doublePos SD ε D.fst, cMid SD δ D.fst.1, doublePos SD ε D.snd]).length) :
 ([doublePos SD ε D.fst, cMid SD δ D.fst.1, doublePos SD ε D.snd])[k]'hk =
  carcPt SD ε δ D.fst.1 D.fst.2 k := by
 obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D h
 have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
 rcases hk012 with rfl | rfl | rfl
 · rfl
 · rfl
 · simp only [List.getElem_cons_succ, List.getElem_cons_zero, carcPt,
    Nat.reduceEqDiff, ↓reduceIte]
   exact congrArg (doublePos SD ε) (Prod.ext hv.symm hnb)
lemma carcPt_near {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε)
 (v : V) (b : Bool) (k : ℕ) :
 nearPt ε (SD.pos v) (carcPt SD ε δ v b k) := by
 unfold carcPt; split_ifs
 · exact doublePos_near SD hε v b
 · exact cMid_near SD hδ hδε v
 · exact doublePos_near SD hε v (!b)
lemma carc_avoids_verts {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε δ : ℝ} (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ)
 (v : V) (b : Bool) (i : ℕ) (hi : i + 1 < 3) (w : V × Bool) :
 (w ≠ (v, b) ∧ w ≠ (v, !b) →
  doublePos SD ε w ∉ segClosed (carcPt SD ε δ v b i) (carcPt SD ε δ v b (i + 1))) ∧
 (0 < i →
  doublePos SD ε (v, b) ∉ segClosed (carcPt SD ε δ v b i) (carcPt SD ε δ v b (i + 1))) ∧
 (i + 2 < 3 →
  doublePos SD ε (v, !b) ∉ segClosed (carcPt SD ε δ v b i) (carcPt SD ε δ v b (i + 1))) := by
 have hnot_opp : ∀ c : Bool,
  doublePos SD ε (v, !c) ∉ segClosed (doublePos SD ε (v, c)) (cMid SD δ v) := by
  intro c ⟨t, ⟨ht0, ht1⟩, hEq⟩
  have hy := congrArg Prod.snd hEq
  simp only [segPt, doublePos, cMid, vSign_not] at hy
  have hv : vSign SD v c = 1 ∨ vSign SD v c = -1 := by unfold vSign; split_ifs <;> simp
  rcases hv with h | h <;> rw [h] at hy <;> nlinarith [hε.eps_pos]
 refine ⟨fun ⟨hw1, hw2⟩ hmem => ?_, fun hi_pos hmem => ?_, fun hi_lt hmem => ?_⟩
 · have hne_v : w.1 ≠ v := by
    intro heq
    cases hb' : w.2 <;> cases hb'' : b <;> simp_all [Prod.ext_iff]
   have hdisj := nearPt_seg_disj_of_pos_sep SD h4 hε hne_v
    (doublePos_near SD hε.eps_pos w.1 w.2) (doublePos_near SD hε.eps_pos w.1 w.2)
    (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps v b i)
    (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps v b (i + 1))
   have hm : doublePos SD ε w ∈ segClosed (doublePos SD ε w) (doublePos SD ε w) ∩
    segClosed (carcPt SD ε δ v b i) (carcPt SD ε δ v b (i + 1)) :=
    ⟨⟨0, ⟨le_refl _, zero_le_one⟩, segPt_zero _ _⟩, hmem⟩
   rw [hdisj] at hm; exact hm
 · have hi1 : i = 1 := by omega
   subst hi1
   simp only [carcPt, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff] at hmem
   rw [segClosed_symm] at hmem
   have h := hnot_opp (!b)
   simp only [Bool.not_not] at h
   exact h hmem
 · have hi0 : i = 0 := by omega
   subst hi0
   simp only [carcPt, ↓reduceIte, Nat.one_ne_zero] at hmem
   exact hnot_opp b hmem
lemma old_avoids_verts {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε)
 (d : G.Dart) (b : Bool) (i : ℕ) (hi : i + 1 < (SD.pts d).length) (w : V × Bool) :
 (w ≠ (d.fst, b) ∧ w ≠ (d.snd, b) →
  doublePos SD ε w ∉ segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi)) ∧
 (0 < i →
  doublePos SD ε (d.fst, b) ∉ segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi)) ∧
 (i + 2 < (SD.pts d).length →
  doublePos SD ε (d.snd, b) ∉ segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi)) := by
 have hav_pt : ∀ (u : V) (c : Bool),
  SD.pos u ∉ segClosed ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi) →
  doublePos SD ε (u, c) ∉ segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi) := by
  intro u c hnot hmem
  have hdisj := hε.vert_avoid u d b i hi hnot (doublePos SD ε (u, c)) (doublePos SD ε (u, c))
   (doublePos_near SD hε.eps_pos u c) (doublePos_near SD hε.eps_pos u c)
  have hm : doublePos SD ε (u, c) ∈ segClosed (doublePos SD ε (u, c)) (doublePos SD ε (u, c)) ∩
   segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi) :=
   ⟨⟨0, ⟨le_refl _, zero_le_one⟩, segPt_zero _ _⟩, hmem⟩
  rw [hdisj] at hm; exact hm
 have hav := SD.avoids_verts d i hi w.1
 refine ⟨fun ⟨hw1, hw2⟩ hmem => ?_, fun hi_pos => hav_pt d.fst b (hav.2.1 hi_pos),
  fun hi_lt => hav_pt d.snd b (hav.2.2 hi_lt)⟩
 by_cases hw_fst : w.1 = d.fst
 · by_cases hi0 : i = 0
   · subst hi0
     have hbne : b ≠ w.2 := fun heq => hw1 (Prod.ext hw_fst heq.symm)
     have hdisj := old_same_dart_opp_disj SD h4 hcol hε d hbne 0 hi 0 hi
     have hmem2 : doublePos SD ε w ∈
      segClosed (oldOffsetPt SD ε d w.2 0 (by omega)) (oldOffsetPt SD ε d w.2 1 hi) := by
      rw [oldOffsetPt_zero]
      have : w = (d.fst, w.2) := Prod.ext hw_fst rfl
      rw [this]; exact ⟨0, ⟨le_refl _, zero_le_one⟩, segPt_zero _ _⟩
     have hm : doublePos SD ε w ∈
      segClosed (oldOffsetPt SD ε d b 0 (by omega)) (oldOffsetPt SD ε d b 1 hi) ∩
      segClosed (oldOffsetPt SD ε d w.2 0 (by omega)) (oldOffsetPt SD ε d w.2 1 hi) :=
      ⟨hmem, hmem2⟩
     rw [hdisj] at hm; exact hm
   · exact hav_pt w.1 w.2 (by rw [hw_fst]; exact hav.2.1 (by omega)) hmem
 · by_cases hw_snd : w.1 = d.snd
   · by_cases him : i + 2 = (SD.pts d).length
     · have hbne : b ≠ w.2 := fun heq => hw2 (Prod.ext hw_snd heq.symm)
       have hdisj := old_same_dart_opp_disj SD h4 hcol hε d hbne i hi i hi
       have hmem2 : doublePos SD ε w ∈
        segClosed (oldOffsetPt SD ε d w.2 i (by omega)) (oldOffsetPt SD ε d w.2 (i + 1) hi) := by
        have hlast : oldOffsetPt SD ε d w.2 (i + 1) hi = doublePos SD ε (d.snd, w.2) := by
         have heq : oldOffsetPt SD ε d w.2 (i + 1) hi =
          oldOffsetPt SD ε d w.2 ((SD.pts d).length - 1) (by omega) := by congr 1; omega
         rw [heq, oldOffsetPt_last]
        rw [hlast]
        have : w = (d.snd, w.2) := Prod.ext hw_snd rfl
        rw [this]; exact ⟨1, ⟨zero_le_one, le_refl _⟩, segPt_one _ _⟩
       have hm : doublePos SD ε w ∈
        segClosed (oldOffsetPt SD ε d b i (by omega)) (oldOffsetPt SD ε d b (i + 1) hi) ∩
        segClosed (oldOffsetPt SD ε d w.2 i (by omega)) (oldOffsetPt SD ε d w.2 (i + 1) hi) :=
        ⟨hmem, hmem2⟩
       rw [hdisj] at hm; exact hm
     · exact hav_pt w.1 w.2 (by rw [hw_snd]; exact hav.2.2 (by omega)) hmem
   · exact hav_pt w.1 w.2 (hav.1 ⟨hw_fst, hw_snd⟩) hmem
lemma carc_vs_old_seg {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε δ : ℝ} (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ)
 (v : V) (b_carc : Bool) (j : ℕ) (hj : j + 1 < 3)
 (d : G.Dart) (b_old : Bool) (i : ℕ) (hi : i + 1 < (SD.pts d).length) :
 let c1 := carcPt SD ε δ v b_carc j
 let c2 := carcPt SD ε δ v b_carc (j + 1)
 let a := oldOffsetPt SD ε d b_old i (by omega)
 let b := oldOffsetPt SD ε d b_old (i + 1) hi
 (segClosed c1 c2 ∩ segClosed a b = ∅) ∨
 ((i = 0 ∧ j = 0 ∧ (d.fst, b_old) = (v, b_carc) ∧ SegMeetAt c1 c2 a b (doublePos SD ε (v, b_carc))) ∨
  (i = 0 ∧ j = 1 ∧ (d.fst, b_old) = (v, !b_carc) ∧ SegMeetAt c1 c2 a b (doublePos SD ε (v, !b_carc))) ∨
  (i + 2 = (SD.pts d).length ∧ j = 0 ∧ (d.snd, b_old) = (v, b_carc) ∧ SegMeetAt c1 c2 a b (doublePos SD ε (v, b_carc))) ∨
  (i + 2 = (SD.pts d).length ∧ j = 1 ∧ (d.snd, b_old) = (v, !b_carc) ∧ SegMeetAt c1 c2 a b (doublePos SD ε (v, !b_carc)))) := by
 intro c1 c2 a b
 have hj01 : j = 0 ∨ j = 1 := by omega
 have hav := SD.avoids_verts d i hi v
 by_cases hvf : v = d.fst ∧ i = 0
 · rcases hvf with ⟨rfl, rfl⟩
   have hci := carc_vs_incident_stub SD h4 hε hδ d b_old b_carc
   have ha0 : a = doublePos SD ε (d.fst, b_old) := oldOffsetPt_zero SD ε d b_old
   dsimp only [c1, c2, a, b] at ha0 ⊢
   rw [ha0]
   split_ifs at hci with hb
   · subst hb
     rcases hj01 with rfl | rfl
     · right; left
       refine ⟨rfl, rfl, rfl, ?_⟩
       simp only [carcPt, ↓reduceIte]
       unfold SegMeetAt; rw [inter_comm]; exact hci.1
     · left
       simp only [carcPt, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
       rw [inter_comm]; exact hci.2
   · have hbq : b_old = !b_carc := by cases b_old <;> cases b_carc <;> simp_all
     rcases hj01 with rfl | rfl
     · left
       simp only [carcPt, ↓reduceIte]
       rw [inter_comm]; exact hci.1
     · right; right; left
       refine ⟨rfl, rfl, Prod.ext rfl hbq, ?_⟩
       simp only [carcPt, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
       unfold SegMeetAt; rw [inter_comm]; simpa only [SegMeetAt, ← hbq] using hci.2
 · by_cases hvs : v = d.snd ∧ i + 2 = (SD.pts d).length
   · rcases hvs with ⟨rfl, him⟩
     have hlen : (SD.pts d.symm).length = (SD.pts d).length := by rw [SD.pts_symm, List.length_reverse]
     have ha_s : a = oldOffsetPt SD ε d.symm b_old 1 (by have := h4 d.symm; omega) := by dsimp only [a]; rw [← oldOffsetPt_symm SD ε d b_old i (by omega)]; congr 1; omega
     have hb_s : b = doublePos SD ε (d.snd, b_old) := by
      dsimp only [b]; rw [← oldOffsetPt_symm SD ε d b_old (i + 1) hi]
      have heq : oldOffsetPt SD ε d.symm b_old ((SD.pts d).length - 1 - (i + 1)) (by omega) =
       oldOffsetPt SD ε d.symm b_old 0 (by have := h4 d.symm; omega) := by congr 1; omega
      rw [heq, oldOffsetPt_zero]; rfl
     have hci := carc_vs_incident_stub SD h4 hε hδ d.symm b_old b_carc
     dsimp only [c1, c2] at *
     rw [ha_s, hb_s]
     split_ifs at hci with hb
     · subst hb
       rcases hj01 with rfl | rfl
       · right; right; right; left
         refine ⟨him, rfl, rfl, ?_⟩
         simp only [carcPt, ↓reduceIte]
         unfold SegMeetAt; rw [inter_comm, segClosed_symm (doublePos SD ε (d.snd, b_old))]; exact hci.1
       · left
         simp only [carcPt, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
         rw [inter_comm, segClosed_symm (doublePos SD ε (d.snd, b_old))]; exact hci.2
     · have hbq : b_old = !b_carc := by cases b_old <;> cases b_carc <;> simp_all
       rcases hj01 with rfl | rfl
       · left
         simp only [carcPt, ↓reduceIte]
         rw [inter_comm, segClosed_symm (doublePos SD ε (d.snd, b_old))]; exact hci.1
       · right; right; right; right
         refine ⟨him, rfl, Prod.ext rfl hbq, ?_⟩
         simp only [carcPt, Nat.one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
         unfold SegMeetAt; rw [inter_comm, segClosed_symm (doublePos SD ε (d.snd, b_old))]
         have h2 := hci.2
         unfold SegMeetAt at h2
         rw [← hbq] at h2 ⊢
         exact h2
   · left
     have hnot : SD.pos v ∉ segClosed ((SD.pts d)[i]'(by omega)) ((SD.pts d)[i + 1]'hi) := by
      by_cases h1 : v = d.fst
      · subst h1
        have hi0 : i ≠ 0 := fun h => hvf ⟨rfl, h⟩
        exact hav.2.1 (by omega)
      · by_cases h2 : v = d.snd
        · subst h2
          have him : i + 2 ≠ (SD.pts d).length := fun h => hvs ⟨rfl, h⟩
          exact hav.2.2 (by omega)
        · exact hav.1 ⟨h1, h2⟩
     exact hε.vert_avoid v d b_old i hi hnot c1 c2
      (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps v b_carc j)
      (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps v b_carc (j + 1))
lemma old_diff_edge_seg_inter {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε)
 (d₁ d₂ : G.Dart) (hne : d₁.edge ≠ d₂.edge) (b₁ b₂ : Bool)
 (i : ℕ) (hi : i + 1 < (SD.pts d₁).length)
 (j : ℕ) (hj : j + 1 < (SD.pts d₂).length) :
 let a₁ := oldOffsetPt SD ε d₁ b₁ i (by omega)
 let b₁' := oldOffsetPt SD ε d₁ b₁ (i + 1) hi
 let a₂ := oldOffsetPt SD ε d₂ b₂ j (by omega)
 let b₂' := oldOffsetPt SD ε d₂ b₂ (j + 1) hj
 (segClosed a₁ b₁' ∩ segClosed a₂ b₂' = ∅) ∨
 SegCross a₁ b₁' a₂ b₂' ∨
 (b₁ = b₂ ∧
  ((i = 0 ∧ j = 0 ∧ d₁.fst = d₂.fst ∧ SegMeetAt a₁ b₁' a₂ b₂' (doublePos SD ε (d₁.fst, b₁))) ∨
   (i = 0 ∧ j + 2 = (SD.pts d₂).length ∧ d₁.fst = d₂.snd ∧ SegMeetAt a₁ b₁' a₂ b₂' (doublePos SD ε (d₁.fst, b₁))) ∨
   (i + 2 = (SD.pts d₁).length ∧ j = 0 ∧ d₁.snd = d₂.fst ∧ SegMeetAt a₁ b₁' a₂ b₂' (doublePos SD ε (d₁.snd, b₁))) ∨
   (i + 2 = (SD.pts d₁).length ∧ j + 2 = (SD.pts d₂).length ∧ d₁.snd = d₂.snd ∧ SegMeetAt a₁ b₁' a₂ b₂' (doublePos SD ε (d₁.snd, b₁))))) := by
 intro a₁ b₁' a₂ b₂'
 have hd_ne : ∀ e₁ e₂ : G.Dart, e₁.edge ≠ e₂.edge → e₁ ≠ e₂ := fun _ _ h hEq => h (congrArg SimpleGraph.Dart.edge hEq)
 have hflip : ∀ (e : G.Dart) (c : Bool) (k : ℕ) (hk : k + 1 < (SD.pts e).length),
  k + 2 = (SD.pts e).length →
  oldOffsetPt SD ε e c k (by omega) = oldOffsetPt SD ε e.symm c 1 (by have := h4 e.symm; omega) ∧
  oldOffsetPt SD ε e c (k + 1) hk = doublePos SD ε (e.symm.fst, c) := by
  intro e c k hk hkm
  have hlen : (SD.pts e.symm).length = (SD.pts e).length := by rw [SD.pts_symm, List.length_reverse]
  refine ⟨?_, ?_⟩
  · rw [← oldOffsetPt_symm SD ε e c k (by omega)]; congr 1; omega
  · rw [← oldOffsetPt_symm SD ε e c (k + 1) hk]
    have heq : oldOffsetPt SD ε e.symm c ((SD.pts e).length - 1 - (k + 1)) (by omega) =
     oldOffsetPt SD ε e.symm c 0 (by have := h4 e.symm; omega) := by congr 1; omega
    rw [heq, oldOffsetPt_zero]
 by_cases h00 : i = 0 ∧ j = 0 ∧ d₁.fst = d₂.fst
 · rcases h00 with ⟨rfl, rfl, hfst⟩
   have h1 := old_start_stubs_inter SD h4 hε d₁ d₂ hfst (hd_ne _ _ hne) b₁ b₂
   dsimp only [a₁, b₁', a₂, b₂']
   rw [oldOffsetPt_zero, oldOffsetPt_zero]
   split_ifs at h1 with hb hside
   · exact Or.inr (Or.inr ⟨hb, Or.inl ⟨rfl, rfl, hfst, h1⟩⟩)
   · exact Or.inl h1
   · rcases h1 with h | h
     · exact Or.inl h
     · exact Or.inr (Or.inl h)
 · by_cases h0m : i = 0 ∧ j + 2 = (SD.pts d₂).length ∧ d₁.fst = d₂.snd
   · rcases h0m with ⟨rfl, hjm, hfst⟩
     have hne' : d₁.edge ≠ d₂.symm.edge := by simpa using hne
     have h1 := old_start_stubs_inter SD h4 hε d₁ d₂.symm hfst (hd_ne _ _ hne') b₁ b₂
     obtain ⟨hf1, hf2⟩ := hflip d₂ b₂ j hj hjm
     dsimp only [a₁, b₁', a₂, b₂']
     rw [oldOffsetPt_zero, hf1, hf2]
     split_ifs at h1 with hb hside
     · exact Or.inr (Or.inr ⟨hb, Or.inr (Or.inl ⟨rfl, hjm, hfst, segMeetAt_symm_right h1⟩)⟩)
     · exact Or.inl (by rw [segClosed_symm (doublePos SD ε (d₂.symm.fst, b₂))]; exact h1)
     · rcases h1 with h | h
       · exact Or.inl (by rw [segClosed_symm (doublePos SD ε (d₂.symm.fst, b₂))]; exact h)
       · exact Or.inr (Or.inl ((segCross_swap_right _ _ _ _).mpr h))
   · by_cases hm0 : i + 2 = (SD.pts d₁).length ∧ j = 0 ∧ d₁.snd = d₂.fst
     · rcases hm0 with ⟨him, rfl, hfst⟩
       have hne' : d₁.symm.edge ≠ d₂.edge := by simpa using hne
       have h1 := old_start_stubs_inter SD h4 hε d₁.symm d₂ hfst (hd_ne _ _ hne') b₁ b₂
       obtain ⟨hf1, hf2⟩ := hflip d₁ b₁ i hi him
       dsimp only [a₁, b₁', a₂, b₂']
       rw [hf1, hf2, oldOffsetPt_zero]
       split_ifs at h1 with hb hside
       · exact Or.inr (Or.inr ⟨hb, Or.inr (Or.inr (Or.inl ⟨him, rfl, hfst, segMeetAt_symm_left h1⟩))⟩)
       · exact Or.inl (by rw [segClosed_symm (doublePos SD ε (d₁.symm.fst, b₁))]; exact h1)
       · rcases h1 with h | h
         · exact Or.inl (by rw [segClosed_symm (doublePos SD ε (d₁.symm.fst, b₁))]; exact h)
         · exact Or.inr (Or.inl ((segCross_swap_left _ _ _ _).mpr h))
     · by_cases hmm : i + 2 = (SD.pts d₁).length ∧ j + 2 = (SD.pts d₂).length ∧ d₁.snd = d₂.snd
       · rcases hmm with ⟨him, hjm, hfst⟩
         have hne' : d₁.symm.edge ≠ d₂.symm.edge := by simpa using hne
         have h1 := old_start_stubs_inter SD h4 hε d₁.symm d₂.symm hfst (hd_ne _ _ hne') b₁ b₂
         obtain ⟨hf1a, hf1b⟩ := hflip d₁ b₁ i hi him
         obtain ⟨hf2a, hf2b⟩ := hflip d₂ b₂ j hj hjm
         dsimp only [a₁, b₁', a₂, b₂']
         rw [hf1a, hf1b, hf2a, hf2b]
         split_ifs at h1 with hb hside
         · exact Or.inr (Or.inr ⟨hb, Or.inr (Or.inr (Or.inr ⟨him, hjm, hfst,
            segMeetAt_symm_left (segMeetAt_symm_right h1)⟩))⟩)
         · exact Or.inl (by
            rw [segClosed_symm (doublePos SD ε (d₁.symm.fst, b₁)),
             segClosed_symm (doublePos SD ε (d₂.symm.fst, b₂))]
            exact h1)
         · rcases h1 with h | h
           · exact Or.inl (by
              rw [segClosed_symm (doublePos SD ε (d₁.symm.fst, b₁)),
               segClosed_symm (doublePos SD ε (d₂.symm.fst, b₂))]
              exact h)
           · exact Or.inr (Or.inl ((segCross_swap_left _ _ _ _).mpr ((segCross_swap_right _ _ _ _).mpr h)))
       · have hns : ¬ ((i = 0 ∧ j = 0 ∧ d₁.fst = d₂.fst) ∨
          (i = 0 ∧ j + 2 = (SD.pts d₂).length ∧ d₁.fst = d₂.snd) ∨
          (i + 2 = (SD.pts d₁).length ∧ j = 0 ∧ d₁.snd = d₂.fst) ∨
          (i + 2 = (SD.pts d₁).length ∧ j + 2 = (SD.pts d₂).length ∧ d₁.snd = d₂.snd)) := by
          tauto
         have hns_eps := hε.non_shared d₁ d₂ hne b₁ b₂ i hi j hj hns
         rcases SD.non_shared_disj_or_cross d₁ d₂ hne i hi j hj hns with hdisj | hcr
         · exact Or.inl (hns_eps.1 hdisj)
         · exact Or.inr (Or.inl (hns_eps.2 hcr))
lemma boxK2_same_old_edge_disj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 {ε : ℝ} (hε : DoubleEpsOk SD h4 ε)
 (D₁ D₂ : (boxK2 G).Dart) (hne : D₁.edge ≠ D₂.edge)
 (h1 : D₁.fst.2 = D₁.snd.2) (h2 : D₂.fst.2 = D₂.snd.2)
 (hedge : (toOldDart D₁ h1).edge = (toOldDart D₂ h2).edge)
 (i : ℕ) (hi : i + 1 < (SD.pts (toOldDart D₁ h1)).length)
 (j : ℕ) (hj : j + 1 < (SD.pts (toOldDart D₂ h2)).length) :
 segClosed (oldOffsetPt SD ε (toOldDart D₁ h1) D₁.fst.2 i (by omega))
  (oldOffsetPt SD ε (toOldDart D₁ h1) D₁.fst.2 (i + 1) hi) ∩
 segClosed (oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 j (by omega))
  (oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 (j + 1) hj) = ∅ := by
 have hbne : D₁.fst.2 ≠ D₂.fst.2 := by
  intro hbeq; apply hne
  rcases dart_edge_eq_iff.mp hedge with hEq | hEq
  · have hf : D₁.fst.1 = D₂.fst.1 := congrArg (fun d : G.Dart => d.fst) hEq
    have hs : D₁.snd.1 = D₂.snd.1 := congrArg (fun d : G.Dart => d.snd) hEq
    have hD : D₁ = D₂ := SimpleGraph.Dart.ext _ _
     (Prod.ext (Prod.ext hf hbeq) (Prod.ext hs (h1.symm.trans (hbeq.trans h2))))
    rw [hD]
  · have hf : D₁.fst.1 = D₂.snd.1 := congrArg (fun d : G.Dart => d.fst) hEq
    have hs : D₁.snd.1 = D₂.fst.1 := congrArg (fun d : G.Dart => d.snd) hEq
    have hD : D₁ = D₂.symm := SimpleGraph.Dart.ext _ _
     (Prod.ext (Prod.ext hf (hbeq.trans h2)) (Prod.ext hs (h1.symm.trans hbeq)))
    rw [hD]; simp
 rcases dart_edge_eq_iff.mp hedge with hEq | hEq
 · have hdisj := old_same_dart_opp_disj SD h4 hcol hε (toOldDart D₁ h1) hbne i hi
    j (by rw [hEq]; exact hj)
   have heq_j : segClosed (oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 j (by omega))
    (oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 (j + 1) hj) =
    segClosed (oldOffsetPt SD ε (toOldDart D₁ h1) D₂.fst.2 j (by rw [hEq]; omega))
    (oldOffsetPt SD ε (toOldDart D₁ h1) D₂.fst.2 (j + 1) (by rw [hEq]; exact hj)) := by
    congr 1 <;> simp [hEq]
   rw [heq_j, hdisj]
 · have hlen : (SD.pts (toOldDart D₂ h2)).length = (SD.pts (toOldDart D₁ h1)).length := by
    rw [hEq, SD.pts_symm, List.length_reverse]
   set j' := (SD.pts (toOldDart D₁ h1)).length - 2 - j
   have hj'lt : j' + 1 < (SD.pts (toOldDart D₁ h1)).length := by omega
   have hdisj := old_same_dart_opp_disj SD h4 hcol hε (toOldDart D₁ h1) hbne i hi j' hj'lt
   have hs1 : oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 j (by omega) =
    oldOffsetPt SD ε (toOldDart D₁ h1) D₂.fst.2 (j' + 1) hj'lt := by
    have h := oldOffsetPt_symm SD ε (toOldDart D₁ h1) D₂.fst.2 (j' + 1) hj'lt
    have h1' : oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 j (by omega) =
     oldOffsetPt SD ε (toOldDart D₁ h1).symm D₂.fst.2 ((SD.pts (toOldDart D₁ h1)).length - 1 - (j' + 1))
      (by rw [SD.pts_symm, List.length_reverse]; omega) := by
     have hEq' : toOldDart D₂ h2 = (toOldDart D₁ h1).symm := by have := congrArg SimpleGraph.Dart.symm hEq; simpa using this.symm
     have hidx : j = (SD.pts (toOldDart D₁ h1)).length - 1 - (j' + 1) := by omega
     congr 1
    exact h1'.trans h
   have hs2 : oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 (j + 1) hj =
    oldOffsetPt SD ε (toOldDart D₁ h1) D₂.fst.2 j' (by omega) := by
    have h := oldOffsetPt_symm SD ε (toOldDart D₁ h1) D₂.fst.2 j' (by omega)
    have h1' : oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 (j + 1) hj =
     oldOffsetPt SD ε (toOldDart D₁ h1).symm D₂.fst.2 ((SD.pts (toOldDart D₁ h1)).length - 1 - j')
      (by rw [SD.pts_symm, List.length_reverse]; omega) := by
     have hEq' : toOldDart D₂ h2 = (toOldDart D₁ h1).symm := by have := congrArg SimpleGraph.Dart.symm hEq; simpa using this.symm
     have hidx : j + 1 = (SD.pts (toOldDart D₁ h1)).length - 1 - j' := by omega
     congr 1
    exact h1'.trans h
   rw [hs1, hs2, segClosed_symm (oldOffsetPt SD ε (toOldDart D₁ h1) D₂.fst.2 j' (by omega)), hdisj]
lemma boxK2_carc_carc_disj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 {ε δ : ℝ} (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ)
 (D₁ D₂ : (boxK2 G).Dart) (hne : D₁.edge ≠ D₂.edge)
 (h1 : D₁.fst.2 ≠ D₁.snd.2) (h2 : D₂.fst.2 ≠ D₂.snd.2) (i j : ℕ) :
 segClosed (carcPt SD ε δ D₁.fst.1 D₁.fst.2 i) (carcPt SD ε δ D₁.fst.1 D₁.fst.2 (i + 1)) ∩
 segClosed (carcPt SD ε δ D₂.fst.1 D₂.fst.2 j) (carcPt SD ε δ D₂.fst.1 D₂.fst.2 (j + 1)) = ∅ := by
 obtain ⟨hv1, hnb1⟩ := boxK2_vert_eq_of_ne D₁ h1
 obtain ⟨hv2, hnb2⟩ := boxK2_vert_eq_of_ne D₂ h2
 have hv_ne : D₁.fst.1 ≠ D₂.fst.1 := by
  intro heq; apply hne
  by_cases hbf : D₁.fst.2 = D₂.fst.2
  · have hD : D₁ = D₂ := SimpleGraph.Dart.ext _ _ (Prod.ext (Prod.ext heq hbf)
     (Prod.ext (hv1.symm.trans (heq.trans hv2)) (hnb1.trans (by rw [hbf]; exact hnb2.symm))))
    rw [hD]
  · have hbf' : D₁.fst.2 = !D₂.fst.2 := by cases h' : D₁.fst.2 <;> cases h'' : D₂.fst.2 <;> simp_all
    have hD : D₁ = D₂.symm := SimpleGraph.Dart.ext _ _ (Prod.ext
     (Prod.ext (heq.trans hv2) (hbf'.trans hnb2.symm))
     (Prod.ext (hv1.symm.trans heq) (hnb1.trans (by rw [hbf', Bool.not_not]; rfl))))
    rw [hD]; simp
 exact nearPt_seg_disj_of_pos_sep SD h4 hε hv_ne
  (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps D₁.fst.1 D₁.fst.2 i)
  (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps D₁.fst.1 D₁.fst.2 (i + 1))
  (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps D₂.fst.1 D₂.fst.2 j)
  (carcPt_near SD hε.eps_pos hδ.delta_pos hδ.delta_le_eps D₂.fst.1 D₂.fst.2 (j + 1))
lemma doublePts_length_old {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (D : (boxK2 G).Dart) (h : D.fst.2 = D.snd.2) :
 (doublePts SD ε δ D).length = (SD.pts (toOldDart D h)).length := by
 have heq : doublePts SD ε δ D = oldOffsetPts SD ε (toOldDart D h) D.fst.2 := dif_pos h
 rw [heq, oldOffsetPts_length]
lemma doublePts_length_carc {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (D : (boxK2 G).Dart) (h : D.fst.2 ≠ D.snd.2) :
 (doublePts SD ε δ D).length = 3 := by
 have heq : doublePts SD ε δ D = [doublePos SD ε D.fst, cMid SD δ D.fst.1, doublePos SD ε D.snd] := dif_neg h
 rw [heq]; rfl
lemma doublePts_getElem_old {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (D : (boxK2 G).Dart) (h : D.fst.2 = D.snd.2)
 (k : ℕ) (hk : k < (doublePts SD ε δ D).length) :
 (doublePts SD ε δ D)[k]'hk =
  oldOffsetPt SD ε (toOldDart D h) D.fst.2 k (by rwa [doublePts_length_old SD ε δ D h] at hk) := by
 have heq : doublePts SD ε δ D = oldOffsetPts SD ε (toOldDart D h) D.fst.2 := dif_pos h
 simp only [heq, oldOffsetPts_getElem]
lemma doublePts_getElem_carc {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (ε δ : ℝ) (D : (boxK2 G).Dart) (h : D.fst.2 ≠ D.snd.2)
 (k : ℕ) (hk : k < (doublePts SD ε δ D).length) :
 (doublePts SD ε δ D)[k]'hk = carcPt SD ε δ D.fst.1 D.fst.2 k := by
 have heq : doublePts SD ε δ D = [doublePos SD ε D.fst, cMid SD δ D.fst.1, doublePos SD ε D.snd] := dif_neg h
 simp only [heq]
 exact carcList_getElem SD ε δ D h k (by rwa [← heq])
noncomputable def doubleDrawing {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 (ε δ : ℝ) (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ) :
 SignedPolyDrawing (boxK2 G) where
 pos := doublePos SD ε
 pos_inj := doublePos_inj SD h4 hε
 pts := doublePts SD ε δ
 pts_symm := doublePts_symm SD ε δ
 pts_len := fun D => by
  unfold doublePts; split_ifs with h
  · rw [oldOffsetPts_length]; exact SD.pts_len _
  · simp
 pts_head := fun D => by
  rw [List.head_eq_getElem_zero]
  unfold doublePts; split_ifs with h
  · rw [oldOffsetPts_getElem, oldOffsetPt_zero]; rfl
  · rfl
 seg_ne := fun D i hi => by
  unfold doublePts at hi ⊢; split_ifs at hi ⊢ with h
  · rw [oldOffsetPts_getElem, oldOffsetPts_getElem]
    exact old_seg_ne SD h4 hε (toOldDart D h) D.fst.2 i (by rw [oldOffsetPts_length] at hi; exact hi)
  · have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
    have hcs : cSideSign SD D.fst.1 ≠ 0 := by unfold cSideSign; split_ifs <;> norm_num
    rcases hi01 with rfl | rfl
    · intro hEq
      have hx := congrArg Prod.fst hEq
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, doublePos, cMid] at hx
      exact mul_ne_zero hcs (ne_of_gt hδ.delta_pos) (by linarith)
    · intro hEq
      have hx := congrArg Prod.fst hEq
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, doublePos, cMid] at hx
      have hv := (boxK2_vert_eq_of_ne D h).1
      rw [← hv] at hx
      exact mul_ne_zero hcs (ne_of_gt hδ.delta_pos) (by linarith)
 consec_meet := fun D i hi => by
  unfold doublePts at hi ⊢; split_ifs at hi ⊢ with h
  · rw [oldOffsetPts_getElem, oldOffsetPts_getElem, oldOffsetPts_getElem]
    exact old_consec_meet SD h4 hcol hε (toOldDart D h) D.fst.2 i
     (by rw [oldOffsetPts_length] at hi; exact hi)
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D h
    have hsnd : D.snd = (D.fst.1, !D.fst.2) := Prod.ext hv.symm hnb
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, hsnd]
    apply segMeetAt_symm_left
    apply segMeetAt_of_noncollinear
    have hcr : cross2 (sub2 (doublePos SD ε (D.fst.1, D.fst.2)) (cMid SD δ D.fst.1))
     (sub2 (doublePos SD ε (D.fst.1, !D.fst.2)) (cMid SD δ D.fst.1)) =
     2 * cSideSign SD D.fst.1 * vSign SD D.fst.1 D.fst.2 * δ * ε := by
     simp [cross2, sub2, doublePos, cMid, vSign_not]; ring
    rw [hcr]
    have hcs : cSideSign SD D.fst.1 ≠ 0 := by unfold cSideSign; split_ifs <;> norm_num
    have hvs : vSign SD D.fst.1 D.fst.2 ≠ 0 := by unfold vSign; split_ifs <;> norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcs) hvs)
     (ne_of_gt hδ.delta_pos)) (ne_of_gt hε.eps_pos)
 self_disj := fun D i j hi hj hij => by
  unfold doublePts at hi hj ⊢; split_ifs at hi hj ⊢ with h
  · rw [oldOffsetPts_getElem, oldOffsetPts_getElem, oldOffsetPts_getElem, oldOffsetPts_getElem]
    exact hε.self_disj (toOldDart D h) D.fst.2 D.fst.2 i j
     (by rw [oldOffsetPts_length] at hi; exact hi)
     (by rw [oldOffsetPts_length] at hj; exact hj) hij
  · simp at hi hj; omega
 avoids_verts := fun D i hi w => by
  unfold doublePts at hi ⊢; split_ifs at hi ⊢ with h
  · rw [oldOffsetPts_getElem, oldOffsetPts_getElem]
    have hfst : ((toOldDart D h).fst, D.fst.2) = D.fst := rfl
    have hsnd : ((toOldDart D h).snd, D.fst.2) = D.snd := Prod.ext rfl h
    have hres := old_avoids_verts SD h4 hcol hε (toOldDart D h) D.fst.2 i
     (by rw [oldOffsetPts_length] at hi; exact hi) w
    rw [hfst, hsnd] at hres
    exact ⟨hres.1, hres.2.1, fun hlt => hres.2.2 (by rw [oldOffsetPts_length] at hlt; exact hlt)⟩
  · rw [carcList_getElem SD ε δ D h i (by omega), carcList_getElem SD ε δ D h (i + 1) hi]
    obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D h
    have hfst : (D.fst.1, D.fst.2) = D.fst := rfl
    have hsnd : (D.fst.1, !D.fst.2) = D.snd := Prod.ext hv hnb.symm
    have hres := carc_avoids_verts SD h4 hε hδ D.fst.1 D.fst.2 i (by simpa using hi) w
    rw [hfst, hsnd] at hres
    exact ⟨hres.1, hres.2.1, fun hlt => hres.2.2 (by simpa using hlt)⟩
 inter_good := fun D₁ D₂ hne i hi j hj => by
  by_cases h1 : D₁.fst.2 = D₁.snd.2 <;> by_cases h2 : D₂.fst.2 = D₂.snd.2
  · rw [doublePts_getElem_old SD ε δ D₁ h1, doublePts_getElem_old SD ε δ D₁ h1,
     doublePts_getElem_old SD ε δ D₂ h2, doublePts_getElem_old SD ε δ D₂ h2]
    have hi' : i + 1 < (SD.pts (toOldDart D₁ h1)).length := by rwa [doublePts_length_old SD ε δ D₁ h1] at hi
    have hj' : j + 1 < (SD.pts (toOldDart D₂ h2)).length := by rwa [doublePts_length_old SD ε δ D₂ h2] at hj
    by_cases hedge : (toOldDart D₁ h1).edge = (toOldDart D₂ h2).edge
    · left
      rw [boxK2_same_old_edge_disj SD h4 hcol hε D₁ D₂ hne h1 h2 hedge i hi' j hj']
      exact empty_subset _
    · rcases old_diff_edge_seg_inter SD h4 hε (toOldDart D₁ h1) (toOldDart D₂ h2) hedge D₁.fst.2 D₂.fst.2 i hi' j hj' with
       hdisj | hcr | ⟨_, hmeet⟩
      · left; rw [hdisj]; exact empty_subset _
      · right; exact hcr
      · left
        rcases hmeet with ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;>
         exact hm.trans (singleton_subset_iff.mpr (Set.mem_range_self _))
  · left
    rw [doublePts_getElem_old SD ε δ D₁ h1, doublePts_getElem_old SD ε δ D₁ h1,
     doublePts_getElem_carc SD ε δ D₂ h2, doublePts_getElem_carc SD ε δ D₂ h2,
     inter_comm]
    have hi' : i + 1 < (SD.pts (toOldDart D₁ h1)).length := by rwa [doublePts_length_old SD ε δ D₁ h1] at hi
    have hj' : j + 1 < 3 := by rwa [doublePts_length_carc SD ε δ D₂ h2] at hj
    rcases carc_vs_old_seg SD h4 hε hδ D₂.fst.1 D₂.fst.2 j hj'
     (toOldDart D₁ h1) D₁.fst.2 i hi' with hdisj | hmeet
    · rw [hdisj]; exact empty_subset _
    · rcases hmeet with ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;>
       exact hm.trans (singleton_subset_iff.mpr (Set.mem_range_self _))
  · left
    rw [doublePts_getElem_carc SD ε δ D₁ h1, doublePts_getElem_carc SD ε δ D₁ h1,
     doublePts_getElem_old SD ε δ D₂ h2, doublePts_getElem_old SD ε δ D₂ h2]
    have hi' : i + 1 < 3 := by rwa [doublePts_length_carc SD ε δ D₁ h1] at hi
    have hj' : j + 1 < (SD.pts (toOldDart D₂ h2)).length := by rwa [doublePts_length_old SD ε δ D₂ h2] at hj
    rcases carc_vs_old_seg SD h4 hε hδ D₁.fst.1 D₁.fst.2 i hi'
     (toOldDart D₂ h2) D₂.fst.2 j hj' with hdisj | hmeet
    · rw [hdisj]; exact empty_subset _
    · rcases hmeet with ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;>
       exact hm.trans (singleton_subset_iff.mpr (Set.mem_range_self _))
  · left
    rw [doublePts_getElem_carc SD ε δ D₁ h1, doublePts_getElem_carc SD ε δ D₁ h1,
     doublePts_getElem_carc SD ε δ D₂ h2, doublePts_getElem_carc SD ε δ D₂ h2,
     boxK2_carc_carc_disj SD h4 hε hδ D₁ D₂ hne h1 h2 i j]
    exact empty_subset _
 sign := doubleSign SD
 exit_dx_ne := fun D => by
  unfold doublePts; split_ifs with h
  · rw [oldOffsetPts_getElem]
    exact old_stub_dx_ne SD h4 hε (toOldDart D h) D.fst.2
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, cMid, doublePos]
    intro hEq
    have hcs : cSideSign SD D.fst.1 ≠ 0 := by unfold cSideSign; split_ifs <;> norm_num
    exact mul_ne_zero hcs (ne_of_gt hδ.delta_pos) (by linarith)
 distinct_exit_slopes := fun D₁ D₂ hfst hne => by
  by_cases h1 : D₁.fst.2 = D₁.snd.2 <;> by_cases h2 : D₂.fst.2 = D₂.snd.2
  · rw [doublePts_getElem_old SD ε δ D₁ h1, doublePts_getElem_old SD ε δ D₂ h2]
    dsimp only; intro hiff
    have hfst1 : (toOldDart D₁ h1).fst = (toOldDart D₂ h2).fst := by change D₁.fst.1 = D₂.fst.1; exact congrArg Prod.fst hfst
    have hb_eq : D₁.fst.2 = D₂.fst.2 := congrArg Prod.snd hfst
    have hne1 : toOldDart D₁ h1 ≠ toOldDart D₂ h2 := by
     intro hEq; apply hne
     have hs : D₁.snd.1 = D₂.snd.1 := congrArg (fun d : G.Dart => d.snd) hEq
     exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst (Prod.ext hs (h1.symm.trans (hb_eq.trans h2))))
    have hiff' : ((SD.pos (toOldDart D₁ h1).fst).1 < ((SD.pts (toOldDart D₁ h1))[1]'(by have := h4 (toOldDart D₁ h1); omega)).1) ↔
     ((SD.pos (toOldDart D₁ h1).fst).1 < ((SD.pts (toOldDart D₂ h2))[1]'(by have := h4 (toOldDart D₂ h2); omega)).1) := by
     have s1 := old_stub_side_iff SD h4 hε (toOldDart D₁ h1) D₁.fst.2
     have s2 := old_stub_side_iff SD h4 hε (toOldDart D₂ h2) D₂.fst.2
     have hp_eq : doublePos SD ε ((toOldDart D₂ h2).fst, D₂.fst.2) = doublePos SD ε D₁.fst := by change doublePos SD ε D₂.fst = _; rw [hfst]
     rw [hp_eq, ← hfst1] at s2
     exact s1.symm.trans (hiff.trans s2)
    have hcr := hε.same_side_slope (toOldDart D₁ h1) (toOldDart D₂ h2) hfst1 hne1 hiff' D₁.fst.2
    have hpt_eq : oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 1 (by have := h4 (toOldDart D₂ h2); omega) =
     oldOffsetPt SD ε (toOldDart D₂ h2) D₁.fst.2 1 (by have := h4 (toOldDart D₂ h2); omega) := by rw [hb_eq]
    rw [hpt_eq]
    exact hcr
  · rw [doublePts_getElem_old SD ε δ D₁ h1, doublePts_getElem_carc SD ε δ D₂ h2]
    simp only [carcPt, Nat.one_ne_zero, ↓reduceIte]
    intro hiff
    have hfst1 : D₁.fst.1 = D₂.fst.1 := congrArg Prod.fst hfst
    have hex : exitSide SD (toOldDart D₁ h1) = cSide SD (toOldDart D₁ h1).fst := by
     have s1 := old_stub_side_iff SD h4 hε (toOldDart D₁ h1) D₁.fst.2
     have s2 : ((doublePos SD ε D₁.fst).1 < (cMid SD δ D₂.fst.1).1) ↔ cSide SD D₁.fst.1 = true := by
      rw [← hfst1]; unfold doublePos cMid cSideSign
      cases hc : cSide SD D₁.fst.1 <;> simp [hδ.delta_pos, le_of_lt hδ.delta_pos]
     have hlt_iff : ((SD.pos (toOldDart D₁ h1).fst).1 < ((SD.pts (toOldDart D₁ h1))[1]'(by have := h4 (toOldDart D₁ h1); omega)).1) ↔
      cSide SD (toOldDart D₁ h1).fst = true := s1.symm.trans (hiff.trans s2)
     unfold exitSide
     exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hlt_iff)
    have hcs := hδ.carc_stub (toOldDart D₁ h1) hex
    rw [← hfst1]
    by_cases hbs : D₁.fst.2 = SD.sign D₁.fst.1
    · have hD1 : D₁.fst = (D₁.fst.1, SD.sign D₁.fst.1) := Prod.ext rfl hbs
      have hpt : oldOffsetPt SD ε (toOldDart D₁ h1) D₁.fst.2 1 (by have := h4 (toOldDart D₁ h1); omega) =
       oldOffsetPt SD ε (toOldDart D₁ h1) (SD.sign D₁.fst.1) 1 (by have := h4 (toOldDart D₁ h1); omega) := by rw [hbs]
      rw [hpt, hD1]; exact hcs.1
    · have hbs' : D₁.fst.2 = !(SD.sign D₁.fst.1) := by cases h' : D₁.fst.2 <;> cases h'' : SD.sign D₁.fst.1 <;> simp_all
      have hD1 : D₁.fst = (D₁.fst.1, !(SD.sign D₁.fst.1)) := Prod.ext rfl hbs'
      have hpt : oldOffsetPt SD ε (toOldDart D₁ h1) D₁.fst.2 1 (by have := h4 (toOldDart D₁ h1); omega) =
       oldOffsetPt SD ε (toOldDart D₁ h1) (!(SD.sign D₁.fst.1)) 1 (by have := h4 (toOldDart D₁ h1); omega) := by rw [hbs']
      rw [hpt, hD1]; exact hcs.2.1
  · rw [doublePts_getElem_carc SD ε δ D₁ h1, doublePts_getElem_old SD ε δ D₂ h2]
    simp only [carcPt, Nat.one_ne_zero, ↓reduceIte]
    intro hiff
    have hfst1 : D₁.fst.1 = D₂.fst.1 := congrArg Prod.fst hfst
    have hb_eq : D₁.fst.2 = D₂.fst.2 := congrArg Prod.snd hfst
    have hex : exitSide SD (toOldDart D₂ h2) = cSide SD (toOldDart D₂ h2).fst := by
     have s2 := old_stub_side_iff SD h4 hε (toOldDart D₂ h2) D₂.fst.2
     have s1 : ((doublePos SD ε D₁.fst).1 < (cMid SD δ D₁.fst.1).1) ↔ cSide SD D₁.fst.1 = true := by
      unfold doublePos cMid cSideSign
      cases hc : cSide SD D₁.fst.1 <;> simp [hδ.delta_pos, le_of_lt hδ.delta_pos]
     have hp_eq : doublePos SD ε ((toOldDart D₂ h2).fst, D₂.fst.2) = doublePos SD ε D₁.fst := by change doublePos SD ε D₂.fst = _; rw [hfst]
     rw [hp_eq] at s2
     have hlt_iff : ((SD.pos (toOldDart D₂ h2).fst).1 < ((SD.pts (toOldDart D₂ h2))[1]'(by have := h4 (toOldDart D₂ h2); omega)).1) ↔
      cSide SD (toOldDart D₂ h2).fst = true := by
      change _ ↔ cSide SD D₂.fst.1 = true
      rw [← hfst1]; exact s2.symm.trans (hiff.symm.trans s1)
     unfold exitSide
     exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hlt_iff)
    have hcs := hδ.carc_stub (toOldDart D₂ h2) hex
    have hcr_swap : ∀ u v : Pt, cross2 v u ≠ 0 → cross2 u v ≠ 0 := by
     intro u v h hz; apply h
     have : cross2 v u = -cross2 u v := by simp [cross2]; ring
     linarith
    apply hcr_swap
    rw [hfst1]
    by_cases hbs : D₂.fst.2 = SD.sign D₂.fst.1
    · have hD1 : D₁.fst = (D₂.fst.1, SD.sign D₂.fst.1) := Prod.ext hfst1 (hb_eq.trans hbs)
      have hpt : oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 1 (by have := h4 (toOldDart D₂ h2); omega) =
       oldOffsetPt SD ε (toOldDart D₂ h2) (SD.sign D₂.fst.1) 1 (by have := h4 (toOldDart D₂ h2); omega) := by rw [hbs]
      rw [hpt, hD1]; exact hcs.1
    · have hbs' : D₂.fst.2 = !(SD.sign D₂.fst.1) := by cases h' : D₂.fst.2 <;> cases h'' : SD.sign D₂.fst.1 <;> simp_all
      have hD1 : D₁.fst = (D₂.fst.1, !(SD.sign D₂.fst.1)) := Prod.ext hfst1 (hb_eq.trans hbs')
      have hpt : oldOffsetPt SD ε (toOldDart D₂ h2) D₂.fst.2 1 (by have := h4 (toOldDart D₂ h2); omega) =
       oldOffsetPt SD ε (toOldDart D₂ h2) (!(SD.sign D₂.fst.1)) 1 (by have := h4 (toOldDart D₂ h2); omega) := by rw [hbs']
      rw [hpt, hD1]; exact hcs.2.1
  · exfalso; apply hne
    obtain ⟨hv1, hnb1⟩ := boxK2_vert_eq_of_ne D₁ h1
    obtain ⟨hv2, hnb2⟩ := boxK2_vert_eq_of_ne D₂ h2
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst (Prod.ext (hv1.symm.trans ((congrArg Prod.fst hfst).trans hv2))
     (hnb1.trans (by rw [congrArg Prod.snd hfst]; exact hnb2.symm))))
 sign_compat := fun D => by
  unfold doubleSign
  by_cases h : D.fst.2 = D.snd.2
  · have hs : D.symm.fst.2 = D.symm.snd.2 := h.symm
    rw [doublePts_getElem_old SD ε δ D h, doublePts_getElem_old SD ε δ D.symm hs]
    have h1 : decide ((doublePos SD ε D.fst).1 < (oldOffsetPt SD ε (toOldDart D h) D.fst.2 1 (by have := h4 (toOldDart D h); omega)).1) =
     decide ((SD.pos (toOldDart D h).fst).1 < ((SD.pts (toOldDart D h))[1]'(by have := h4 (toOldDart D h); omega)).1) := by
     have s := old_stub_side_iff SD h4 hε (toOldDart D h) D.fst.2
     have hp : ((toOldDart D h).fst, D.fst.2) = D.fst := rfl
     rw [hp] at s
     exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using s)
    have h2 : decide ((doublePos SD ε D.snd).1 < (oldOffsetPt SD ε (toOldDart D.symm hs) D.symm.fst.2 1 (by have := h4 (toOldDart D.symm hs); omega)).1) =
     decide ((SD.pos (toOldDart D h).snd).1 < ((SD.pts (toOldDart D h).symm)[1]'(by have := h4 (toOldDart D h).symm; omega)).1) := by
     have s := old_stub_side_iff SD h4 hε (toOldDart D.symm hs) D.symm.fst.2
     have hp : ((toOldDart D.symm hs).fst, D.symm.fst.2) = D.snd := rfl
     rw [hp] at s
     have hts : toOldDart D.symm hs = (toOldDart D h).symm := toOldDart_symm D h
     have s' : ((doublePos SD ε D.snd).1 < (oldOffsetPt SD ε (toOldDart D.symm hs) D.symm.fst.2 1 (by have := h4 (toOldDart D.symm hs); omega)).1) ↔
      ((SD.pos (toOldDart D h).snd).1 < ((SD.pts (toOldDart D h).symm)[1]'(by have := h4 (toOldDart D h).symm; omega)).1) := by
      convert s using 2
      · rw [hts]; rfl
      · simp only [hts]
     exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using s')
    rw [h1, h2]
    have hsc := SD.sign_compat (toOldDart D h)
    have hb : D.snd.2 = D.fst.2 := h.symm
    rw [hb]
    have hxor : ∀ a b' c d' x : Bool, xor a b' = !(xor c d') → xor (xor a x) b' = !(xor (xor c x) d') := by decide
    exact hxor _ _ _ _ D.fst.2 hsc
  · have hs : D.symm.fst.2 ≠ D.symm.snd.2 := fun heq => h heq.symm
    rw [doublePts_getElem_carc SD ε δ D h, doublePts_getElem_carc SD ε δ D.symm hs]
    simp only [carcPt, Nat.one_ne_zero, ↓reduceIte]
    obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D h
    have h1 : decide ((doublePos SD ε D.fst).1 < (cMid SD δ D.fst.1).1) = cSide SD D.fst.1 := by
     unfold doublePos cMid cSideSign
     cases hc : cSide SD D.fst.1 <;> simp [hδ.delta_pos, le_of_lt hδ.delta_pos]
    have h2 : decide ((doublePos SD ε D.snd).1 < (cMid SD δ D.symm.fst.1).1) = cSide SD D.fst.1 := by
     have hpos2 : (doublePos SD ε D.snd).1 = (SD.pos D.fst.1).1 := by simp [doublePos, ← hv]
     have hmid2 : (cMid SD δ D.symm.fst.1).1 = (cMid SD δ D.fst.1).1 := by change (cMid SD δ D.snd.1).1 = _; rw [← hv]
     rw [hpos2, hmid2]; unfold cMid cSideSign
     cases hc : cSide SD D.fst.1 <;> simp [hδ.delta_pos, le_of_lt hδ.delta_pos]
    rw [h1, h2, ← hv, hnb]
    cases SD.sign D.fst.1 <;> cases D.fst.2 <;> cases cSide SD D.fst.1 <;> rfl
 non_shared_disj_or_cross := fun D₁ D₂ hne i hi j hj hns => by
  by_cases h1 : D₁.fst.2 = D₁.snd.2 <;> by_cases h2 : D₂.fst.2 = D₂.snd.2
  · rw [doublePts_getElem_old SD ε δ D₁ h1, doublePts_getElem_old SD ε δ D₁ h1,
     doublePts_getElem_old SD ε δ D₂ h2, doublePts_getElem_old SD ε δ D₂ h2]
    have hi' : i + 1 < (SD.pts (toOldDart D₁ h1)).length := by rwa [doublePts_length_old SD ε δ D₁ h1] at hi
    have hj' : j + 1 < (SD.pts (toOldDart D₂ h2)).length := by rwa [doublePts_length_old SD ε δ D₂ h2] at hj
    by_cases hedge : (toOldDart D₁ h1).edge = (toOldDart D₂ h2).edge
    · exact Or.inl (boxK2_same_old_edge_disj SD h4 hcol hε D₁ D₂ hne h1 h2 hedge i hi' j hj')
    · rcases old_diff_edge_seg_inter SD h4 hε (toOldDart D₁ h1) (toOldDart D₂ h2) hedge D₁.fst.2 D₂.fst.2 i hi' j hj' with
       hdisj | hcr | ⟨hbeq, hmeet⟩
      · exact Or.inl hdisj
      · exact Or.inr hcr
      · exfalso; rw [doublePts_length_old SD ε δ D₁ h1, doublePts_length_old SD ε δ D₂ h2] at hns
        rcases hmeet with ⟨rfl, rfl, hf, _⟩ | ⟨rfl, hjm, hf, _⟩ | ⟨him, rfl, hf, _⟩ | ⟨him, hjm, hf, _⟩
        · exact hns (Or.inl ⟨rfl, rfl, Prod.ext hf hbeq⟩)
        · exact hns (Or.inr (Or.inl ⟨rfl, hjm, Prod.ext hf (hbeq.trans h2)⟩))
        · exact hns (Or.inr (Or.inr (Or.inl ⟨him, rfl, Prod.ext hf (h1.symm.trans hbeq)⟩)))
        · exact hns (Or.inr (Or.inr (Or.inr ⟨him, hjm, Prod.ext hf (h1.symm.trans (hbeq.trans h2))⟩)))
  · left
    rw [doublePts_getElem_old SD ε δ D₁ h1, doublePts_getElem_old SD ε δ D₁ h1,
     doublePts_getElem_carc SD ε δ D₂ h2, doublePts_getElem_carc SD ε δ D₂ h2,
     inter_comm]
    have hi' : i + 1 < (SD.pts (toOldDart D₁ h1)).length := by rwa [doublePts_length_old SD ε δ D₁ h1] at hi
    have hj' : j + 1 < 3 := by rwa [doublePts_length_carc SD ε δ D₂ h2] at hj
    obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D₂ h2
    have hsnd : D₂.snd = (D₂.fst.1, !D₂.fst.2) := Prod.ext hv.symm hnb
    rcases carc_vs_old_seg SD h4 hε hδ D₂.fst.1 D₂.fst.2 j hj'
     (toOldDart D₁ h1) D₁.fst.2 i hi' with hdisj | hmeet
    · exact hdisj
    · exfalso; rw [doublePts_length_old SD ε δ D₁ h1, doublePts_length_carc SD ε δ D₂ h2] at hns
      rcases hmeet with ⟨rfl, rfl, hp, _⟩ | ⟨rfl, rfl, hp, _⟩ | ⟨him, rfl, hp, _⟩ | ⟨him, rfl, hp, _⟩
      · exact hns (Or.inl ⟨rfl, rfl, hp⟩)
      · exact hns (Or.inr (Or.inl ⟨rfl, rfl, hp.trans hsnd.symm⟩))
      · rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
        exact hns (Or.inr (Or.inr (Or.inl ⟨him, rfl, Prod.ext hp1 (h1.symm.trans hp2)⟩)))
      · rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
        have heq : D₁.snd = (D₂.fst.1, !D₂.fst.2) := Prod.ext hp1 (h1.symm.trans hp2)
        exact hns (Or.inr (Or.inr (Or.inr ⟨him, rfl, heq.trans hsnd.symm⟩)))
  · left
    rw [doublePts_getElem_carc SD ε δ D₁ h1, doublePts_getElem_carc SD ε δ D₁ h1,
     doublePts_getElem_old SD ε δ D₂ h2, doublePts_getElem_old SD ε δ D₂ h2]
    have hi' : i + 1 < 3 := by rwa [doublePts_length_carc SD ε δ D₁ h1] at hi
    have hj' : j + 1 < (SD.pts (toOldDart D₂ h2)).length := by rwa [doublePts_length_old SD ε δ D₂ h2] at hj
    obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D₁ h1
    have hsnd : D₁.snd = (D₁.fst.1, !D₁.fst.2) := Prod.ext hv.symm hnb
    rcases carc_vs_old_seg SD h4 hε hδ D₁.fst.1 D₁.fst.2 i hi'
     (toOldDart D₂ h2) D₂.fst.2 j hj' with hdisj | hmeet
    · exact hdisj
    · exfalso; rw [doublePts_length_carc SD ε δ D₁ h1, doublePts_length_old SD ε δ D₂ h2] at hns
      rcases hmeet with ⟨rfl, rfl, hp, _⟩ | ⟨rfl, rfl, hp, _⟩ | ⟨hjm, rfl, hp, _⟩ | ⟨hjm, rfl, hp, _⟩
      · exact hns (Or.inl ⟨rfl, rfl, hp.symm⟩)
      · exact hns (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hsnd.trans hp.symm⟩)))
      · rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
        exact hns (Or.inr (Or.inl ⟨rfl, hjm, (Prod.ext hp1 (h2.symm.trans hp2)).symm⟩))
      · rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
        have heq : D₂.snd = (D₁.fst.1, !D₁.fst.2) := Prod.ext hp1 (h2.symm.trans hp2)
        exact hns (Or.inr (Or.inr (Or.inr ⟨rfl, hjm, hsnd.trans heq.symm⟩)))
  · left
    rw [doublePts_getElem_carc SD ε δ D₁ h1, doublePts_getElem_carc SD ε δ D₁ h1,
     doublePts_getElem_carc SD ε δ D₂ h2, doublePts_getElem_carc SD ε δ D₂ h2]
    exact boxK2_carc_carc_disj SD h4 hε hδ D₁ D₂ hne h1 h2 i j
def mkOldDart {V : Type} {G : SimpleGraph V} (d : G.Dart) (b : Bool) : (boxK2 G).Dart :=
 ⟨((d.fst, b), (d.snd, b)), Or.inl ⟨rfl, d.adj⟩⟩
def mkCarcDart {V : Type} {G : SimpleGraph V} (v : V) (b : Bool) : (boxK2 G).Dart :=
 ⟨((v, b), (v, !b)), Or.inr ⟨rfl, by cases b <;> simp⟩⟩
open Classical in
lemma doubleDrawing_degs {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 (ε δ : ℝ) (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ) (v : V) (b : Bool) :
 let SD' := doubleDrawing SD h4 hcol ε δ hε hδ
 SD'.leftDeg (v, b) = SD.leftDeg v + (if cSide SD v then 0 else 1) ∧
 SD'.rightDeg (v, b) = SD.rightDeg v + (if cSide SD v then 1 else 0) := by
 intro SD'
 have hpos_eq : ∀ p, SD'.pos p = doublePos SD ε p := fun _ => rfl
 have hcarc_side :
  ((doublePos SD ε (v, b)).1 < (cMid SD δ v).1 ↔ cSide SD v = true) ∧
  ((cMid SD δ v).1 < (doublePos SD ε (v, b)).1 ↔ cSide SD v = false) := by
  unfold doublePos cMid cSideSign
  cases hc : cSide SD v <;> simp [hδ.delta_pos, le_of_lt hδ.delta_pos]
 have hcard_split : ∀ (P : (boxK2 G).Dart → Prop),
  (Finset.univ.filter fun D : (boxK2 G).Dart => D.fst = (v, b) ∧ P D).card =
  (Finset.univ.filter fun d : G.Dart => d.fst = v ∧ P (mkOldDart d b)).card +
  if P (mkCarcDart v b) then 1 else 0 := by
  intro P
  have hdisj : Disjoint
   (Finset.univ.filter fun D : (boxK2 G).Dart => D.fst = (v, b) ∧ P D ∧ D.fst.2 = D.snd.2)
   (Finset.univ.filter fun D : (boxK2 G).Dart => D.fst = (v, b) ∧ P D ∧ D.fst.2 ≠ D.snd.2) := by
   rw [Finset.disjoint_filter]; intro D _ h1 h2; exact h2.2.2 h1.2.2
  have hunion : (Finset.univ.filter fun D : (boxK2 G).Dart => D.fst = (v, b) ∧ P D) =
   (Finset.univ.filter fun D : (boxK2 G).Dart => D.fst = (v, b) ∧ P D ∧ D.fst.2 = D.snd.2) ∪
   (Finset.univ.filter fun D : (boxK2 G).Dart => D.fst = (v, b) ∧ P D ∧ D.fst.2 ≠ D.snd.2) := by
   ext D; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
   tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun D hD => toOldDart D (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD; exact hD.2.2))
     ?_ ?_ ?_
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
      have hEqD : mkOldDart (toOldDart D hD.2.2) b = D := by
       apply SimpleGraph.Dart.ext
       have hb1 : D.fst.2 = b := congrArg Prod.snd hD.1
       exact Prod.ext (Prod.ext rfl hb1.symm) (Prod.ext rfl (hb1.symm.trans hD.2.2))
      rw [hEqD]; exact ⟨congrArg Prod.fst hD.1, hD.2.1⟩
    · intro D₁ hD₁ D₂ hD₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD₁ hD₂
      have hb1 : D₁.fst.2 = b := congrArg Prod.snd hD₁.1
      have hb2 : D₂.fst.2 = b := congrArg Prod.snd hD₂.1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (hD₁.1.trans hD₂.1.symm)
       (Prod.ext (congrArg (fun d : G.Dart => d.snd) hEq) (hD₁.2.2.symm.trans (hb1.trans (hb2.symm.trans hD₂.2.2)))))
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨mkOldDart d b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Prod.ext hd.1 rfl, hd.2, rfl⟩
  · by_cases hP : P (mkCarcDart v b)
    · rw [if_pos hP]
      have hsing : (Finset.univ.filter fun D : (boxK2 G).Dart => D.fst = (v, b) ∧ P D ∧ D.fst.2 ≠ D.snd.2) =
       {mkCarcDart v b} := by
       ext D; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
       constructor
       · rintro ⟨hfst, _, hne⟩
         obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D hne
         have hfst1 : D.fst.1 = v := congrArg Prod.fst hfst
         have hfst2 : D.fst.2 = b := congrArg Prod.snd hfst
         exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst (Prod.ext (hv.symm.trans hfst1) (hnb.trans (congrArg Bool.not hfst2))))
       · rintro rfl; exact ⟨rfl, hP, by simp [mkCarcDart]⟩
      rw [hsing, Finset.card_singleton]
    · rw [if_neg hP, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro D _ ⟨hfst, hPD, hne⟩
      obtain ⟨hv, hnb⟩ := boxK2_vert_eq_of_ne D hne
      have hfst1 : D.fst.1 = v := congrArg Prod.fst hfst
      have hfst2 : D.fst.2 = b := congrArg Prod.snd hfst
      have hEq : D = mkCarcDart v b := SimpleGraph.Dart.ext _ _
       (Prod.ext hfst (Prod.ext (hv.symm.trans hfst1) (hnb.trans (congrArg Bool.not hfst2))))
      rw [hEq] at hPD; exact hP hPD
 have hold_pt1 : ∀ d : G.Dart,
  ((SD'.pts (mkOldDart d b))[1]'(by have := SD'.pts_len (mkOldDart d b); omega)) =
  oldOffsetPt SD ε d b 1 (by have := h4 d; omega) := by
  intro d
  have hpts : SD'.pts (mkOldDart d b) = oldOffsetPts SD ε d b := by
   change doublePts SD ε δ (mkOldDart d b) = _
   have heq : (mkOldDart d b).fst.2 = (mkOldDart d b).snd.2 := rfl
   unfold doublePts; rw [dif_pos heq]; rfl
  simp only [hpts, oldOffsetPts_getElem]
 have hcarc_pt1 :
  ((SD'.pts (mkCarcDart v b))[1]'(by have := SD'.pts_len (mkCarcDart v b); omega)) = cMid SD δ v := by
  have hpts : SD'.pts (mkCarcDart v b) = [doublePos SD ε (v, b), cMid SD δ v, doublePos SD ε (v, !b)] := by change doublePts SD ε δ (mkCarcDart v b) = _; unfold doublePts; rw [dif_neg (by simp [mkCarcDart])]; rfl
  simp only [hpts, List.getElem_cons_succ, List.getElem_cons_zero]
 constructor
 · unfold SignedPolyDrawing.leftDeg
   rw [hcard_split]
   congr 1
   · congr 1; ext d
     simp only [Finset.mem_filter, Finset.mem_univ, true_and]
     constructor <;> rintro ⟨hfst, hlt⟩ <;> refine ⟨hfst, ?_⟩
     · subst hfst
       rw [hold_pt1 d, hpos_eq] at hlt
       rcases lt_or_gt_of_ne (SD.exit_dx_ne d) with h1 | h2
       · exact h1
       · exfalso; linarith [(old_stub_side_iff SD h4 hε d b).mpr h2]
     · subst hfst
       rw [hold_pt1 d, hpos_eq]; exact (hε.stub_dx d b).2 hlt
   · rw [hcarc_pt1, hpos_eq]
     cases hc : cSide SD v
     · simp [hcarc_side.2.mpr hc]
     · have hnot : ¬ ((cMid SD δ v).1 < (doublePos SD ε (v, b)).1) := by
        intro h; have := hcarc_side.2.mp h; simp [hc] at this
       simp [hnot]
 · unfold SignedPolyDrawing.rightDeg
   rw [hcard_split]
   congr 1
   · congr 1; ext d
     simp only [Finset.mem_filter, Finset.mem_univ, true_and]
     constructor <;> rintro ⟨hfst, hlt⟩ <;> refine ⟨hfst, ?_⟩
     · subst hfst
       rw [hold_pt1 d, hpos_eq] at hlt
       exact (old_stub_side_iff SD h4 hε d b).mp hlt
     · subst hfst
       rw [hold_pt1 d, hpos_eq]; exact (old_stub_side_iff SD h4 hε d b).mpr hlt
   · rw [hcarc_pt1, hpos_eq]
     cases hc : cSide SD v
     · have hnot : ¬ ((doublePos SD ε (v, b)).1 < (cMid SD δ v).1) := by
        intro h; have := hcarc_side.1.mp h; simp [hc] at this
       simp [hnot]
     · simp [hcarc_side.1.mpr hc]
open Classical in
lemma doubleDrawing_balanced {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 (ε δ : ℝ) (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ)
 {k : ℕ} (hbal : SD.IsBalanced k) :
 (doubleDrawing SD h4 hcol ε δ hε hδ).IsBalanced (k + 1) := by
 intro ⟨v, b⟩
 obtain ⟨hl, hr⟩ := doubleDrawing_degs SD h4 hcol ε δ hε hδ v b
 rcases hbal v with ⟨hlv, hrv⟩ | ⟨hlv, hrv⟩
 · by_cases hle : SD.rightDeg v ≤ SD.leftDeg v
   · have hc : cSide SD v = true := by unfold cSide; exact decide_eq_true hle
     rw [hc] at hl hr; simp only [↓reduceIte, add_zero] at hl hr
     left; omega
   · have hc : cSide SD v = false := by unfold cSide; exact decide_eq_false hle
     rw [hc] at hl hr; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hl hr
     left; omega
 · have hle : SD.rightDeg v ≤ SD.leftDeg v := by omega
   have hc : cSide SD v = true := by unfold cSide; exact decide_eq_true hle
   rw [hc] at hl hr; simp only [↓reduceIte, add_zero] at hl hr
   left; omega
open Classical in
lemma doubleDrawing_stub_sum_eq {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) :
 (∑ d₁ : G.Dart, ∑ d₂ : G.Dart,
  if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ ∧ exitSide SD d₁ = exitSide SD d₂ then (1 : ℕ) else 0) =
 2 * ∑ v : V, (Nat.choose (SD.leftDeg v) 2 + Nat.choose (SD.rightDeg v) 2) := by
 have hchoose2 : ∀ n : ℕ, 2 * Nat.choose n 2 = n * (n - 1) := by
  intro n; rw [Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ m =>
   simp only [Nat.add_sub_cancel]
   exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)
 have hpair_card : ∀ (s : Finset G.Dart),
  (∑ d₁ ∈ s, ∑ d₂ ∈ s, if d₁ ≠ d₂ then (1 : ℕ) else 0) = s.card * (s.card - 1) := by
  intro s
  have : ∀ d₁ ∈ s, (∑ d₂ ∈ s, if d₁ ≠ d₂ then (1 : ℕ) else 0) = s.card - 1 := by
   intro d₁ hd₁
   rw [← Finset.card_filter]
   have hEq : s.filter (fun d₂ => d₁ ≠ d₂) = s.erase d₁ := by ext d₂; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
   rw [hEq, Finset.card_erase_of_mem hd₁]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
 rw [Finset.mul_sum]
 have hgroup : (∑ d₁ : G.Dart, ∑ d₂ : G.Dart,
  if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ ∧ exitSide SD d₁ = exitSide SD d₂ then (1 : ℕ) else 0) =
  ∑ v : V,
   ((∑ d₁ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = false),
    ∑ d₂ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = false),
    if d₁ ≠ d₂ then (1 : ℕ) else 0) +
    (∑ d₁ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = true),
     ∑ d₂ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = true),
     if d₁ ≠ d₂ then (1 : ℕ) else 0)) := by
  have hinner : ∀ d₁ : G.Dart,
   (∑ d₂ : G.Dart, if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ ∧ exitSide SD d₁ = exitSide SD d₂ then (1 : ℕ) else 0) =
   ∑ v : V,
    ((if d₁.fst = v ∧ exitSide SD d₁ = false then
     ∑ d₂ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = false), if d₁ ≠ d₂ then (1 : ℕ) else 0
     else 0) +
     (if d₁.fst = v ∧ exitSide SD d₁ = true then
      ∑ d₂ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = true), if d₁ ≠ d₂ then (1 : ℕ) else 0
      else 0)) := by
   intro d₁
   rw [Finset.sum_add_distrib]
   have hf : ∀ b : Bool,
    (∑ v : V, if d₁.fst = v ∧ exitSide SD d₁ = b then
     ∑ d₂ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = b), if d₁ ≠ d₂ then (1 : ℕ) else 0
    else 0) =
    if exitSide SD d₁ = b then
     ∑ d₂ ∈ Finset.univ.filter (fun d : G.Dart => d.fst = d₁.fst ∧ exitSide SD d = b), if d₁ ≠ d₂ then (1 : ℕ) else 0
    else 0 := by
    intro b
    rw [Finset.sum_eq_single d₁.fst]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
   rw [hf false, hf true]
   cases hs : exitSide SD d₁
   · simp only [↓reduceIte, Bool.false_eq_true, add_zero, Finset.sum_filter]
     refine Finset.sum_congr rfl fun d₂ _ => ?_
     by_cases h1 : d₂.fst = d₁.fst
     · by_cases h2 : exitSide SD d₂ = false
       · by_cases h3 : d₁ ≠ d₂
         · rw [if_pos ⟨h1.symm, h3, h2.symm⟩, if_pos ⟨h1, h2⟩, if_pos h3]
         · rw [if_neg (fun h => h3 h.2.1), if_pos ⟨h1, h2⟩, if_neg h3]
       · rw [if_neg (fun h => h2 h.2.2.symm), if_neg (fun h => h2 h.2)]
     · rw [if_neg (fun h => h1 h.1.symm), if_neg (fun h => h1 h.1)]
   · simp only [Bool.true_eq_false, ↓reduceIte, zero_add, Finset.sum_filter]
     refine Finset.sum_congr rfl fun d₂ _ => ?_
     by_cases h1 : d₂.fst = d₁.fst
     · by_cases h2 : exitSide SD d₂ = true
       · by_cases h3 : d₁ ≠ d₂
         · rw [if_pos ⟨h1.symm, h3, h2.symm⟩, if_pos ⟨h1, h2⟩, if_pos h3]
         · rw [if_neg (fun h => h3 h.2.1), if_pos ⟨h1, h2⟩, if_neg h3]
       · rw [if_neg (fun h => h2 h.2.2.symm), if_neg (fun h => h2 h.2)]
     · rw [if_neg (fun h => h1 h.1.symm), if_neg (fun h => h1 h.1)]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
 rw [hgroup]
 refine Finset.sum_congr rfl fun v _ => ?_
 rw [hpair_card, hpair_card]
 have hL : (Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = false)).card = SD.leftDeg v := by
  unfold SignedPolyDrawing.leftDeg; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hfst, h⟩ <;> refine ⟨hfst, ?_⟩
  · subst hfst; unfold exitSide at h
    exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h)) (SD.exit_dx_ne d)
  · subst hfst; unfold exitSide; exact decide_eq_false (not_lt.mpr (le_of_lt h))
 have hR : (Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ exitSide SD d = true)).card = SD.rightDeg v := by
  unfold SignedPolyDrawing.rightDeg; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hfst, h⟩ <;> refine ⟨hfst, ?_⟩
  · subst hfst; unfold exitSide at h; exact of_decide_eq_true h
  · subst hfst; unfold exitSide; exact decide_eq_true h
 rw [hL, hR, mul_add, hchoose2, hchoose2]
open Classical in
lemma doubleDrawing_carc_cross_zero {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 (ε δ : ℝ) (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ)
 (D₁ D₂ : (boxK2 G).Dart) (hne : D₁.edge ≠ D₂.edge)
 (hcarc : D₁.fst.2 ≠ D₁.snd.2 ∨ D₂.fst.2 ≠ D₂.snd.2) :
 (doubleDrawing SD h4 hcol ε δ hε hδ).toPolyDrawing.dartCrossCount D₁ D₂ = 0 := by
 unfold PolyDrawing.dartCrossCount
 rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
 intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ _ hsc
 have hi' : i + 1 < (doublePts SD ε δ D₁).length := by
  have := (doubleDrawing SD h4 hcol ε δ hε hδ).pts_len D₁
  change 2 ≤ (doublePts SD ε δ D₁).length at this
  change i < (doublePts SD ε δ D₁).length - 1 at hi
  omega
 have hj' : j + 1 < (doublePts SD ε δ D₂).length := by
  have := (doubleDrawing SD h4 hcol ε δ hε hδ).pts_len D₂
  change 2 ≤ (doublePts SD ε δ D₂).length at this
  change j < (doublePts SD ε δ D₂).length - 1 at hj
  omega
 have hdisj_or_meet : ∀ (a b c d : Pt),
  (segClosed a b ∩ segClosed c d = ∅ ∨ ∃ p, (p = a ∨ p = b ∨ p = c ∨ p = d) ∧ SegMeetAt a b c d p) →
  ¬ SegCross a b c d := by
  rintro a b c d (hd | ⟨p, hp, hm⟩)
  · exact not_segCross_of_disjoint hd
  · exact not_segCross_of_meetAt_endpoint hp hm
 apply hdisj_or_meet _ _ _ _ _ hsc
 change segClosed ((doublePts SD ε δ D₁)[i]'(by omega)) ((doublePts SD ε δ D₁)[i + 1]'hi') ∩
  segClosed ((doublePts SD ε δ D₂)[j]'(by omega)) ((doublePts SD ε δ D₂)[j + 1]'hj') = ∅ ∨
  ∃ p, (p = (doublePts SD ε δ D₁)[i]'(by omega) ∨ p = (doublePts SD ε δ D₁)[i + 1]'hi' ∨
   p = (doublePts SD ε δ D₂)[j]'(by omega) ∨ p = (doublePts SD ε δ D₂)[j + 1]'hj') ∧
   SegMeetAt ((doublePts SD ε δ D₁)[i]'(by omega)) ((doublePts SD ε δ D₁)[i + 1]'hi')
    ((doublePts SD ε δ D₂)[j]'(by omega)) ((doublePts SD ε δ D₂)[j + 1]'hj') p
 by_cases h1 : D₁.fst.2 = D₁.snd.2 <;> by_cases h2 : D₂.fst.2 = D₂.snd.2
 · rcases hcarc with hc | hc <;> [exact (hc h1).elim; exact (hc h2).elim]
 · rw [doublePts_getElem_old SD ε δ D₁ h1, doublePts_getElem_old SD ε δ D₁ h1,
    doublePts_getElem_carc SD ε δ D₂ h2, doublePts_getElem_carc SD ε δ D₂ h2]
   have hi'' : i + 1 < (SD.pts (toOldDart D₁ h1)).length := by rwa [doublePts_length_old SD ε δ D₁ h1] at hi'
   have hj'' : j + 1 < 3 := by rwa [doublePts_length_carc SD ε δ D₂ h2] at hj'
   rcases carc_vs_old_seg SD h4 hε hδ D₂.fst.1 D₂.fst.2 j hj''
    (toOldDart D₁ h1) D₁.fst.2 i hi'' with hdisj | hmeet
   · exact Or.inl (by rw [inter_comm]; exact hdisj)
   · right
     rcases hmeet with ⟨rfl, rfl, _, hm⟩ | ⟨rfl, rfl, _, hm⟩ | ⟨him, rfl, _, hm⟩ | ⟨him, rfl, _, hm⟩
     · exact ⟨doublePos SD ε (D₂.fst.1, D₂.fst.2), Or.inr (Or.inr (Or.inl rfl)),
        by unfold SegMeetAt at hm ⊢; rwa [inter_comm]⟩
     · exact ⟨doublePos SD ε (D₂.fst.1, !D₂.fst.2), Or.inr (Or.inr (Or.inr rfl)),
        by unfold SegMeetAt at hm ⊢; rwa [inter_comm]⟩
     · exact ⟨doublePos SD ε (D₂.fst.1, D₂.fst.2), Or.inr (Or.inr (Or.inl rfl)),
        by unfold SegMeetAt at hm ⊢; rwa [inter_comm]⟩
     · exact ⟨doublePos SD ε (D₂.fst.1, !D₂.fst.2), Or.inr (Or.inr (Or.inr rfl)),
        by unfold SegMeetAt at hm ⊢; rwa [inter_comm]⟩
 · rw [doublePts_getElem_carc SD ε δ D₁ h1, doublePts_getElem_carc SD ε δ D₁ h1,
    doublePts_getElem_old SD ε δ D₂ h2, doublePts_getElem_old SD ε δ D₂ h2]
   have hi'' : i + 1 < 3 := by rwa [doublePts_length_carc SD ε δ D₁ h1] at hi'
   have hj'' : j + 1 < (SD.pts (toOldDart D₂ h2)).length := by rwa [doublePts_length_old SD ε δ D₂ h2] at hj'
   rcases carc_vs_old_seg SD h4 hε hδ D₁.fst.1 D₁.fst.2 i hi''
    (toOldDart D₂ h2) D₂.fst.2 j hj'' with hdisj | hmeet
   · exact Or.inl hdisj
   · right
     rcases hmeet with ⟨rfl, rfl, _, hm⟩ | ⟨rfl, rfl, _, hm⟩ | ⟨hjm, rfl, _, hm⟩ | ⟨hjm, rfl, _, hm⟩
     · exact ⟨doublePos SD ε (D₁.fst.1, D₁.fst.2), Or.inl rfl, hm⟩
     · exact ⟨doublePos SD ε (D₁.fst.1, !D₁.fst.2), Or.inr (Or.inl rfl), hm⟩
     · exact ⟨doublePos SD ε (D₁.fst.1, D₁.fst.2), Or.inl rfl, hm⟩
     · exact ⟨doublePos SD ε (D₁.fst.1, !D₁.fst.2), Or.inr (Or.inl rfl), hm⟩
 · left
   rw [doublePts_getElem_carc SD ε δ D₁ h1, doublePts_getElem_carc SD ε δ D₁ h1,
    doublePts_getElem_carc SD ε δ D₂ h2, doublePts_getElem_carc SD ε δ D₂ h2]
   exact boxK2_carc_carc_disj SD h4 hε hδ D₁ D₂ hne h1 h2 i j
open Classical in
lemma doubleDrawing_same_cross_zero {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 (ε δ : ℝ) (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ)
 (d₁ d₂ : G.Dart) (b₁ b₂ : Bool)
 (hedge : d₁.edge = d₂.edge) (hne : (mkOldDart d₁ b₁).edge ≠ (mkOldDart d₂ b₂).edge) :
 (doubleDrawing SD h4 hcol ε δ hε hδ).toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) (mkOldDart d₂ b₂) = 0 := by
 unfold PolyDrawing.dartCrossCount
 rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
 intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ _ hsc
 have hpts1 : (doubleDrawing SD h4 hcol ε δ hε hδ).toPolyDrawing.pts (mkOldDart d₁ b₁) = oldOffsetPts SD ε d₁ b₁ := by change doublePts SD ε δ (mkOldDart d₁ b₁) = _; unfold doublePts; simp [mkOldDart]; rfl
 have hpts2 : (doubleDrawing SD h4 hcol ε δ hε hδ).toPolyDrawing.pts (mkOldDart d₂ b₂) = oldOffsetPts SD ε d₂ b₂ := by change doublePts SD ε δ (mkOldDart d₂ b₂) = _; unfold doublePts; simp [mkOldDart]; rfl
 have hi' : i + 1 < (SD.pts d₁).length := by have := SD.pts_len d₁; rw [hpts1, oldOffsetPts_length] at hi; omega
 have hj' : j + 1 < (SD.pts d₂).length := by have := SD.pts_len d₂; rw [hpts2, oldOffsetPts_length] at hj; omega
 have hsc' : SegCross (oldOffsetPt SD ε d₁ b₁ i (by omega)) (oldOffsetPt SD ε d₁ b₁ (i + 1) hi')
  (oldOffsetPt SD ε d₂ b₂ j (by omega)) (oldOffsetPt SD ε d₂ b₂ (j + 1) hj') := by
  convert hsc using 1 <;> (simp only [hpts1, hpts2, oldOffsetPts_getElem])
 have hdisj := boxK2_same_old_edge_disj SD h4 hcol hε (mkOldDart d₁ b₁) (mkOldDart d₂ b₂) hne rfl rfl hedge i hi' j hj'
 exact not_segCross_of_disjoint hdisj hsc'
open Classical in
lemma doubleDrawing_totalDartCross_le {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
 (SD : SignedPolyDrawing G) (h4 : ∀ d, 4 ≤ (SD.pts d).length)
 (hcol : ∀ d, unitDir ((SD.pts d)[0]'(by have := h4 d; omega)) ((SD.pts d)[1]'(by have := h4 d; omega)) =
  unitDir ((SD.pts d)[1]'(by have := h4 d; omega)) ((SD.pts d)[2]'(by have := h4 d; omega)))
 (ε δ : ℝ) (hε : DoubleEpsOk SD h4 ε) (hδ : DoubleDeltaOk SD h4 ε δ) :
 (doubleDrawing SD h4 hcol ε δ hε hδ).toPolyDrawing.totalDartCross ≤
  4 * SD.toPolyDrawing.totalDartCross +
  8 * ∑ v : V, (Nat.choose (SD.leftDeg v) 2 + Nat.choose (SD.rightDeg v) 2) := by
 let SD' := doubleDrawing SD h4 hcol ε δ hε hδ
 have hzero_carc := doubleDrawing_carc_cross_zero SD h4 hcol ε δ hε hδ
 have hzero_same := doubleDrawing_same_cross_zero SD h4 hcol ε δ hε hδ
 have hsum_old : SD'.toPolyDrawing.totalDartCross =
  ∑ d₁ : G.Dart, ∑ d₂ : G.Dart,
   if d₁.edge ≠ d₂.edge then
    ∑ b₁ : Bool, ∑ b₂ : Bool, SD'.toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) (mkOldDart d₂ b₂)
   else 0 := by
  unfold PolyDrawing.totalDartCross
  have hsplit' : ∀ f : (boxK2 G).Dart → ℕ,
   (∀ D, D.fst.2 ≠ D.snd.2 → f D = 0) →
   ∑ D : (boxK2 G).Dart, f D = ∑ d : G.Dart, ∑ b : Bool, f (mkOldDart d b) := by
   intro f hf
   rw [← Finset.sum_filter_of_ne (p := fun D : (boxK2 G).Dart => D.fst.2 = D.snd.2)
    (fun D _ hne => by by_contra h; exact hne (hf D h))]
   rw [← Finset.sum_product']
   refine (Finset.sum_bij (fun p _ => mkOldDart p.1 p.2) ?_ ?_ ?_ ?_).symm
   · intro p _; simp [mkOldDart]
   · intro ⟨d₁, b₁⟩ _ ⟨d₂, b₂⟩ _ hEq
     have hf1 : d₁.fst = d₂.fst := congrArg (fun D => D.fst.1) hEq
     have hs1 : d₁.snd = d₂.snd := congrArg (fun D => D.snd.1) hEq
     have hb : b₁ = b₂ := congrArg (fun D => D.fst.2) hEq
     exact Prod.ext (SimpleGraph.Dart.ext _ _ (Prod.ext hf1 hs1)) hb
   · intro D hD
     simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
     refine ⟨(toOldDart D hD, D.fst.2), Finset.mem_univ _, ?_⟩
     exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext rfl hD))
   · intro p _; rfl
  rw [hsplit' _ (fun D₁ h1 => Finset.sum_eq_zero fun D₂ _ => by
   split_ifs with hne
   · exact hzero_carc D₁ D₂ hne (Or.inl h1)
   · rfl)]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  have hinner : ∀ b₁ : Bool,
   ∑ D₂ : (boxK2 G).Dart, (if (mkOldDart d₁ b₁).edge ≠ D₂.edge then SD'.toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) D₂ else 0) =
   ∑ d₂ : G.Dart, ∑ b₂ : Bool, if d₁.edge ≠ d₂.edge then SD'.toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) (mkOldDart d₂ b₂) else 0 := by
   intro b₁
   rw [hsplit' _ (fun D₂ h2 => by
    split_ifs with hne
    · exact hzero_carc _ D₂ hne (Or.inr h2)
    · rfl)]
   refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
   by_cases hedge : d₁.edge = d₂.edge
   · rw [if_neg (not_not.mpr hedge)]
     split_ifs with hne
     · exact hzero_same d₁ d₂ b₁ b₂ hedge hne
     · rfl
   · have hne : (mkOldDart d₁ b₁).edge ≠ (mkOldDart d₂ b₂).edge := by
      intro hEq; apply hedge
      rcases dart_edge_eq_iff.mp hEq with h | h
      · have hD : d₁ = d₂ := SimpleGraph.Dart.ext _ _ (Prod.ext (congrArg (fun D => D.fst.1) h) (congrArg (fun D => D.snd.1) h))
        rw [hD]
      · have hD : d₁ = d₂.symm := SimpleGraph.Dart.ext _ _ (Prod.ext (congrArg (fun D => D.fst.1) h) (congrArg (fun D => D.snd.1) h))
        rw [hD]; simp
     rw [if_pos hedge, if_pos hne]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  split_ifs with hedge
  · rfl
  · simp
 let stubCross : G.Dart → G.Dart → Bool → Bool → ℕ := fun d₁ d₂ b₁ b₂ =>
  if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ ∧ exitSide SD d₁ = exitSide SD d₂ ∧
   SegCross (oldOffsetPt SD ε d₁ b₁ 0 (by have := h4 d₁; omega))
    (oldOffsetPt SD ε d₁ b₁ 1 (by have := h4 d₁; omega))
    (oldOffsetPt SD ε d₂ b₂ 0 (by have := h4 d₂; omega))
    (oldOffsetPt SD ε d₂ b₂ 1 (by have := h4 d₂; omega))
  then 1 else 0
 have hpair_le : ∀ (d₁ d₂ : G.Dart), d₁.edge ≠ d₂.edge → ∀ b₁ b₂ : Bool,
  SD'.toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) (mkOldDart d₂ b₂) ≤
  SD.toPolyDrawing.dartCrossCount d₁ d₂ +
  stubCross d₁ d₂ b₁ b₂ + stubCross d₁ d₂.symm b₁ b₂ +
  stubCross d₁.symm d₂ b₁ b₂ + stubCross d₁.symm d₂.symm b₁ b₂ := by
  intro d₁ d₂ hne b₁ b₂
  have hpts1 : SD'.toPolyDrawing.pts (mkOldDart d₁ b₁) = oldOffsetPts SD ε d₁ b₁ := by change doublePts SD ε δ (mkOldDart d₁ b₁) = _; unfold doublePts; simp [mkOldDart]; rfl
  have hpts2 : SD'.toPolyDrawing.pts (mkOldDart d₂ b₂) = oldOffsetPts SD ε d₂ b₂ := by change doublePts SD ε δ (mkOldDart d₂ b₂) = _; unfold doublePts; simp [mkOldDart]; rfl
  have hlen1 : (SD'.toPolyDrawing.pts (mkOldDart d₁ b₁)).length = (SD.pts d₁).length := by rw [hpts1, oldOffsetPts_length]
  have hlen2 : (SD'.toPolyDrawing.pts (mkOldDart d₂ b₂)).length = (SD.pts d₂).length := by rw [hpts2, oldOffsetPts_length]
  have hflip : ∀ (e : G.Dart) (c : Bool),
   oldOffsetPt SD ε e c ((SD.pts e).length - 2) (by have := h4 e; omega) =
    oldOffsetPt SD ε e.symm c 1 (by have := h4 e.symm; omega) ∧
   oldOffsetPt SD ε e c ((SD.pts e).length - 2 + 1) (by have := h4 e; omega) =
    oldOffsetPt SD ε e.symm c 0 (by have := h4 e.symm; omega) := by
   intro e c
   have hl : (SD.pts e.symm).length = (SD.pts e).length := by rw [SD.pts_symm, List.length_reverse]
   have h4e := h4 e
   constructor
   · rw [← oldOffsetPt_symm SD ε e c ((SD.pts e).length - 2) (by omega)]; congr 1; omega
   · rw [← oldOffsetPt_symm SD ε e c ((SD.pts e).length - 2 + 1) (by omega)]; congr 1; omega
  set S := Finset.univ.filter fun p : Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1) =>
   SegCross (oldOffsetPt SD ε d₁ b₁ p.1.1 (by have := h4 d₁; omega))
    (oldOffsetPt SD ε d₁ b₁ (p.1.1 + 1) (by have := h4 d₁; omega))
    (oldOffsetPt SD ε d₂ b₂ p.2.1 (by have := h4 d₂; omega))
    (oldOffsetPt SD ε d₂ b₂ (p.2.1 + 1) (by have := h4 d₂; omega))
  have hcard_eq : SD'.toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) (mkOldDart d₂ b₂) = S.card := by
   unfold PolyDrawing.dartCrossCount
   refine Finset.card_bij (fun p _ => (⟨p.1.1, by have := p.1.2; omega⟩, ⟨p.2.1, by have := p.2.2; omega⟩))
    ?_ ?_ ?_
   · intro p hp
     simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
     convert hp using 1 <;> (simp only [hpts1, hpts2, oldOffsetPts_getElem])
   · intro p₁ _ p₂ _ hEq; ext
     · exact congrArg (fun x => x.1.1) hEq
     · exact congrArg (fun x => x.2.1) hEq
   · intro q hq
     simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
     refine ⟨(⟨q.1.1, by have := q.1.2; omega⟩, ⟨q.2.1, by have := q.2.2; omega⟩), ?_, by ext <;> rfl⟩
     simp only [Finset.mem_filter, Finset.mem_univ, true_and]
     convert hq using 1 <;> (simp only [hpts1, hpts2, oldOffsetPts_getElem])
  rw [hcard_eq]
  set S_old := Finset.univ.filter fun p : Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1) =>
   SegCross ((SD.pts d₁)[p.1.1]'(by have := h4 d₁; omega))
    ((SD.pts d₁)[p.1.1 + 1]'(by have := h4 d₁; omega))
    ((SD.pts d₂)[p.2.1]'(by have := h4 d₂; omega))
    ((SD.pts d₂)[p.2.1 + 1]'(by have := h4 d₂; omega))
  set p00 : Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1) :=
   (⟨0, by have := h4 d₁; omega⟩, ⟨0, by have := h4 d₂; omega⟩)
  set p0m : Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1) :=
   (⟨0, by have := h4 d₁; omega⟩, ⟨(SD.pts d₂).length - 2, by have := h4 d₂; omega⟩)
  set pm0 : Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1) :=
   (⟨(SD.pts d₁).length - 2, by have := h4 d₁; omega⟩, ⟨0, by have := h4 d₂; omega⟩)
  set pmm : Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1) :=
   (⟨(SD.pts d₁).length - 2, by have := h4 d₁; omega⟩, ⟨(SD.pts d₂).length - 2, by have := h4 d₂; omega⟩)
  let f00 : Finset _ := if stubCross d₁ d₂ b₁ b₂ = 1 then {p00} else ∅
  let f0m : Finset _ := if stubCross d₁ d₂.symm b₁ b₂ = 1 then {p0m} else ∅
  let fm0 : Finset _ := if stubCross d₁.symm d₂ b₁ b₂ = 1 then {pm0} else ∅
  let fmm : Finset _ := if stubCross d₁.symm d₂.symm b₁ b₂ = 1 then {pmm} else ∅
  have hsub : S ⊆ S_old ∪ f00 ∪ f0m ∪ fm0 ∪ fmm := by
   intro p hp
   simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
   have hstub_check : ∀ (e₁ e₂ : G.Dart), e₁.edge ≠ e₂.edge → e₁.fst = e₂.fst →
    SegCross (oldOffsetPt SD ε e₁ b₁ 0 (by have := h4 e₁; omega))
     (oldOffsetPt SD ε e₁ b₁ 1 (by have := h4 e₁; omega))
     (oldOffsetPt SD ε e₂ b₂ 0 (by have := h4 e₂; omega))
     (oldOffsetPt SD ε e₂ b₂ 1 (by have := h4 e₂; omega)) →
    stubCross e₁ e₂ b₁ b₂ = 1 := by
    intro e₁ e₂ hene hfst hsc
    have hdne : e₁ ≠ e₂ := fun h => hene (congrArg SimpleGraph.Dart.edge h)
    have hst := old_start_stubs_inter SD h4 hε e₁ e₂ hfst hdne b₁ b₂
    have hsc0 : SegCross (doublePos SD ε (e₁.fst, b₁)) (oldOffsetPt SD ε e₁ b₁ 1 (by have := h4 e₁; omega))
     (doublePos SD ε (e₂.fst, b₂)) (oldOffsetPt SD ε e₂ b₂ 1 (by have := h4 e₂; omega)) := by
     rwa [oldOffsetPt_zero, oldOffsetPt_zero] at hsc
    have hside : exitSide SD e₁ = exitSide SD e₂ := by
     split_ifs at hst with hb hs
     · exact (not_segCross_of_meetAt_endpoint (Or.inl rfl) hst hsc0).elim
     · exact (not_segCross_of_disjoint hst hsc0).elim
     · push Not at hs; exact hs
    dsimp only [stubCross]
    rw [if_pos ⟨hfst, hdne, hside, hsc⟩]
   by_cases h00 : p.1.1 = 0 ∧ p.2.1 = 0 ∧ d₁.fst = d₂.fst
   · rcases h00 with ⟨hi0, hj0, hfst⟩
     have hp_eq : p = p00 := by ext <;> simp [p00, hi0, hj0]
     subst hp_eq
     have h1 : stubCross d₁ d₂ b₁ b₂ = 1 := hstub_check d₁ d₂ hne hfst hp
     simp [f00, h1]
   · by_cases h0m : p.1.1 = 0 ∧ p.2.1 + 2 = (SD.pts d₂).length ∧ d₁.fst = d₂.snd
     · rcases h0m with ⟨hi0, hjm, hfst⟩
       have hp_eq : p = p0m := by ext <;> [exact hi0; (dsimp [p0m]; omega)]
       subst hp_eq
       obtain ⟨ha2, hb2⟩ := hflip d₂ b₂
       have hsc' : SegCross (oldOffsetPt SD ε d₁ b₁ 0 (by have := h4 d₁; omega))
        (oldOffsetPt SD ε d₁ b₁ 1 (by have := h4 d₁; omega))
        (oldOffsetPt SD ε d₂.symm b₂ 0 (by have := h4 d₂.symm; omega))
        (oldOffsetPt SD ε d₂.symm b₂ 1 (by have := h4 d₂.symm; omega)) := by
        dsimp [p0m] at hp; rw [ha2, hb2] at hp; exact (segCross_swap_right _ _ _ _).mp hp
       have h1 : stubCross d₁ d₂.symm b₁ b₂ = 1 := hstub_check d₁ d₂.symm (by simpa using hne) hfst hsc'
       simp [f0m, h1]
     · by_cases hm0 : p.1.1 + 2 = (SD.pts d₁).length ∧ p.2.1 = 0 ∧ d₁.snd = d₂.fst
       · rcases hm0 with ⟨him, hj0, hfst⟩
         have hp_eq : p = pm0 := by ext <;> [(dsimp [pm0]; omega); exact hj0]
         subst hp_eq
         obtain ⟨ha1, hb1⟩ := hflip d₁ b₁
         have hsc' : SegCross (oldOffsetPt SD ε d₁.symm b₁ 0 (by have := h4 d₁.symm; omega))
          (oldOffsetPt SD ε d₁.symm b₁ 1 (by have := h4 d₁.symm; omega))
          (oldOffsetPt SD ε d₂ b₂ 0 (by have := h4 d₂; omega))
          (oldOffsetPt SD ε d₂ b₂ 1 (by have := h4 d₂; omega)) := by
          dsimp [pm0] at hp; rw [ha1, hb1] at hp; exact (segCross_swap_left _ _ _ _).mp hp
         have h1 : stubCross d₁.symm d₂ b₁ b₂ = 1 := hstub_check d₁.symm d₂ (by simpa using hne) hfst hsc'
         simp [fm0, h1]
       · by_cases hmm : p.1.1 + 2 = (SD.pts d₁).length ∧ p.2.1 + 2 = (SD.pts d₂).length ∧ d₁.snd = d₂.snd
         · rcases hmm with ⟨him, hjm, hfst⟩
           have hp_eq : p = pmm := by ext <;> (dsimp [pmm]; omega)
           subst hp_eq
           obtain ⟨ha1, hb1⟩ := hflip d₁ b₁
           obtain ⟨ha2, hb2⟩ := hflip d₂ b₂
           have hsc' : SegCross (oldOffsetPt SD ε d₁.symm b₁ 0 (by have := h4 d₁.symm; omega))
            (oldOffsetPt SD ε d₁.symm b₁ 1 (by have := h4 d₁.symm; omega))
            (oldOffsetPt SD ε d₂.symm b₂ 0 (by have := h4 d₂.symm; omega))
            (oldOffsetPt SD ε d₂.symm b₂ 1 (by have := h4 d₂.symm; omega)) := by
            dsimp [pmm] at hp; rw [ha1, hb1, ha2, hb2] at hp
            exact (segCross_swap_left _ _ _ _).mp ((segCross_swap_right _ _ _ _).mp hp)
           have h1 : stubCross d₁.symm d₂.symm b₁ b₂ = 1 :=
            hstub_check d₁.symm d₂.symm (by simpa using hne) hfst hsc'
           simp [fmm, h1]
         · have hns : ¬ ((p.1.1 = 0 ∧ p.2.1 = 0 ∧ d₁.fst = d₂.fst) ∨
            (p.1.1 = 0 ∧ p.2.1 + 2 = (SD.pts d₂).length ∧ d₁.fst = d₂.snd) ∨
            (p.1.1 + 2 = (SD.pts d₁).length ∧ p.2.1 = 0 ∧ d₁.snd = d₂.fst) ∨
            (p.1.1 + 2 = (SD.pts d₁).length ∧ p.2.1 + 2 = (SD.pts d₂).length ∧ d₁.snd = d₂.snd)) := by
            rintro (h | h | h | h)
            · exact h00 h
            · exact h0m h
            · exact hm0 h
            · exact hmm h
           rcases SD.non_shared_disj_or_cross d₁ d₂ hne p.1.1 (by have := h4 d₁; omega)
            p.2.1 (by have := h4 d₂; omega) hns with hdisj | hcr
           · exfalso
             exact not_segCross_of_disjoint
              ((hε.non_shared d₁ d₂ hne b₁ b₂ p.1.1 (by have := h4 d₁; omega) p.2.1 (by have := h4 d₂; omega) hns).1 hdisj) hp
           · simp only [Finset.mem_union]
             left; left; left; left
             simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and]
             exact hcr
  have hcard_f : ∀ (n : ℕ) (x : Fin ((SD.pts d₁).length - 1) × Fin ((SD.pts d₂).length - 1)),
   (if n = 1 then ({x} : Finset _) else ∅).card ≤ n := by
   intro n x; split_ifs with h <;> simp [h]
  calc S.card ≤ (S_old ∪ f00 ∪ f0m ∪ fm0 ∪ fmm).card := Finset.card_le_card hsub
   _ ≤ (S_old ∪ f00 ∪ f0m ∪ fm0).card + fmm.card := Finset.card_union_le _ _
   _ ≤ (S_old ∪ f00 ∪ f0m).card + fm0.card + fmm.card := by linarith [Finset.card_union_le (S_old ∪ f00 ∪ f0m) fm0]
   _ ≤ (S_old ∪ f00).card + f0m.card + fm0.card + fmm.card := by linarith [Finset.card_union_le (S_old ∪ f00) f0m]
   _ ≤ S_old.card + f00.card + f0m.card + fm0.card + fmm.card := by linarith [Finset.card_union_le S_old f00]
   _ ≤ SD.toPolyDrawing.dartCrossCount d₁ d₂ +
    stubCross d₁ d₂ b₁ b₂ + stubCross d₁ d₂.symm b₁ b₂ +
    stubCross d₁.symm d₂ b₁ b₂ + stubCross d₁.symm d₂.symm b₁ b₂ := by
    have h0 : S_old.card = SD.toPolyDrawing.dartCrossCount d₁ d₂ := rfl
    have h1 : f00.card ≤ stubCross d₁ d₂ b₁ b₂ := hcard_f (stubCross d₁ d₂ b₁ b₂) p00
    have h2 : f0m.card ≤ stubCross d₁ d₂.symm b₁ b₂ := hcard_f (stubCross d₁ d₂.symm b₁ b₂) p0m
    have h3 : fm0.card ≤ stubCross d₁.symm d₂ b₁ b₂ := hcard_f (stubCross d₁.symm d₂ b₁ b₂) pm0
    have h4'' : fmm.card ≤ stubCross d₁.symm d₂.symm b₁ b₂ := hcard_f (stubCross d₁.symm d₂.symm b₁ b₂) pmm
    omega
 have hstub_bool_le : ∀ (d₁ d₂ : G.Dart),
  ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂ ≤
  if d₁.fst = d₂.fst ∧ d₁ ≠ d₂ ∧ exitSide SD d₁ = exitSide SD d₂ then 1 else 0 := by
  intro d₁ d₂
  split_ifs with hcond
  · rcases hcond with ⟨hfst, hne, hside⟩
    have hdiag : ∀ b : Bool, stubCross d₁ d₂ b b = 0 := by
     intro b
     dsimp only [stubCross]
     rw [if_neg]
     rintro ⟨_, _, _, hsc⟩
     rw [oldOffsetPt_zero, oldOffsetPt_zero] at hsc
     have hst := old_start_stubs_inter SD h4 hε d₁ d₂ hfst hne b b
     rw [if_pos rfl] at hst
     exact not_segCross_of_meetAt_endpoint (Or.inl rfl) hst hsc
    have hoff_at_most_one : stubCross d₁ d₂ true false = 0 ∨ stubCross d₁ d₂ false true = 0 := by
     set p := SD.pos d₁.fst
     set q₁ := (SD.pts d₁)[1]'(by have := h4 d₁; omega)
     set q₂ := (SD.pts d₂)[1]'(by have := h4 d₂; omega)
     have hiff : (p.1 < q₁.1) ↔ (p.1 < q₂.1) := by
      unfold exitSide at hside; rw [← hfst] at hside
      simpa using Bool.eq_iff_iff.mp hside
     have hpos_prod : 0 < (q₁.1 - p.1) * (q₂.1 - p.1) := by
      rcases lt_or_gt_of_ne (SD.exit_dx_ne d₁) with h1 | h1
      · have hq2ne : q₂.1 ≠ p.1 := by dsimp only [p, q₂]; rw [hfst]; exact SD.exit_dx_ne d₂
        have h2 : q₂.1 < p.1 := lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt h1) (hiff.mpr h))) hq2ne
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith [hiff.mp h1])
     have ho : orient2 p q₁ q₂ ≠ 0 := SD.distinct_exit_slopes d₁ d₂ hfst hne hiff
     have hdx1_ne : q₁.1 - p.1 ≠ 0 := sub_ne_zero.mpr (SD.exit_dx_ne d₁)
     rcases lt_or_gt_of_ne (mul_ne_zero hdx1_ne ho) with habove | hbelow
     · cases hs : SD.sign d₁.fst
       · right
         dsimp only [stubCross]; rw [if_neg]; rintro ⟨_, _, _, hsc⟩
         rw [oldOffsetPt_zero, oldOffsetPt_zero] at hsc
         have hd := hε.same_side_opp d₁ d₂ hfst hne hpos_prod habove false true (by decide)
         have hv1 : vSign SD d₁.fst false = 1 := by simp [vSign, hs]
         rw [if_pos hv1] at hd
         exact not_segCross_of_disjoint hd hsc
       · left
         dsimp only [stubCross]; rw [if_neg]; rintro ⟨_, _, _, hsc⟩
         rw [oldOffsetPt_zero, oldOffsetPt_zero] at hsc
         have hd := hε.same_side_opp d₁ d₂ hfst hne hpos_prod habove true false (by decide)
         have hv1 : vSign SD d₁.fst true = 1 := by simp [vSign, hs]
         rw [if_pos hv1] at hd
         exact not_segCross_of_disjoint hd hsc
     · have hsym : orient2 p q₂ q₁ = -orient2 p q₁ q₂ := by simp [orient2, cross2]; ring
       have habove2 : (q₂.1 - p.1) * orient2 p q₂ q₁ < 0 := by
        have hmul : ((q₁.1 - p.1) * (q₂.1 - p.1)) * ((q₁.1 - p.1) * orient2 p q₁ q₂) > 0 :=
         mul_pos hpos_prod hbelow
        have hEq : ((q₁.1 - p.1) * (q₂.1 - p.1)) * ((q₁.1 - p.1) * orient2 p q₁ q₂) =
         -(q₁.1 - p.1) ^ 2 * ((q₂.1 - p.1) * orient2 p q₂ q₁) := by rw [hsym]; ring
        have hsq : 0 < (q₁.1 - p.1) ^ 2 := sq_pos_of_ne_zero hdx1_ne
        nlinarith
       cases hs : SD.sign d₁.fst
       · left
         dsimp only [stubCross]; rw [if_neg]; rintro ⟨_, _, _, hsc⟩
         rw [oldOffsetPt_zero, oldOffsetPt_zero] at hsc
         have hd := hε.same_side_opp d₂ d₁ hfst.symm hne.symm
          (by rw [← hfst, mul_comm]; exact hpos_prod) (by rw [← hfst]; exact habove2) false true (by decide)
         have hv1 : vSign SD d₂.fst false = 1 := by rw [← hfst]; simp [vSign, hs]
         rw [if_pos hv1] at hd
         exact not_segCross_of_disjoint hd ((segCross_symm _ _ _ _).mp hsc)
       · right
         dsimp only [stubCross]; rw [if_neg]; rintro ⟨_, _, _, hsc⟩
         rw [oldOffsetPt_zero, oldOffsetPt_zero] at hsc
         have hd := hε.same_side_opp d₂ d₁ hfst.symm hne.symm
          (by rw [← hfst, mul_comm]; exact hpos_prod) (by rw [← hfst]; exact habove2) true false (by decide)
         have hv1 : vSign SD d₂.fst true = 1 := by rw [← hfst]; simp [vSign, hs]
         rw [if_pos hv1] at hd
         exact not_segCross_of_disjoint hd ((segCross_symm _ _ _ _).mp hsc)
    have hle1 : ∀ b₁ b₂, stubCross d₁ d₂ b₁ b₂ ≤ 1 := fun b₁ b₂ => by
     dsimp only [stubCross]; split_ifs <;> omega
    simp only [Fintype.sum_bool, hdiag]
    rcases hoff_at_most_one with h | h <;> rw [h] <;> have := hle1 true false <;> have := hle1 false true <;> omega
  · exact le_of_eq (Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => by
     dsimp only [stubCross]; rw [if_neg]; rintro ⟨h1, h2, h3, _⟩; exact hcond ⟨h1, h2, h3⟩)
 rw [hsum_old]
 have h1 : (∑ d₁ : G.Dart, ∑ d₂ : G.Dart,
  if d₁.edge ≠ d₂.edge then
   ∑ b₁ : Bool, ∑ b₂ : Bool, SD'.toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) (mkOldDart d₂ b₂)
  else 0) ≤
  (∑ d₁ : G.Dart, ∑ d₂ : G.Dart,
   if d₁.edge ≠ d₂.edge then 4 * SD.toPolyDrawing.dartCrossCount d₁ d₂ else 0) +
  (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂) +
  (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂.symm b₁ b₂) +
  (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁.symm d₂ b₁ b₂) +
  (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁.symm d₂.symm b₁ b₂) := by
  have hsum_add : ∀ (A B C D E : G.Dart → G.Dart → ℕ),
   (∑ d₁, ∑ d₂, (A d₁ d₂ + B d₁ d₂ + C d₁ d₂ + D d₁ d₂ + E d₁ d₂)) =
   (∑ d₁, ∑ d₂, A d₁ d₂) + (∑ d₁, ∑ d₂, B d₁ d₂) + (∑ d₁, ∑ d₂, C d₁ d₂) +
   (∑ d₁, ∑ d₂, D d₁ d₂) + (∑ d₁, ∑ d₂, E d₁ d₂) := by
   intro A B C D E; simp only [Finset.sum_add_distrib]
  rw [← hsum_add]
  refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
  split_ifs with hne
  · have hle := fun b₁ b₂ => hpair_le d₁ d₂ hne b₁ b₂
    have hs : (∑ b₁ : Bool, ∑ b₂ : Bool, SD'.toPolyDrawing.dartCrossCount (mkOldDart d₁ b₁) (mkOldDart d₂ b₂)) ≤
     ∑ b₁ : Bool, ∑ b₂ : Bool, (SD.toPolyDrawing.dartCrossCount d₁ d₂ +
      stubCross d₁ d₂ b₁ b₂ + stubCross d₁ d₂.symm b₁ b₂ +
      stubCross d₁.symm d₂ b₁ b₂ + stubCross d₁.symm d₂.symm b₁ b₂) :=
     Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ => hle b₁ b₂
    have h4eq : 2 * (2 * SD.toPolyDrawing.dartCrossCount d₁ d₂) = 4 * SD.toPolyDrawing.dartCrossCount d₁ d₂ := by omega
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
     smul_eq_mul, h4eq] using hs
  · exact Nat.zero_le _
 have hsymm_eq : ∀ f : G.Dart → ℕ, (∑ d : G.Dart, f d.symm) = ∑ d : G.Dart, f d := fun f =>
  Fintype.sum_equiv (Equiv.ofBijective SimpleGraph.Dart.symm
   ⟨SimpleGraph.Dart.symm_involutive.injective, SimpleGraph.Dart.symm_involutive.surjective⟩) _ _ (fun _ => rfl)
 have hs0 : (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂) ≤
  2 * ∑ v : V, (Nat.choose (SD.leftDeg v) 2 + Nat.choose (SD.rightDeg v) 2) := by
  rw [← doubleDrawing_stub_sum_eq SD]
  exact Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => hstub_bool_le d₁ d₂
 have hs1 : (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂.symm b₁ b₂) =
  ∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂ :=
  Finset.sum_congr rfl fun d₁ _ => hsymm_eq (fun d₂ => ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂)
 have hs2 : (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁.symm d₂ b₁ b₂) =
  ∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂ :=
  hsymm_eq (fun d₁ => ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂)
 have hs3 : (∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁.symm d₂.symm b₁ b₂) =
  ∑ d₁ : G.Dart, ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂ b₁ b₂ := by
  rw [hsymm_eq (fun d₁ => ∑ d₂ : G.Dart, ∑ b₁ : Bool, ∑ b₂ : Bool, stubCross d₁ d₂.symm b₁ b₂), hs1]
 have hold : (∑ d₁ : G.Dart, ∑ d₂ : G.Dart,
  if d₁.edge ≠ d₂.edge then 4 * SD.toPolyDrawing.dartCrossCount d₁ d₂ else 0) =
  4 * SD.toPolyDrawing.totalDartCross := by
  unfold PolyDrawing.totalDartCross
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
  split_ifs <;> simp
 rw [hold, hs1, hs2, hs3] at h1
 omega
open Classical in
theorem SignedPolyDrawing.exists_double {V : Type} [Fintype V] [DecidableEq V]
 {G : SimpleGraph V} {k : ℕ} (SD : SignedPolyDrawing G) (hbal : SD.IsBalanced k) :
 ∃ SD' : SignedPolyDrawing (boxK2 G),
  SD'.IsBalanced (k + 1) ∧
  SD'.toPolyDrawing.totalDartCross ≤
   4 * SD.toPolyDrawing.totalDartCross +
   8 * ∑ v : V, (Nat.choose (SD.leftDeg v) 2 + Nat.choose (SD.rightDeg v) 2) := by
 obtain ⟨SDs, h4, _, _, hdegs, hcross, hcol, _⟩ := SD.exists_stubbed
 have hbal_s : SDs.IsBalanced k := by intro v; rw [(hdegs v).1, (hdegs v).2]; exact hbal v
 obtain ⟨ε, hε⟩ := exists_doubleEpsOk SDs h4 hcol
 obtain ⟨δ, hδ⟩ := exists_doubleDeltaOk SDs h4 hε
 refine ⟨doubleDrawing SDs h4 hcol ε δ hε hδ,
  doubleDrawing_balanced SDs h4 hcol ε δ hε hδ hbal_s, ?_⟩
 have hle := doubleDrawing_totalDartCross_le SDs h4 hcol ε δ hε hδ
 rw [hcross] at hle
 have hsum_eq : (∑ v : V, (Nat.choose (SDs.leftDeg v) 2 + Nat.choose (SDs.rightDeg v) 2)) =
  ∑ v : V, (Nat.choose (SD.leftDeg v) 2 + Nat.choose (SD.rightDeg v) 2) :=
  Finset.sum_congr rfl fun v _ => by rw [(hdegs v).1, (hdegs v).2]
 rwa [hsum_eq] at hle
open Classical in
theorem exists_double_hypercube (d : ℕ) (SD : SignedPolyDrawing (hypercube d))
 (hbal : SD.IsBalanced d) :
 ∃ SD' : SignedPolyDrawing (hypercube (d + 1)),
  SD'.IsBalanced (d + 1) ∧
  SD'.toPolyDrawing.totalDartCross ≤
   4 * SD.toPolyDrawing.totalDartCross + 8 * (2 ^ d * localCost d) := by
 obtain ⟨SD1, hbal1, hle1⟩ := SD.exists_double hbal
 refine ⟨SD1.mapIso (hypercubeSuccIso d),
  SignedPolyDrawing.mapIso_balanced (hypercubeSuccIso d) SD1 (d + 1) hbal1, ?_⟩
 rw [SignedPolyDrawing.mapIso_totalDartCross]
 have hsum : (∑ v : Fin d → Bool, (Nat.choose (SD.leftDeg v) 2 + Nat.choose (SD.rightDeg v) 2)) =
  2 ^ d * localCost d := by
  have hterm : ∀ v : Fin d → Bool,
   Nat.choose (SD.leftDeg v) 2 + Nat.choose (SD.rightDeg v) 2 = localCost d := by
   intro v
   rcases hbal v with ⟨hl, hr⟩ | ⟨hl, hr⟩
   · rw [hl, hr]; rfl
   · rw [hl, hr, add_comm]; rfl
  rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_const, Finset.card_univ,
   Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
 rwa [hsum] at hle1
open Classical in
theorem exists_polyDrawing_bound_all
 (Q7 : SignedPolyDrawing (hypercube 7))
 (hQ7_bal : Q7.IsBalanced 7)
 (hQ7_cross : Q7.toPolyDrawing.totalDartCross ≤ 8 * 1744) :
 ∀ d : ℕ, ∃ (PD : PolyDrawing (hypercube d)) (B : ℕ),
  (B : ℝ) ≤ 5 / 32 * 4 ^ d ∧ PD.totalDartCross ≤ 8 * B := by
 have hsmall : ∀ d : ℕ, ∃ SD : SignedPolyDrawing (hypercube d),
  SD.IsBalanced d ∧ SD.toPolyDrawing.totalDartCross ≤ 8 * madejBound d := by
  intro d
  induction d with
  | zero =>
   exact ⟨q0SignedPoly, q0SignedPoly_balanced, by rw [q0SignedPoly_cross]; simp [madejBound]⟩
  | succ d ih =>
   obtain ⟨SD, hbal, hle⟩ := ih
   obtain ⟨SD', hbal', hle'⟩ := exists_double_hypercube d SD hbal
   refine ⟨SD', hbal', ?_⟩
   simp only [madejBound]
   omega
 have hlarge : ∀ k : ℕ, ∃ SD : SignedPolyDrawing (hypercube (7 + k)),
  SD.IsBalanced (7 + k) ∧ SD.toPolyDrawing.totalDartCross ≤ 8 * q7Bound k := by
  intro k
  induction k with
  | zero =>
   exact ⟨Q7, hQ7_bal, hQ7_cross⟩
  | succ k ih =>
   obtain ⟨SD, hbal, hle⟩ := ih
   obtain ⟨SD', hbal', hle'⟩ := exists_double_hypercube (7 + k) SD hbal
   refine ⟨SD', hbal', ?_⟩
   simp only [q7Bound]
   omega
 intro d
 by_cases hd : d < 7
 · obtain ⟨SD, _, hle⟩ := hsmall d
   exact ⟨SD.toPolyDrawing, madejBound d, madejBound_le_small d hd, hle⟩
 · have hge : 7 ≤ d := by omega
   obtain ⟨k, rfl⟩ : ∃ k, d = 7 + k := ⟨d - 7, by omega⟩
   obtain ⟨SD, _, hle⟩ := hlarge k
   exact ⟨SD.toPolyDrawing, q7Bound k, q7Bound_le k, hle⟩

namespace PolyToDrawingAux
noncomputable def ptToP (p : Pt) : P :=
 (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
lemma continuous_ptToP : Continuous ptToP := by
 unfold ptToP
 refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
 refine continuous_pi fun i => ?_
 fin_cases i
 · exact continuous_fst
 · exact continuous_snd
lemma ptToP_inj : Function.Injective ptToP := by
 intro a b h
 have h' : (![a.1, a.2] : Fin 2 → ℝ) = ![b.1, b.2] :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.injective h
 exact Prod.ext (congr_fun h' 0) (congr_fun h' 1)
lemma segCross_inter_subsingleton {a b c d : Pt} (h : SegCross a b c d) :
 (segClosed a b ∩ segClosed c d).Subsingleton := by
 intro p hp q hq
 rcases hp with ⟨⟨s, _, rfl⟩, ⟨u, _, hpu⟩⟩
 rcases hq with ⟨⟨t, _, rfl⟩, ⟨v, _, hqv⟩⟩
 have hp0 : (1 - s) * orient2 c d a + s * orient2 c d b = 0 := by rw [← orient2_segPt_right, ← hpu, orient2_segPt_self]
 have hq0 : (1 - t) * orient2 c d a + t * orient2 c d b = 0 := by rw [← orient2_segPt_right, ← hqv, orient2_segPt_self]
 have hdiff : (s - t) * (orient2 c d b - orient2 c d a) = 0 := by linarith
 have hba : orient2 c d b - orient2 c d a ≠ 0 := by
  intro heq
  have hmul := h.2
  have hba' : orient2 c d b = orient2 c d a := sub_eq_zero.mp heq
  rw [hba'] at hmul
  nlinarith
 have hst : s = t := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hba)
 rw [hst]
def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)
lemma continuous_clamp01 : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
lemma clamp01_of_le_zero {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 := by unfold clamp01; rw [min_eq_right (by linarith), max_eq_left hu]
lemma clamp01_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by unfold clamp01; rw [min_eq_left hu]; norm_num
lemma clamp01_of_mem_Icc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clamp01 u = u := by unfold clamp01; rw [min_eq_right h1, max_eq_right h0]
lemma clamp01_one_sub (u : ℝ) : clamp01 (1 - u) = 1 - clamp01 u := by
 rcases le_total u 0 with h0 | h0
 · rw [clamp01_of_le_zero h0, clamp01_of_one_le (by linarith)]; ring
 · rcases le_total u 1 with h1 | h1
   · rw [clamp01_of_mem_Icc h0 h1, clamp01_of_mem_Icc (by linarith) (by linarith)]
   · rw [clamp01_of_one_le h1, clamp01_of_le_zero (by linarith)]; ring
def polyEvalCoord (f : Pt → ℝ) (L : List Pt) (x : ℝ) : ℝ :=
 if h : 2 ≤ L.length then
  f (L[0]'(by omega)) +
   ∑ k : Fin (L.length - 1),
    clamp01 (x - (k.1 : ℝ)) *
     (f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega)))
 else 0
def polyEval (L : List Pt) (x : ℝ) : Pt :=
 (polyEvalCoord Prod.fst L x, polyEvalCoord Prod.snd L x)
lemma continuous_polyEvalCoord (f : Pt → ℝ) (L : List Pt) : Continuous (polyEvalCoord f L) := by
 unfold polyEvalCoord
 by_cases h : 2 ≤ L.length
 · simp only [h, ↓reduceDIte]
   refine continuous_const.add (continuous_finsetSum _ fun k _ => ?_)
   exact (continuous_clamp01.comp (continuous_id.sub continuous_const)).mul continuous_const
 · simp only [h, ↓reduceDIte]
   exact continuous_const
lemma continuous_polyEval (L : List Pt) : Continuous (polyEval L) :=
 (continuous_polyEvalCoord Prod.fst L).prodMk (continuous_polyEvalCoord Prod.snd L)
lemma fin_sum_eq_single {n : ℕ} (i : ℕ) (hi : i < n) (g : Fin n → ℝ) :
 ∑ k : Fin n, (if k.1 = i then g k else 0) = g ⟨i, hi⟩ := by
 have hrw : ∀ k : Fin n, (if k.1 = i then g k else 0) = (if k = ⟨i, hi⟩ then g ⟨i, hi⟩ else 0) := fun k => by
  by_cases hk : k = ⟨i, hi⟩
  · subst hk; simp
  · have hk' : k.1 ≠ i := fun h => hk (Fin.ext h); simp [hk, hk']
 simp_rw [hrw]; simp
lemma telescope_list (f : Pt → ℝ) (L : List Pt) (hL : 2 ≤ L.length) :
 ∀ (i : ℕ) (hi : i < L.length),
  f (L[0]'(by omega)) +
   ∑ k : Fin (L.length - 1), (if k.1 < i then f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega)) else 0) =
  f (L[i]'hi)
 | 0, _ => by simp
 | i + 1, hi => by
  have hsplit : ∀ k : Fin (L.length - 1),
   (if k.1 < i + 1 then f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega)) else 0) =
   (if k.1 < i then f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega)) else 0) +
   (if k.1 = i then f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega)) else 0) := fun k => by
   by_cases hlt : k.1 < i
   · simp [hlt, show k.1 < i + 1 by omega, show k.1 ≠ i by omega]
   · by_cases heq : k.1 = i
     · simp [heq]
     · simp [hlt, heq, show ¬ k.1 < i + 1 by omega]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [fin_sum_eq_single i (by omega) (fun k => f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega))),
   ← add_assoc, telescope_list f L hL i (by omega)]
  ring
lemma polyEvalCoord_seg (f : Pt → ℝ) (L : List Pt) (i : ℕ) (hi : i + 1 < L.length)
 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
 polyEvalCoord f L ((i : ℝ) + s) = (1 - s) * f (L[i]'(by omega)) + s * f (L[i + 1]'hi) := by
 have hL : 2 ≤ L.length := by omega
 unfold polyEvalCoord; simp only [hL, ↓reduceDIte]
 have hterm : ∀ k : Fin (L.length - 1),
  clamp01 ((i : ℝ) + s - (k.1 : ℝ)) * (f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega))) =
  (if k.1 < i then f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega)) else 0) +
  (if k.1 = i then s * (f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega))) else 0) := fun k => by
  by_cases hlt : k.1 < i
  · have hk : (k.1 : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
    rw [clamp01_of_one_le (by linarith)]; simp [hlt, show k.1 ≠ i by omega]
  · by_cases heq : k.1 = i
    · rw [show (i : ℝ) + s - (k.1 : ℝ) = s by rw [heq]; ring, clamp01_of_mem_Icc hs0 hs1]; simp [heq]
    · have hk : (i : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (show i + 1 ≤ k.1 by omega)
      rw [clamp01_of_le_zero (by linarith)]; simp [hlt, heq]
 simp_rw [hterm, Finset.sum_add_distrib]
 rw [fin_sum_eq_single i (by omega) (fun k => s * (f (L[k.1 + 1]'(by omega)) - f (L[k.1]'(by omega)))),
  ← add_assoc, telescope_list f L hL i (by omega)]
 ring
lemma polyEval_seg (L : List Pt) (i : ℕ) (hi : i + 1 < L.length)
 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
 polyEval L ((i : ℝ) + s) = segPt (L[i]'(by omega)) (L[i + 1]'hi) s := by
 exact Prod.ext
  (polyEvalCoord_seg Prod.fst L i hi hs0 hs1)
  (polyEvalCoord_seg Prod.snd L i hi hs0 hs1)
lemma polyEval_zero (L : List Pt) (hL : 2 ≤ L.length) :
 polyEval L 0 = L[0]'(by omega) := by
 have h := polyEval_seg L 0 (by omega) (s := 0) (by norm_num) (by norm_num)
 simpa [segPt_zero] using h
lemma polyEval_end (L : List Pt) (hL : 2 ≤ L.length) :
 polyEval L ((L.length - 1 : ℕ) : ℝ) = L[L.length - 1]'(by omega) := by
 have h := polyEval_seg L (L.length - 2) (by omega) (s := 1) (by norm_num) (by norm_num)
 have heq1 : ((L.length - 2 : ℕ) : ℝ) + 1 = ((L.length - 1 : ℕ) : ℝ) := by
  have : L.length - 2 + 1 = L.length - 1 := by omega
  exact_mod_cast this
 rw [heq1, segPt_one] at h
 have heq2 : L.length - 2 + 1 = L.length - 1 := by omega
 simpa [heq2] using h
lemma polyEvalCoord_reverse (f : Pt → ℝ) (L : List Pt) (hL : 2 ≤ L.length) (x : ℝ) :
 polyEvalCoord f L.reverse x = polyEvalCoord f L (((L.length - 1 : ℕ) : ℝ) - x) := by
 have hLr : 2 ≤ L.reverse.length := by simpa using hL
 unfold polyEvalCoord
 simp only [hLr, hL, ↓reduceDIte]
 have hlen : L.reverse.length - 1 = L.length - 1 := by simp
 have hsum_cast :
  ∑ k : Fin (L.reverse.length - 1),
   clamp01 (x - (k.1 : ℝ)) *
    (f (L.reverse[k.1 + 1]'(by omega)) - f (L.reverse[k.1]'(by omega))) =
  ∑ k : Fin (L.length - 1),
   clamp01 (x - (k.1 : ℝ)) *
    (f (L.reverse[k.1 + 1]'(by simp; omega)) - f (L.reverse[k.1]'(by simp; omega))) := by
  refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
  intro k
  simp
 rw [hsum_cast]
 have hrev_sum :
  ∑ k : Fin (L.length - 1),
   clamp01 (x - (k.1 : ℝ)) *
    (f (L.reverse[k.1 + 1]'(by simp; omega)) - f (L.reverse[k.1]'(by simp; omega))) =
  ∑ j : Fin (L.length - 1),
   ((f (L[j.1]'(by omega)) - f (L[j.1 + 1]'(by omega))) +
    clamp01 ((((L.length - 1 : ℕ) : ℝ) - x) - (j.1 : ℝ)) *
     (f (L[j.1 + 1]'(by omega)) - f (L[j.1]'(by omega)))) := by
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro k
  set j : Fin (L.length - 1) := Fin.revPerm k
  have hjval : j.1 = L.length - 2 - k.1 := by
   simp [j, Fin.rev]
   omega
  have hk1 : L.length - 1 - (k.1 + 1) = j.1 := by omega
  have hk0 : L.length - 1 - k.1 = j.1 + 1 := by omega
  have hget1 : L.reverse[k.1 + 1]'(by simp; omega) = L[j.1]'(by omega) := by
   rw [List.getElem_reverse]
   congr 1
  have hget0 : L.reverse[k.1]'(by simp; omega) = L[j.1 + 1]'(by omega) := by
   rw [List.getElem_reverse]
   congr 1
  have harg : x - (k.1 : ℝ) = 1 - ((((L.length - 1 : ℕ) : ℝ) - x) - (j.1 : ℝ)) := by
   have hnat : k.1 + j.1 + 1 = L.length - 1 := by omega
   have hreal : (k.1 : ℝ) + (j.1 : ℝ) + 1 = ((L.length - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
   linarith
  rw [hget1, hget0, harg, clamp01_one_sub]
  ring
 rw [hrev_sum, Finset.sum_add_distrib]
 have hhead_rev : L.reverse[0]'(by omega) = L[L.length - 1]'(by omega) := by
  rw [List.getElem_reverse]
  simp
 rw [hhead_rev]
 have htel := telescope_list f L hL (L.length - 1) (by omega)
 have htel' :
  f (L[0]'(by omega)) +
   ∑ j : Fin (L.length - 1),
    (f (L[j.1 + 1]'(by omega)) - f (L[j.1]'(by omega))) =
  f (L[L.length - 1]'(by omega)) := by
  simpa [Fin.isLt] using htel
 have hneg :
  ∑ j : Fin (L.length - 1), (f (L[j.1]'(by omega)) - f (L[j.1 + 1]'(by omega))) =
  -(∑ j : Fin (L.length - 1), (f (L[j.1 + 1]'(by omega)) - f (L[j.1]'(by omega)))) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
 rw [hneg]
 linarith
lemma polyEval_reverse (L : List Pt) (hL : 2 ≤ L.length) (x : ℝ) :
 polyEval L.reverse x = polyEval L (((L.length - 1 : ℕ) : ℝ) - x) :=
 Prod.ext
  (polyEvalCoord_reverse Prod.fst L hL x)
  (polyEvalCoord_reverse Prod.snd L hL x)
lemma exists_seg_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hxn : x ≤ (n : ℝ)) :
 ∃ (i : ℕ), i < n ∧ ∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ x = (i : ℝ) + s := by
 by_cases hEq : x = (n : ℝ)
 · refine ⟨n - 1, by omega, 1, by norm_num, by norm_num, ?_⟩
   rw [hEq]
   have hnat : n - 1 + 1 = n := by omega
   exact_mod_cast hnat.symm
 · have hlt : x < (n : ℝ) := lt_of_le_of_ne hxn hEq
   refine ⟨⌊x⌋₊, (Nat.floor_lt hx0).mpr hlt, x - (⌊x⌋₊ : ℝ), ?_, ?_, ?_⟩
   · exact sub_nonneg.mpr (Nat.floor_le hx0)
   · have := Nat.lt_floor_add_one x
     linarith
   · ring
lemma polyEval_injOn {L : List Pt} (hL : 2 ≤ L.length)
 (hseg_ne : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i] ≠ L[i + 1])
 (hconsec : ∀ (i : ℕ) (hi : i + 2 < L.length),
  SegMeetAt L[i] L[i + 1] L[i + 1] L[i + 2] L[i + 1])
 (hdisj : ∀ (i j : ℕ) (hi : i + 1 < L.length) (hj : j + 1 < L.length),
  i + 1 < j → segClosed L[i] L[i + 1] ∩ segClosed L[j] L[j + 1] = ∅) :
 Set.InjOn (polyEval L) (Set.Icc (0 : ℝ) ((L.length - 1 : ℕ) : ℝ)) := by
 intro x₁ hx₁ x₂ hx₂ heq
 have hn : 1 ≤ L.length - 1 := by omega
 obtain ⟨i₁, _, s₁, hs₁0, hs₁1, rfl⟩ := exists_seg_of_mem_Icc hn hx₁.1 hx₁.2
 obtain ⟨i₂, _, s₂, hs₂0, hs₂1, rfl⟩ := exists_seg_of_mem_Icc hn hx₂.1 hx₂.2
 have hmain :
  ∀ (a b : ℕ) (ha : a + 1 < L.length) (hb : b + 1 < L.length)
   (u v : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → a ≤ b →
   polyEval L ((a : ℝ) + u) = polyEval L ((b : ℝ) + v) →
   (a : ℝ) + u = (b : ℝ) + v := by
  intro a b ha hb u v hu0 hu1 hv0 hv1 hab hpeq
  rw [polyEval_seg L a ha hu0 hu1, polyEval_seg L b hb hv0 hv1] at hpeq
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have huv : u = v := segPt_inj_of_ne (hseg_ne a ha) hpeq
    rw [huv]
  · by_cases hsucc : b = a + 1
    · subst hsucc
      have hp_mem : segPt L[a] L[a + 1] u ∈
       segClosed L[a] L[a + 1] ∩ segClosed L[a + 1] L[a + 2] :=
       ⟨⟨u, ⟨hu0, hu1⟩, rfl⟩, ⟨v, ⟨hv0, hv1⟩, hpeq.symm⟩⟩
      have hp_eq : segPt L[a] L[a + 1] u = L[a + 1] := hconsec a hb hp_mem
      have hu_eq : u = 1 := segPt_inj_of_ne (hseg_ne a ha) (hp_eq.trans (segPt_one _ _).symm)
      have hv_eq : v = 0 :=
       segPt_inj_of_ne (hseg_ne (a + 1) hb) (hpeq.symm.trans (hp_eq.trans (segPt_zero _ _).symm))
      rw [hu_eq, hv_eq]
      push_cast
      ring
    · have hfar : a + 1 < b := by omega
      have hp_mem : segPt L[a] L[a + 1] u ∈
       segClosed L[a] L[a + 1] ∩ segClosed L[b] L[b + 1] :=
       ⟨⟨u, ⟨hu0, hu1⟩, rfl⟩, ⟨v, ⟨hv0, hv1⟩, hpeq.symm⟩⟩
      rw [hdisj a b ha hb hfar] at hp_mem
      exact False.elim hp_mem
 rcases le_total i₁ i₂ with hle | hle
 · exact hmain i₁ i₂ (by omega) (by omega) s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hle heq
 · exact (hmain i₂ i₁ (by omega) (by omega) s₂ s₁ hs₂0 hs₂1 hs₁0 hs₁1 hle heq.symm).symm
lemma finite_and_ncard_le_biUnion_finset {α β : Type*} [DecidableEq α]
 (s : Finset α) (f : α → Set β) (hf : ∀ a ∈ s, (f a).Finite) :
 (⋃ a ∈ s, f a).Finite ∧ (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
  have ih' := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
  have hunion : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by ext x; simp
  rw [hunion, Finset.sum_insert ha]
  refine ⟨(hf a (Finset.mem_insert_self a s)).union ih'.1, ?_⟩
  have := Set.ncard_union_le (f a) (⋃ b ∈ s, f b); omega
lemma finite_and_ncard_le_of_biUnion_subsingleton {α β : Type*} [DecidableEq α]
 (s : Finset α) (f : α → Set β) (hf : ∀ a ∈ s, (f a).Subsingleton) :
 (⋃ a ∈ s, f a).Finite ∧ (⋃ a ∈ s, f a).ncard ≤ s.card := by
 have hU := finite_and_ncard_le_biUnion_finset s f fun a ha => (hf a ha).finite
 have hle : ∑ a ∈ s, (f a).ncard ≤ ∑ _a ∈ s, 1 := Finset.sum_le_sum fun a ha => by
  rcases (hf a ha).eq_empty_or_singleton with h0 | ⟨x, hx⟩
  · simp [h0]
  · simp [hx]
 exact ⟨hU.1, hU.2.trans (hle.trans (by simp))⟩

end PolyToDrawingAux

section PolyDrawingAPI
open PolyToDrawingAux
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma PolyDrawing.pts_zero (PD : PolyDrawing G) (d : G.Dart) :
 (PD.pts d)[0]'(by have := PD.pts_len d; omega) = PD.pos d.fst := by
 have h := PD.pts_head d
 rw [List.head_eq_getElem] at h
 exact h
lemma PolyDrawing.pts_last (PD : PolyDrawing G) (d : G.Dart) :
 (PD.pts d)[(PD.pts d).length - 1]'(by have := PD.pts_len d; omega) = PD.pos d.snd := by
 have h := PD.pts_zero d.symm
 have hsymm := PD.pts_symm d
 have hget : (PD.pts d.symm)[0]'(by have := PD.pts_len d.symm; omega) =
  (PD.pts d)[(PD.pts d).length - 1]'(by have := PD.pts_len d; omega) := by
  simp [hsymm, List.getElem_reverse]
 rw [hget] at h
 exact h
noncomputable def PolyDrawing.dartArc (PD : PolyDrawing G) (d : G.Dart) :
 Path (ptToP (PD.pos d.fst)) (ptToP (PD.pos d.snd)) where
 toFun t := ptToP (polyEval (PD.pts d) (((PD.pts d).length - 1 : ℕ) * (t : ℝ)))
 continuous_toFun :=
  continuous_ptToP.comp
   ((continuous_polyEval (PD.pts d)).comp (continuous_const.mul continuous_subtype_val))
 source' := by simp [polyEval_zero _ (PD.pts_len d), PD.pts_zero d]
 target' := by simp [polyEval_end _ (PD.pts_len d), PD.pts_last d]
noncomputable def PolyDrawing.toDrawing (PD : PolyDrawing G) : Drawing G where
 pos v := ptToP (PD.pos v)
 pos_inj := ptToP_inj.comp PD.pos_inj
 arc d := PD.dartArc d
 arc_inj d := by
  intro t₁ t₂ h
  have hpt : polyEval (PD.pts d) (((PD.pts d).length - 1 : ℕ) * (t₁ : ℝ)) =
   polyEval (PD.pts d) (((PD.pts d).length - 1 : ℕ) * (t₂ : ℝ)) :=
   ptToP_inj h
  have hL := PD.pts_len d
  have hn_pos : (0 : ℝ) < ((PD.pts d).length - 1 : ℕ) := by
   have : 0 < (PD.pts d).length - 1 := by omega
   exact_mod_cast this
  have hx₁ : ((PD.pts d).length - 1 : ℕ) * (t₁ : ℝ) ∈
   Set.Icc (0 : ℝ) ((PD.pts d).length - 1 : ℕ) :=
   ⟨mul_nonneg hn_pos.le t₁.2.1, mul_le_of_le_one_right hn_pos.le t₁.2.2⟩
  have hx₂ : ((PD.pts d).length - 1 : ℕ) * (t₂ : ℝ) ∈
   Set.Icc (0 : ℝ) ((PD.pts d).length - 1 : ℕ) :=
   ⟨mul_nonneg hn_pos.le t₂.2.1, mul_le_of_le_one_right hn_pos.le t₂.2.2⟩
  have hinj := polyEval_injOn hL (PD.seg_ne d) (PD.consec_meet d) (PD.self_disj d) hx₁ hx₂ hpt
  exact Subtype.ext (mul_left_cancel₀ hn_pos.ne' hinj)
 arc_symm d := by
  refine Path.ext (funext fun t => ?_)
  change ptToP (polyEval (PD.pts d.symm) (((PD.pts d.symm).length - 1 : ℕ) * (t : ℝ))) =
   ptToP (polyEval (PD.pts d) (((PD.pts d).length - 1 : ℕ) * ((unitInterval.symm t : unitInterval) : ℝ)))
  congr 1
  rw [PD.pts_symm d]
  have hlen : (PD.pts d).reverse.length = (PD.pts d).length := List.length_reverse
  rw [hlen, polyEval_reverse (PD.pts d) (PD.pts_len d), unitInterval.coe_symm_eq]
  congr 1
  ring
 arc_avoids d t ht := by
  rintro ⟨v, hv⟩
  have hpt : polyEval (PD.pts d) (((PD.pts d).length - 1 : ℕ) * (t : ℝ)) = PD.pos v :=
   (ptToP_inj hv).symm
  have hL := PD.pts_len d
  have hn : 1 ≤ (PD.pts d).length - 1 := by omega
  have hn_pos : (0 : ℝ) < ((PD.pts d).length - 1 : ℕ) := by
   have : 0 < (PD.pts d).length - 1 := by omega
   exact_mod_cast this
  have hx0 : 0 < ((PD.pts d).length - 1 : ℕ) * (t : ℝ) := mul_pos hn_pos ht.1
  have hxn : ((PD.pts d).length - 1 : ℕ) * (t : ℝ) < ((PD.pts d).length - 1 : ℕ) := by simpa using mul_lt_mul_of_pos_left ht.2 hn_pos
  obtain ⟨i, _, s, hs0, hs1, hxeq⟩ := exists_seg_of_mem_Icc hn hx0.le hxn.le
  have hi' : i + 1 < (PD.pts d).length := by omega
  rw [hxeq, polyEval_seg (PD.pts d) i hi' hs0 hs1] at hpt
  have hmem : PD.pos v ∈ segClosed ((PD.pts d)[i]'(by omega)) ((PD.pts d)[i + 1]'hi') :=
   ⟨s, ⟨hs0, hs1⟩, hpt⟩
  have hav := PD.avoids_verts d i hi' v
  by_cases hvf : v = d.fst
  · subst hvf
    by_cases hi0 : 0 < i
    · exact hav.2.1 hi0 hmem
    · have hi_eq : i = 0 := by omega
      subst hi_eq
      have hs_eq : s = 0 :=
       segPt_inj_of_ne (PD.seg_ne d 0 hi')
        (hpt.trans ((PD.pts_zero d).symm.trans (segPt_zero _ _).symm))
      rw [hs_eq] at hxeq
      simp only [CharP.cast_eq_zero, add_zero] at hxeq
      linarith
  · by_cases hvs : v = d.snd
    · subst hvs
      by_cases hil : i + 2 < (PD.pts d).length
      · exact hav.2.2 hil hmem
      · have hi_eq : i = (PD.pts d).length - 2 := by omega
        have hlast_idx : i + 1 = (PD.pts d).length - 1 := by omega
        have hlast : (PD.pts d)[i + 1]'hi' = PD.pos d.snd := by
         have := PD.pts_last d
         simpa [hlast_idx] using this
        have hs_eq : s = 1 :=
         segPt_inj_of_ne (PD.seg_ne d i hi')
          (hpt.trans (hlast.symm.trans (segPt_one _ _).symm))
        rw [hs_eq] at hxeq
        have hsum_eq : (i : ℝ) + 1 = ((PD.pts d).length - 1 : ℕ) := by exact_mod_cast hlast_idx
        linarith
    · exact hav.1 ⟨hvf, hvs⟩ hmem
omit [Fintype V] [DecidableEq V] in
lemma dart_eq_or_symm_of_edge_eq {d d' : G.Dart} (h : d'.edge = d.edge) :
 d' = d ∨ d' = d.symm := by
 rcases d with ⟨⟨u, v⟩, hp⟩; rcases d' with ⟨⟨u', v'⟩, hp'⟩
 rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
lemma PolyDrawing.mem_inner_iff_exists_seg (PD : PolyDrawing G) (d : G.Dart) {q : P}
 (hq : q ∈ PD.toDrawing.inner d.edge) :
 ∃ p : Pt, q = ptToP p ∧ p ∉ Set.range PD.pos ∧
  ∃ i : Fin ((PD.pts d).length - 1),
   p ∈ segClosed ((PD.pts d)[i.1]'(by have := PD.pts_len d; omega))
    ((PD.pts d)[i.1 + 1]'(by have := PD.pts_len d; omega)) := by
 simp only [Drawing.inner, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at hq
 rcases hq with ⟨d', hd', t, ht, rfl⟩
 have hnot : PD.toDrawing.arc d' t ∉ Set.range PD.toDrawing.pos :=
  PD.toDrawing.arc_avoids d' t ht
 have hex_t : ∃ t' : unitInterval, (t' : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
  PD.toDrawing.arc d t' = PD.toDrawing.arc d' t := by
  rcases dart_eq_or_symm_of_edge_eq hd' with rfl | rfl
  · exact ⟨t, ht, rfl⟩
  · refine ⟨unitInterval.symm t, ?_, ?_⟩
    · rw [unitInterval.coe_symm_eq]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [PD.toDrawing.arc_symm d]
      rfl
 rcases hex_t with ⟨t', ht', heq_arc⟩
 rw [← heq_arc] at hnot ⊢
 set x : ℝ := (((PD.pts d).length - 1 : ℕ) : ℝ) * (t' : ℝ)
 set p : Pt := polyEval (PD.pts d) x
 refine ⟨p, rfl, ?_, ?_⟩
 · rintro ⟨v, hv⟩
   exact hnot ⟨v, congrArg ptToP hv⟩
 · have hL := PD.pts_len d
   have hn : 1 ≤ (PD.pts d).length - 1 := by omega
   have hn_pos : (0 : ℝ) < ((PD.pts d).length - 1 : ℕ) := by
    have : 0 < (PD.pts d).length - 1 := by omega
    exact_mod_cast this
   have hx0 : 0 ≤ x := mul_nonneg hn_pos.le ht'.1.le
   have hxn : x ≤ ((PD.pts d).length - 1 : ℕ) := mul_le_of_le_one_right hn_pos.le ht'.2.le
   obtain ⟨i, hi, s, hs0, hs1, hxeq⟩ := exists_seg_of_mem_Icc hn hx0 hxn
   refine ⟨⟨i, hi⟩, s, ⟨hs0, hs1⟩, ?_⟩
   simpa [p, hxeq] using (polyEval_seg (PD.pts d) i (by omega) hs0 hs1).symm
lemma PolyDrawing.inner_inter_finite_and_ncard_le (PD : PolyDrawing G)
 (d₁ d₂ : G.Dart) (hne : d₁.edge ≠ d₂.edge) :
 (PD.toDrawing.inner d₁.edge ∩ PD.toDrawing.inner d₂.edge).Finite ∧
 (PD.toDrawing.inner d₁.edge ∩ PD.toDrawing.inner d₂.edge).ncard ≤
  PD.dartCrossCount d₁ d₂ := by
 classical
 let idx := (Finset.univ : Finset (Fin ((PD.pts d₁).length - 1) × Fin ((PD.pts d₂).length - 1))).filter
  fun ij => SegCross
   ((PD.pts d₁)[ij.1.1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₁)[ij.1.1 + 1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₂)[ij.2.1]'(by have := PD.pts_len d₂; omega))
   ((PD.pts d₂)[ij.2.1 + 1]'(by have := PD.pts_len d₂; omega))
 let piece : Fin ((PD.pts d₁).length - 1) × Fin ((PD.pts d₂).length - 1) → Set P :=
  fun ij => ptToP ''
   (segClosed ((PD.pts d₁)[ij.1.1]'(by have := PD.pts_len d₁; omega))
    ((PD.pts d₁)[ij.1.1 + 1]'(by have := PD.pts_len d₁; omega)) ∩
    segClosed ((PD.pts d₂)[ij.2.1]'(by have := PD.pts_len d₂; omega))
     ((PD.pts d₂)[ij.2.1 + 1]'(by have := PD.pts_len d₂; omega)))
 have hsub : PD.toDrawing.inner d₁.edge ∩ PD.toDrawing.inner d₂.edge ⊆ ⋃ ij ∈ idx, piece ij := by
  intro q ⟨hq₁, hq₂⟩
  obtain ⟨p₁, rfl, hp₁_not, i, hp₁_mem⟩ := PD.mem_inner_iff_exists_seg d₁ hq₁
  obtain ⟨p₂, hp_eq, _, j, hp₂_mem⟩ := PD.mem_inner_iff_exists_seg d₂ hq₂
  have hp12 : p₁ = p₂ := ptToP_inj hp_eq
  subst hp12
  have hinter : p₁ ∈
   segClosed ((PD.pts d₁)[i.1]'(by have := PD.pts_len d₁; omega))
    ((PD.pts d₁)[i.1 + 1]'(by have := PD.pts_len d₁; omega)) ∩
   segClosed ((PD.pts d₂)[j.1]'(by have := PD.pts_len d₂; omega))
    ((PD.pts d₂)[j.1 + 1]'(by have := PD.pts_len d₂; omega)) :=
   ⟨hp₁_mem, hp₂_mem⟩
  have hcross : SegCross
   ((PD.pts d₁)[i.1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₁)[i.1 + 1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₂)[j.1]'(by have := PD.pts_len d₂; omega))
   ((PD.pts d₂)[j.1 + 1]'(by have := PD.pts_len d₂; omega)) := by
   rcases PD.inter_good d₁ d₂ hne i.1 (by have := PD.pts_len d₁; omega)
    j.1 (by have := PD.pts_len d₂; omega) with hpos | hc
   · exact False.elim (hp₁_not (hpos hinter))
   · exact hc
  refine Set.mem_iUnion₂.mpr ⟨(i, j), ?_, ⟨p₁, hinter, rfl⟩⟩
  simp [idx, hcross]
 have hss : ∀ ij ∈ idx, (piece ij).Subsingleton := by
  intro ij hij
  have hc : SegCross
   ((PD.pts d₁)[ij.1.1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₁)[ij.1.1 + 1]'(by have := PD.pts_len d₁; omega))
   ((PD.pts d₂)[ij.2.1]'(by have := PD.pts_len d₂; omega))
   ((PD.pts d₂)[ij.2.1 + 1]'(by have := PD.pts_len d₂; omega)) := (Finset.mem_filter.mp hij).2
  exact (segCross_inter_subsingleton hc).image ptToP
 have hU := finite_and_ncard_le_of_biUnion_subsingleton idx piece hss
 have hcard : idx.card = PD.dartCrossCount d₁ d₂ := by
  unfold PolyDrawing.dartCrossCount
  congr 1
 refine ⟨hU.1.subset hsub, (Set.ncard_le_ncard hsub hU.1).trans (hU.2.trans_eq hcard)⟩
def PolyDrawing.dartCrossings (PD : PolyDrawing G) : Set (G.Dart × G.Dart × P) :=
 {x | x.1.edge ≠ x.2.1.edge ∧
  x.2.2 ∈ PD.toDrawing.inner x.1.edge ∩ PD.toDrawing.inner x.2.1.edge}
lemma PolyDrawing.dartCrossings_finite_and_ncard_le [Fintype G.Dart] (PD : PolyDrawing G) :
 PD.dartCrossings.Finite ∧
 PD.dartCrossings.ncard ≤
  ∑ d₁ : G.Dart, ∑ d₂ : G.Dart,
   if d₁.edge ≠ d₂.edge then PD.dartCrossCount d₁ d₂ else 0 := by
 classical
 let fiber : G.Dart × G.Dart → Set (G.Dart × G.Dart × P) := fun dd =>
  if dd.1.edge ≠ dd.2.edge then
   (fun q => (dd.1, dd.2, q)) ''
    (PD.toDrawing.inner dd.1.edge ∩ PD.toDrawing.inner dd.2.edge)
  else ∅
 have hEq : PD.dartCrossings = ⋃ dd ∈ (Finset.univ : Finset (G.Dart × G.Dart)), fiber dd := by
  ext ⟨d₁, d₂, q⟩
  simp only [PolyDrawing.dartCrossings, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
   exists_true_left, fiber]
  constructor
  · rintro ⟨hne, hq⟩
    refine ⟨(d₁, d₂), ?_⟩
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Set.mem_image]
    exact ⟨q, hq, rfl⟩
  · rintro ⟨⟨d₁', d₂'⟩, h⟩
    split_ifs at h with hne
    · rcases h with ⟨q', hq', hprod⟩
      rcases Prod.mk.inj hprod with ⟨rfl, hprod2⟩
      rcases Prod.mk.inj hprod2 with ⟨rfl, rfl⟩
      exact ⟨hne, hq'⟩
    · exact False.elim h
 have hfin : ∀ dd ∈ (Finset.univ : Finset (G.Dart × G.Dart)), (fiber dd).Finite := by
  intro dd _
  simp only [fiber]
  split_ifs with hne
  · exact (PD.inner_inter_finite_and_ncard_le dd.1 dd.2 hne).1.image _
  · exact Set.finite_empty
 have hU := finite_and_ncard_le_biUnion_finset Finset.univ fiber hfin
 rw [← hEq] at hU
 refine ⟨hU.1, hU.2.trans ?_⟩
 rw [Fintype.sum_prod_type]
 refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
 simp only [fiber]
 split_ifs with hne
 · have hinj : Function.Injective (fun q : P => (d₁, d₂, q)) := fun _ _ h =>
    (Prod.mk.inj (Prod.mk.inj h).2).2
   rw [Set.ncard_image_of_injective _ hinj]
   exact (PD.inner_inter_finite_and_ncard_le d₁ d₂ hne).2
 · simp
lemma PolyDrawing.image_dartCrossings (PD : PolyDrawing G) :
 (fun x : G.Dart × G.Dart × P => (x.1.edge, x.2.1.edge, x.2.2)) '' PD.dartCrossings =
  PD.toDrawing.crossings := by
 ext ⟨e₁, e₂, q⟩
 simp only [Set.mem_image, PolyDrawing.dartCrossings, Set.mem_ofPred_eq, Drawing.crossings]
 constructor
 · rintro ⟨⟨d₁, d₂, q'⟩, ⟨hne, hq⟩, hprod⟩
   rcases Prod.mk.inj hprod with ⟨rfl, hprod2⟩
   rcases Prod.mk.inj hprod2 with ⟨rfl, rfl⟩
   exact ⟨d₁.edge_mem, d₂.edge_mem, hne, hq⟩
 · rintro ⟨he₁, he₂, hne, hq⟩
   obtain ⟨d₁, rfl⟩ : ∃ d₁ : G.Dart, d₁.edge = e₁ := by
    induction e₁ using Sym2.ind with
    | _ u v =>
     exact ⟨⟨(u, v), he₁⟩, rfl⟩
   obtain ⟨d₂, rfl⟩ : ∃ d₂ : G.Dart, d₂.edge = e₂ := by
    induction e₂ using Sym2.ind with
    | _ u v =>
     exact ⟨⟨(u, v), he₂⟩, rfl⟩
   exact ⟨(d₁, d₂, q), ⟨hne, hq⟩, rfl⟩
theorem PolyDrawing.toDrawing_good (PD : PolyDrawing G) : PD.toDrawing.Good := by
 classical
 have hfin := PD.dartCrossings_finite_and_ncard_le.1
 rw [Drawing.Good, ← PD.image_dartCrossings]
 exact hfin.image _
lemma PolyDrawing.dartCrossings_ncard_eq [Fintype G.Dart] (PD : PolyDrawing G) :
 PD.dartCrossings.ncard = PD.toDrawing.crossings.ncard * 4 := by
 classical
 have hSfin : PD.dartCrossings.Finite := PD.dartCrossings_finite_and_ncard_le.1
 have hCfin : PD.toDrawing.crossings.Finite := PD.toDrawing_good
 let π : G.Dart × G.Dart × P → Sym2 V × Sym2 V × P := fun x => (x.1.edge, x.2.1.edge, x.2.2)
 rw [Set.ncard_eq_toFinset_card _ hSfin, Set.ncard_eq_toFinset_card _ hCfin]
 have hmaps : ∀ x ∈ hSfin.toFinset, π x ∈ hCfin.toFinset := by
  intro x hx
  rw [Set.Finite.mem_toFinset] at hx ⊢
  rw [← PD.image_dartCrossings]
  exact ⟨x, hx, rfl⟩
 rw [Finset.card_eq_sum_card_fiberwise hmaps]
 have hfiber : ∀ c ∈ hCfin.toFinset, (hSfin.toFinset.filter (fun x => π x = c)).card = 4 := by
  rintro ⟨e₁, e₂, q⟩ hc
  rw [Set.Finite.mem_toFinset] at hc
  rcases hc with ⟨he₁, he₂, hne, hq⟩
  obtain ⟨d₁, rfl⟩ : ∃ d₁ : G.Dart, d₁.edge = e₁ := by
   induction e₁ using Sym2.ind with
   | _ u v => exact ⟨⟨(u, v), he₁⟩, rfl⟩
  obtain ⟨d₂, rfl⟩ : ∃ d₂ : G.Dart, d₂.edge = e₂ := by
   induction e₂ using Sym2.ind with
   | _ u v => exact ⟨⟨(u, v), he₂⟩, rfl⟩
  have hd₁_ne : d₁ ≠ d₁.symm := fun h =>
   G.ne_of_adj d₁.adj (congrArg (fun d : G.Dart => d.toProd.1) h)
  have hd₂_ne : d₂ ≠ d₂.symm := fun h =>
   G.ne_of_adj d₂.adj (congrArg (fun d : G.Dart => d.toProd.1) h)
  let fset : Finset (G.Dart × G.Dart × P) :=
   ({d₁, d₁.symm} : Finset G.Dart) ×ˢ (({d₂, d₂.symm} : Finset G.Dart) ×ˢ ({q} : Finset P))
  have heq_fin : hSfin.toFinset.filter (fun x => π x = (d₁.edge, d₂.edge, q)) = fset := by
   ext ⟨a₁, a₂, p⟩
   simp only [Finset.mem_filter, Set.Finite.mem_toFinset, PolyDrawing.dartCrossings,
    Set.mem_ofPred_eq, fset, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, π]
   constructor
   · rintro ⟨_, hπ⟩
     rcases Prod.mk.inj hπ with ⟨h1, h23⟩
     rcases Prod.mk.inj h23 with ⟨h2, rfl⟩
     exact ⟨dart_eq_or_symm_of_edge_eq h1, dart_eq_or_symm_of_edge_eq h2, rfl⟩
   · rintro ⟨ha₁, ha₂, rfl⟩
     have h1 : a₁.edge = d₁.edge := by
      rcases ha₁ with rfl | rfl
      · rfl
      · exact SimpleGraph.Dart.edge_symm d₁
     have h2 : a₂.edge = d₂.edge := by
      rcases ha₂ with rfl | rfl
      · rfl
      · exact SimpleGraph.Dart.edge_symm d₂
     exact ⟨⟨by rw [h1, h2]; exact hne, by rw [h1, h2]; exact hq⟩, by rw [h1, h2]⟩
  rw [heq_fin]
  dsimp only [fset]
  rw [Finset.card_product, Finset.card_product, Finset.card_pair hd₁_ne,
   Finset.card_pair hd₂_ne, Finset.card_singleton]
 rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
open Classical in
theorem PolyDrawing.cr_le (PD : PolyDrawing G) (B : ℕ)
 (hB : PD.totalDartCross ≤ 8 * B) : cr G ≤ B := by
 have h4 : PD.toDrawing.crossings.ncard * 4 ≤ 8 * B := by
  rw [← PD.dartCrossings_ncard_eq]
  refine PD.dartCrossings_finite_and_ncard_le.2.trans ?_
  unfold PolyDrawing.totalDartCross at hB
  exact hB
 have hmem : PD.toDrawing.crossings.ncard / 2 ∈
  {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2} :=
  ⟨PD.toDrawing, PD.toDrawing_good, rfl⟩
 exact (Nat.sInf_le hmem).trans (by omega)

end PolyDrawingAPI

end HypercubeDoubling

namespace HypercubeQ7Cert
open Set OMA.S_opg_the_crossing_number_of_the_hypercube HypercubeDoubling
def q7VX : List ℕ := [421892,773385,1652118,1300625]
def q7VY : List ℕ := [2689028,2618729,2478131,2548430,2161787,2232086,2372684,2302385,1529098,1599397,1739995,1669696,2056339,1986040,1845442,1915741,105548,175847,316445,246146,632789,562490,421892,492191,1265478,1195179,1054581,1124880,738237,808536,949134,878835]
def q7Verts : List (ℕ × ℕ) := q7VX.flatMap fun x => q7VY.map fun y => (x, y)
def q7Sigma : List Bool :=
 (List.range 128).map fun i =>
  Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mod i 2) (Nat.mod (Nat.div i 2) 2))
   (Nat.mod (Nat.div i 4) 2)) (Nat.mod (Nat.div i 8) 2)) (Nat.mod (Nat.div i 16) 2)) 2) 0
def canonicalQ7EdgePairs : List (ℕ × ℕ) :=
 (List.range 128).flatMap fun u =>
  ([1, 2, 4, 8, 16, 32, 64]).filterMap fun b =>
   if Nat.beq (Nat.mod (Nat.div u b) 2) 0 then some (u, Nat.add u b) else none
def scanSum : ℕ → List ℕ → List ℕ
 | _, [] => []
 | a, d :: ds => let v := Nat.add a d; v :: scanSum v ds
inductive NatTree where
 | leaf (v : ℕ)
 | node (sz : ℕ) (l r : NatTree)
def NatTree.get : NatTree → ℕ → ℕ
 | .leaf v, _ => v
 | .node sz l r, i => if Nat.ble (Nat.add i 1) sz then l.get i else r.get (Nat.sub i sz)
def mkNatTree : ℕ → List ℕ → NatTree
 | 0, xs => .leaf (xs.headD 0)
 | k + 1, xs =>
  let n := Nat.div xs.length 2
  if Nat.beq n 0 then .leaf (xs.headD 0)
  else .node n (mkNatTree k (xs.take n)) (mkNatTree k (xs.drop n))
def q7EX : List ℕ := scanSum 0 [
 100,8788,8786,8788,17575,8787,8787,8788,17574,8788,8787,8787,17575,8788,8786,8788,17574,8788,8787,8788,17574,8788,
 8787,8787,17575,8788,8786,8788,8788,8784,1,1,8788,8787,8788,26362,8787,17573,1,1,1,33648,1250,244,1,1,1,253,2384,1,
 1,1,1,876,5274,8786,8787,1,2,8785,8788,1,8786,8787,8788,8787,70298,17575,17575,17575,70298,1,1,8785,8788,8787,8787,
 8788,8785,1,1,1,1,8786,8786,5274,876,1,1,1,1,2384,253,1,1,1,1,243,1250,33649,17575,1,1,1,8784,43937,8788,8786,8788,
 263620,8788,8787,8787,43937,8784,1,2,1,17574,33649,1250,243,1,1,1,1,1,252,2384,1,1,1,877,5274,8786,8785,1,2,1,1,
 8785,8788,8788,8786,8788,8784,1,1,70299,17575,17576,17574,70299,8786,8788,8787,8787,1,1,1,2,8784,8784,1,1,2,8786,
 8786,5274,874,2,2,1,1,2384,253,1,1,1,1,243,1250,33647,1,1,1,1,17574,8786,26363,8787,8787,8786,2,1,8785,8788,8788,
 8787,8788,17574,8788,8786,8788,17575,8787,8787,8788,17574,8788,8787,8787,17575,8788,8786,8788,17575,8787,8787,8788,
 17574,8788,8787,8787
]
def q7EY : List ℕ := scanSum 0 [
 100,8787,8788,8787,17575,8786,8788,8787,1,2,4391,4394,4394,4394,17573,1,35149,35150,17572,2,1,17574,35148,2,1,2499,
 23862,8787,8787,23863,20072,2,4394,13180,17575,17576,13178,1,1,4394,20073,1,2,23858,1,1,1,1,8786,17575,15072,2,1,
 2499,17575,17575,17575,1,1,17572,17574,17576,35149,17574,4394,13181,35150,13180,4394,17575,35149,17575,17575,17573,
 1,1,17574,17575,17575,2498,3,15073,17575,8785,2,1,1,23859,1,1,20074,4392,4,13178,17576,17574,13181,4392,2,20074,
 23862,8788,8787,23862,2500,1,35149,17575,1,17573,35150,35149,17574,4394,4394,4394,4391,2,8788,8787,8787,17574,8788,
 8788,8787,52724,8787,8788,8787,17575,8786,8788,8786,2,4393,4394,4394,4394,17574,35149,35150,17574,1,17574,35149,1,
 2500,23862,8787,8787,23863,20072,2,4394,13180,17575,17576,13178,1,1,4394,20072,2,2,23859,1,1,1,8786,17575,15072,1,
 2501,17575,17575,17572,1,2,17574,17575,17575,35149,17575,4393,13181,35150,13180,4394,17575,35149,17575,17575,17573,
 1,2,17573,17575,17575,2500,1,1,15072,17575,8785,1,1,1,23860,2,2,20072,4392,1,1,1,13179,17576,17574,13181,4394,2,
 20072,23863,8787,8787,1,23861,2498,2,2,35148,17574,1,2,17572,35150,35149,2,17572,4394,4394,4394,4393,1,1,8786,8787,
 8787,17575,8787,8788,8787
]
def q7EdgeFlat : List ℕ := [
 1,10819,1,10562,2,9056,9008,4,13594,7042,6941,13493,6,14098,14105,1757,1518,13866,13873,0,8,15865,15871,16879,17639,
 37547,38299,39307,39301,1,12074,2,9304,9265,2,7290,7196,6,14602,14610,1506,1265,14369,14377,0,8,16116,16122,16878,
 17638,37546,38298,39054,39048,1,10807,2,14079,14070,6,13827,13825,8281,8218,13762,13760,9,13575,10047,10070,2006,
 1772,9583,9346,10110,13387,0,12,11309,12824,16618,16622,16874,17636,37544,38294,38546,38542,43316,44825,6,11314,
 12822,14582,14325,12300,11286,2,8040,7957,6,15106,15115,1255,1012,14872,14881,0,8,16367,16373,16877,17637,37545,
 38297,38801,38795,1,10773,1,10527,2,14047,14042,4,13543,3715,3591,13419,0,6,15307,17071,17321,37733,37987,39751,1,
 12039,2,14550,14547,2,3215,3083,0,2,15566,40009,1,10786,4,13566,10038,9988,13516,6,13821,13823,2483,2303,13643,
 13646,4,11547,12302,21878,23391,8,15330,15335,17099,17352,37764,38015,39779,39774,2,15055,15050,2,2717,2573,0,2,
 15321,39765,1,10723,1,10475,2,8958,9001,6,13997,13991,6431,6418,13978,13972,0,8,15758,15753,16761,17513,37421,38181,
 39189,39194,1,11987,2,9213,9249,6,14501,14494,6682,6671,14483,14476,0,8,16011,16006,16762,17514,37422,38182,38938,
 38943,1,10732,2,14012,14020,9,13508,9980,9961,6181,6165,9944,9429,9421,13454,0,12,11238,12747,16517,16513,16765,
 17516,37424,38185,38437,38441,43239,44754,6,11234,12749,14517,14270,13016,11007,6,15005,14997,6933,6924,14988,14980,
 0,8,16264,16259,16763,17515,37423,38183,38687,38692,1,10764,1,10506,4,13538,4466,4352,13424,0,6,15302,17066,17320,
 37732,37982,39746,1,12018,2,4966,4860,0,2,15295,40495,1,10752,6,13768,13764,5700,5637,13701,13698,4,11753,12515,
 22343,24355,8,15280,15276,17040,17291,37703,37956,39720,39724,2,5464,5370,0,2,15289,39733,1,10600,1,10353,2,8835,
 8882,4,13369,6817,6916,13468,0,8,15634,15628,16636,17388,37296,38056,39064,39070,1,11865,2,9091,9128,2,7073,7165,0,
 8,15887,15881,16637,17389,37297,38057,38813,38819,1,10611,2,13891,13899,6,13639,13641,8097,8159,13703,13706,0,12,
 11117,12626,16393,16388,16640,17391,37299,38060,38312,38317,43118,44633,6,11113,12628,14396,14653,12141,11139,2,
 7332,7665,0,8,16140,16134,16638,17390,37298,38058,38562,38568,1,10645,1,10387,2,13923,13928,0,6,15183,16947,17201,
 37613,37863,39627,1,11899,2,14428,14431,0,2,15430,40126,1,10632,4,13395,9867,9918,13446,4,11130,12143,21967,24232,8,
 15159,15155,16919,17170,37582,37835,39599,39603,2,14931,14936,0,2,15169,39613,1,10694,1,10438,2,8931,8889,0,8,15739,
 15744,16752,17512,37420,38172,39180,39175,1,11950,2,9179,9146,0,8,15990,15995,16751,17511,37419,38171,38927,38922,1,
 10685,2,13958,13950,0,12,11187,12702,16492,16497,16749,17509,37417,38169,38421,38416,43194,44703,6,11191,12700,
 14460,14707,12180,11419,0,8,16241,16246,16750,17510,37418,38170,38674,38669,1,10654,1,10408,0,6,15188,16952,17202,
 37614,37868,39632,1,11920,0,2,15445,39385,1,10666,4,10923,13187,22514,23777,8,15210,15213,16977,17230,37642,37893,
 39657,39654,0,2,15201,39645,1,24679,1,24926,2,26444,26396,4,21658,27454,27353,21557,10,19141,19147,17635,16883,251,
 0,16632,17392,18904,18910,4,21154,21161,34013,34006,1,23162,2,25433,26148,2,27198,27104,10,18888,18894,17634,16882,
 502,253,16633,17393,18653,18659,4,20400,20406,34770,34764,1,24667,2,21135,21126,6,21387,21385,26677,26614,21322,
 21320,14,23909,22400,18130,18134,17630,16880,1004,759,16635,17396,18153,17654,22454,23717,6,21639,25167,25190,29978,
 29955,33483,6,23914,22398,20378,19867,22885,23636,2,26940,26857,10,18635,18641,17633,16881,753,506,16634,17394,
 18402,18408,4,19643,19651,35527,35519,1,24633,1,24891,2,21103,21098,8,19339,17323,17069,3965,3845,16949,17199,19215,
 2,21355,33703,1,23127,2,20346,20343,4,19342,3466,3336,19212,0,1,24646,4,21630,25158,25108,21580,10,19362,19367,
 17351,17100,2232,2050,16918,17171,19187,19191,4,21378,21383,33731,33726,2,19591,19586,4,19348,2968,2826,19206,0,1,
 24583,1,24839,2,26346,26389,10,19034,19029,17517,16757,8693,8692,16756,17508,19020,19015,4,21050,21047,33899,33902,
 1,23075,2,25593,25377,10,18783,18778,17518,16758,8442,8439,16755,17507,18767,18762,4,20295,20290,34654,34659,1,
 24592,2,21068,21076,14,23838,22323,18029,18025,17521,16760,7940,7933,16753,17505,18009,18004,22278,23787,6,21572,
 25100,25081,29869,29888,33416,6,23834,22325,20313,20821,22846,23354,10,18532,18527,17519,16759,8191,8186,16754,
 17506,18514,18509,4,19540,19533,35409,35416,1,24624,1,24870,8,19334,17318,17068,4216,4098,16950,17204,19220,2,21350,
 33698,1,23106,4,19331,4715,4607,19223,0,1,24612,10,19312,19308,17292,17039,5951,5890,16978,17229,19245,19242,4,
 21328,21324,33672,33676,4,19325,5213,5117,19229,0,1,24460,1,24717,2,26223,26270,4,21433,27229,27328,21532,4,20929,
 20922,33774,33781,1,22953,2,25722,25509,2,26981,27073,4,20171,20165,34529,34535,1,24471,2,20947,20955,6,21199,21201,
 26493,26555,21263,21266,6,21451,24979,24956,29744,29767,33295,6,23713,22204,20192,20449,22726,24244,2,26735,26816,4,
 19416,19408,35284,35292,1,24505,1,24751,2,20979,20984,2,21231,33579,1,22987,2,20224,20227,0,1,24492,4,21459,24987,
 25038,21510,4,21207,21203,33551,33555,2,19467,19472,0,1,24554,1,24802,2,26319,26277,4,21031,21034,33886,33883,1,
 23038,2,25560,25275,4,20274,20279,34643,34638,1,24545,2,21014,21006,6,21518,25046,25065,29853,29834,33362,6,23791,
 22276,20256,20000,22262,24020,4,19517,19524,35400,35393,1,24514,1,24772,2,21236,33584,1,23008,0,1,24526,4,21258,
 21261,33609,33606,0,1,45595,1,45842,2,47612,47564,4,42574,49630,49529,42473,6,42070,42077,54929,54690,41838,41845,0,
 1,44078,2,47356,47317,2,49374,49280,6,41566,41574,55182,54941,41333,41341,0,1,45583,2,42051,42042,6,42303,42301,
 48349,48286,42238,42236,9,42555,46084,47099,46864,54674,54440,46376,46399,42367,0,6,44830,43314,41546,41794,43799,
 44551,2,48613,49032,6,40810,40819,55435,55192,40576,40585,0,1,45549,1,45807,2,42019,42014,4,42523,52855,52731,42399,
 0,1,44043,2,41514,41511,2,53363,53231,0,1,45562,4,42546,46578,46528,42496,6,42297,42299,54143,53963,42119,42122,4,
 45064,43298,32712,31457,2,40759,40754,2,53873,53729,0,1,45499,1,45755,2,47514,47557,6,41969,41963,50027,50014,41950,
 41944,0,1,43991,2,47265,47301,6,41465,41458,49774,49763,41447,41440,0,1,45508,2,41984,41992,9,42488,46267,47016,
 45996,50281,50265,46485,46466,42434,0,6,44750,43241,41481,41235,42752,44271,6,40709,40701,49521,49512,40692,40684,0,
 1,45540,1,45786,4,42518,52094,51980,42404,0,1,44022,2,51586,51480,0,1,45528,6,42244,42240,50808,50745,42177,42174,4,
 44766,43510,32926,31914,2,51076,50982,0,1,45376,1,45633,2,47391,47438,4,42349,49405,49504,42448,0,1,43869,2,47143,
 47180,2,49157,49249,0,1,45387,2,41863,41871,6,42115,42117,48165,48227,42179,42182,0,6,44629,43120,41360,40860,43641,
 44150,2,48659,48740,0,1,45421,1,45667,2,41895,41900,0,1,43903,2,41392,41395,0,1,45408,4,42375,46407,46458,42426,4,
 44142,43640,33058,31037,2,40635,40640,0,1,45470,1,45718,2,47487,47445,0,1,43954,2,47231,47198,0,1,45461,2,41930,
 41922,0,6,44707,43192,41424,41420,42925,44180,0,1,45430,1,45688,0,1,43924,0,1,45442,4,45196,43427,32341,30833,0,1,
 30475,1,30218,2,28712,28664,4,33502,27706,27605,33401,10,36025,36031,37543,38303,56447,56196,38052,37300,35788,
 35794,1,32234,2,29463,29172,2,27954,27860,10,36276,36282,37542,38302,56194,55945,38053,37301,36041,36047,1,30463,2,
 33987,33978,6,33735,33733,28441,28378,33670,33668,14,31217,33237,37029,36783,37538,38300,55688,55443,38055,37304,
 37052,37057,32786,31025,6,31222,32982,34742,34988,32966,31700,2,28200,28117,10,36527,36533,37541,38301,55941,55694,
 38054,37302,36294,36300,1,30429,1,30183,2,33955,33950,8,35719,37735,37985,52601,52481,37865,37611,35595,1,32199,2,
 34710,34707,4,35722,53110,52980,35592,1,30442,4,33474,29946,29896,33424,10,35742,35747,37763,38016,54396,54214,
 37834,37583,35567,35571,2,35467,35462,4,35728,53620,53478,35586,1,30379,1,30131,2,28614,28657,10,35918,35913,37425,
 38177,47753,47752,38176,37416,35904,35899,1,32147,2,28870,28904,10,36171,36166,37426,38178,48006,48003,38175,37415,
 36155,36150,1,30388,2,33920,33928,14,31146,32907,37181,37177,37429,38180,48764,48757,38173,37413,37161,37156,32862,
 31095,6,31142,32909,34677,34179,32925,31418,10,36424,36419,37427,38179,48259,48254,38174,37414,36406,36401,1,30420,
 1,30162,8,35714,37730,37984,52348,52230,37866,37616,35600,1,32178,4,35711,51839,51731,35603,1,30408,10,35692,35688,
 37704,37955,50555,50494,37894,37641,35625,35622,4,35705,51329,51233,35609,1,30256,1,30009,2,28491,28538,4,33277,
 27481,27580,33376,1,32025,2,28748,28784,2,27737,27829,1,30267,2,33799,33807,6,33547,33549,28257,28319,33611,33614,6,
 31021,32788,34556,34310,32552,31047,2,27995,28076,1,30301,1,30043,2,33831,33836,1,32059,2,34588,34591,1,30288,4,
 33303,29775,29826,33354,2,35343,35348,1,30350,1,30094,2,28587,28545,1,32110,2,29591,29559,1,30341,2,33866,33858,6,
 31099,32860,34620,35119,32846,30572,1,30310,1,30064,1,32080,1,30322
]
def decodeMid (tx ty : NatTree) : ℕ → List ℕ → List (ℕ × ℕ) × List ℕ
 | 0, rest => ([], rest)
 | k + 1, p :: rest =>
  let r := decodeMid tx ty k rest
  ((tx.get (Nat.div p 252), ty.get (Nat.mod p 252)) :: r.1, r.2)
 | _ + 1, [] => ([], [])
def decodeEdgesAux (tx ty vx vy : NatTree) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ × List (ℕ × ℕ))
 | [], _ => []
 | (u, v) :: ps, k :: rest =>
  let r := decodeMid tx ty k rest
  let pu := (vx.get (Nat.div u 32), vy.get (Nat.mod u 32))
  let pv := (vx.get (Nat.div v 32), vy.get (Nat.mod v 32))
  (u, v, pu :: r.1 ++ [pv]) :: decodeEdgesAux tx ty vx vy ps r.2
 | _, [] => []
def q7Edges : List (ℕ × ℕ × List (ℕ × ℕ)) :=
 decodeEdgesAux (mkNatTree 9 q7EX) (mkNatTree 9 q7EY) (mkNatTree 3 q7VX) (mkNatTree 6 q7VY)
  canonicalQ7EdgePairs q7EdgeFlat
def vToNat (v : Fin 7 → Bool) : ℕ :=
 (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) +
 (if v 3 then 8 else 0) + (if v 4 then 16 else 0) + (if v 5 then 32 else 0) +
 (if v 6 then 64 else 0)
def natToV (n : ℕ) : Fin 7 → Bool :=
 fun i => (n / 2 ^ i.1) % 2 == 1
lemma vToNat_eq_sum (v : Fin 7 → Bool) :
 vToNat v = ∑ i : Fin 7, if v i then 2 ^ i.1 else 0 := by
 simp [vToNat, Fin.sum_univ_succ]; ring
lemma vToNat_lt (v : Fin 7 → Bool) : vToNat v < 128 := by
 have h : ∀ (b : Bool) (k : ℕ), (if b then k else 0) ≤ k := fun b k => by cases b <;> simp
 have h0 := h (v 0) 1; have h1 := h (v 1) 2; have h2 := h (v 2) 4; have h3 := h (v 3) 8
 have h4 := h (v 4) 16; have h5 := h (v 5) 32; have h6 := h (v 6) 64
 unfold vToNat; omega
lemma vToNat_bit (v : Fin 7 → Bool) (i : Fin 7) :
 (vToNat v / 2 ^ i.1) % 2 = if v i then 1 else 0 := by
 have he : ∀ (b : Bool) (k : ℕ), (if b then k else 0) = k * (if b then 1 else 0) :=
  fun b k => by cases b <;> simp
 have hb : ∀ j : Fin 7, (if v j then 1 else 0) ≤ 1 := fun j => by cases v j <;> simp
 have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
 have b4 := hb 4; have b5 := hb 5; have b6 := hb 6
 unfold vToNat
 rw [he (v 1) 2, he (v 2) 4, he (v 3) 8, he (v 4) 16, he (v 5) 32, he (v 6) 64]
 fin_cases i <;> dsimp <;> omega
lemma natToV_vToNat (v : Fin 7 → Bool) : natToV (vToNat v) = v := by funext i; unfold natToV; rw [vToNat_bit]; cases v i <;> rfl
lemma vToNat_natToV {n : ℕ} (hn : n < 128) : vToNat (natToV n) = n := by
 have hbit : ∀ k m : ℕ, (if (m % 2 == 1) = true then k else 0) = k * (m % 2) := fun k m => by
  by_cases hm : m % 2 = 1
  · simp [hm]
  · have h0 : m % 2 = 0 := by omega
    simp [h0]
 unfold vToNat natToV; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
 simp only [show ((3 : Fin 7) : ℕ) = 3 from rfl, show ((4 : Fin 7) : ℕ) = 4 from rfl,
  show ((5 : Fin 7) : ℕ) = 5 from rfl, show ((6 : Fin 7) : ℕ) = 6 from rfl, hbit]
 omega
lemma vToNat_inj : Function.Injective vToNat := fun u v h => by
 have := congrArg natToV h; rwa [natToV_vToNat, natToV_vToNat] at this
def isQ7Edge (a b : ℕ) : Prop :=
 a < 128 ∧ b < 128 ∧ ∃ k : Fin 7, (a / 2 ^ k.1) % 2 = 0 ∧ b = a + 2 ^ k.1
lemma isQ7Edge_lt {a b : ℕ} (h : isQ7Edge a b) : a < b := by
 rcases h with ⟨_, _, k, _, rfl⟩
 have : 0 < 2 ^ k.1 := by positivity
 omega
lemma adj_iff_isQ7Edge (u v : Fin 7 → Bool) :
 (hypercube 7).Adj u v ↔ isQ7Edge (vToNat u) (vToNat v) ∨ isQ7Edge (vToNat v) (vToNat u) := by
 have hrel : (hypercube 7).Adj u v ↔
  u ≠ v ∧ (Finset.univ.filter fun i : Fin 7 => u i ≠ v i).card = 1 := by
  simp only [hypercube, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨hne, h⟩ => ⟨hne, h.elim id fun h2 => by convert h2 using 2; ext i; simp [ne_comm]⟩,
   fun ⟨hne, h1⟩ => ⟨hne, Or.inl h1⟩⟩
 rw [hrel]
 constructor
 · rintro ⟨_, hcard⟩
   obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
   have hdiff : ∀ i : Fin 7, u i ≠ v i ↔ i = k := fun i => by simpa using Finset.ext_iff.mp hk i
   have hneq_k : u k ≠ v k := (hdiff k).mpr rfl
   have heq_other : ∀ i : Fin 7, i ≠ k → u i = v i := fun i hi => by
    by_contra hne; exact hi ((hdiff i).mp hne)
   have hadd : ∀ (a b : Fin 7 → Bool), a k = false → b k = true →
    (∀ i : Fin 7, i ≠ k → a i = b i) → isQ7Edge (vToNat a) (vToNat b) := by
    intro a b hak hbk hoth
    refine ⟨vToNat_lt a, vToNat_lt b, k, by rw [vToNat_bit, hak]; rfl, ?_⟩
    rw [vToNat_eq_sum, vToNat_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
     ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hak, hbk]
    have hrest : (∑ x ∈ Finset.univ.erase k, if b x then 2 ^ x.1 else 0) =
     ∑ x ∈ Finset.univ.erase k, if a x then 2 ^ x.1 else 0 :=
     Finset.sum_congr rfl fun x hx => by rw [hoth x (Finset.mem_erase.mp hx).1]
    rw [hrest]; simp [add_comm]
   cases huk : u k
   · exact Or.inl (hadd u v huk (by cases h : v k <;> simp_all) heq_other)
   · exact Or.inr (hadd v u (by cases h : v k <;> simp_all) huk fun i hi => (heq_other i hi).symm)
 · have hback : ∀ a b : Fin 7 → Bool, isQ7Edge (vToNat a) (vToNat b) →
    a ≠ b ∧ (Finset.univ.filter fun i : Fin 7 => a i ≠ b i).card = 1 := by
    rintro a b ⟨_, _, k, hbit, hsum⟩
    have hne : a ≠ b := by
     intro h; subst h
     have : 0 < 2 ^ k.1 := by positivity
     omega
    refine ⟨hne, ?_⟩
    have hfilt : (Finset.univ.filter fun i : Fin 7 => a i ≠ b i) = {k} := by
     ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
     rw [← natToV_vToNat a, ← natToV_vToNat b, hsum]; unfold natToV
     fin_cases k <;> fin_cases i <;> simp at hbit ⊢ <;> omega
    rw [hfilt, Finset.card_singleton]
   rintro (h | h)
   · exact hback u v h
   · obtain ⟨hne, hcard⟩ := hback v u h
     exact ⟨hne.symm, by convert hcard using 2; ext i; simp [ne_comm]⟩
lemma nat_beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := Eq.to_iff Nat.beq_eq
lemma nat_ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := Eq.to_iff Nat.ble_eq
lemma mem_pow7_iff (b : ℕ) : b ∈ ([1, 2, 4, 8, 16, 32, 64] : List ℕ) ↔ ∃ k : Fin 7, b = 2 ^ k.1 := by
 constructor
 · intro hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
   rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact ⟨0, rfl⟩
   · exact ⟨1, rfl⟩
   · exact ⟨2, rfl⟩
   · exact ⟨3, rfl⟩
   · exact ⟨4, rfl⟩
   · exact ⟨5, rfl⟩
   · exact ⟨6, rfl⟩
 · rintro ⟨k, rfl⟩; fin_cases k <;> simp
lemma mem_canonicalQ7EdgePairs_iff (a b : ℕ) :
 (a, b) ∈ canonicalQ7EdgePairs ↔ isQ7Edge a b := by
 unfold canonicalQ7EdgePairs isQ7Edge
 simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
 constructor
 · rintro ⟨u, hu, step, hstep, hcond⟩
   split_ifs at hcond with hbit
   · injection hcond with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
     obtain ⟨k, rfl⟩ := (mem_pow7_iff step).mp hstep
     have hmod : (u / 2 ^ k.1) % 2 = 0 := (nat_beq_iff _ _).mp hbit
     have hlt : u + 2 ^ k.1 < 128 := by fin_cases k <;> simp at hmod ⊢ <;> omega
     exact ⟨hu, hlt, k, hmod, by simp [Nat.add_eq]⟩
 · rintro ⟨ha, _, k, hmod, rfl⟩
   refine ⟨a, ha, 2 ^ k.1, (mem_pow7_iff _).mpr ⟨k, rfl⟩, ?_⟩
   have hbit : Nat.beq (Nat.mod (Nat.div a (2 ^ k.1)) 2) 0 = true := (nat_beq_iff _ _).mpr hmod
   simp [hbit]
lemma canonicalQ7EdgePairs_nodup : canonicalQ7EdgePairs.Nodup := by
 unfold canonicalQ7EdgePairs; rw [List.nodup_flatMap]
 refine ⟨fun u _ => List.Nodup.filterMap (fun b1 b2 p hp1 hp2 => ?_)
  (by decide : ([1, 2, 4, 8, 16, 32, 64] : List ℕ).Nodup),
  List.Pairwise.imp (fun {u1 u2} hne p hp1 hp2 => ?_) List.nodup_range⟩
 · split_ifs at hp1 hp2
   · injection hp1 with e1; injection hp2 with e2
     have h2 := congrArg Prod.snd (e1.trans e2.symm); simp only [Nat.add_eq] at h2; omega
   · simp at hp2
   · simp at hp1
   · simp at hp1
 · simp only [List.mem_filterMap] at hp1 hp2
   rcases hp1 with ⟨b1, _, h1⟩; rcases hp2 with ⟨b2, _, h2⟩
   split_ifs at h1 h2
   · injection h1 with e1; injection h2 with e2
     exact hne (congrArg Prod.fst (e1.trans e2.symm))
def nbrs (u : ℕ) : List ℕ :=
 [1, 2, 4, 8, 16, 32, 64].map fun b =>
  if Nat.beq (Nat.mod (Nat.div u b) 2) 0 then Nat.add u b else Nat.sub u b
lemma nbrs_nodup (u : ℕ) : (nbrs u).Nodup := by
 unfold nbrs
 rw [List.nodup_map_iff_inj_on (by decide : ([1, 2, 4, 8, 16, 32, 64] : List ℕ).Nodup)]
 intro b1 hb1 b2 hb2 heq
 obtain ⟨k1, rfl⟩ := (mem_pow7_iff b1).mp hb1
 obtain ⟨k2, rfl⟩ := (mem_pow7_iff b2).mp hb2
 have hge : ∀ k : Fin 7, Nat.beq (Nat.mod (Nat.div u (2 ^ k.1)) 2) 0 ≠ true → 2 ^ k.1 ≤ u := by
  intro k hc
  have hne : (u / 2 ^ k.1) % 2 ≠ 0 := fun h => hc ((nat_beq_iff _ _).mpr h)
  exact (Nat.div_pos_iff.mp (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hne)).2
 have hp1 : 0 < 2 ^ k1.1 := by positivity
 have hp2 : 0 < 2 ^ k2.1 := by positivity
 split_ifs at heq with hc1 hc2 hc2
 · simp only [Nat.add_eq] at heq; omega
 · have := hge k2 hc2; simp only [Nat.add_eq, Nat.sub_eq] at heq; omega
 · have := hge k1 hc1; simp only [Nat.add_eq, Nat.sub_eq] at heq; omega
 · have := hge k1 hc1; have := hge k2 hc2; simp only [Nat.sub_eq] at heq; omega
lemma mem_nbrs_iff {u v : ℕ} (hu : u < 128) :
 v ∈ nbrs u ↔ isQ7Edge u v ∨ isQ7Edge v u := by
 unfold nbrs isQ7Edge; simp only [List.mem_map]
 constructor
 · rintro ⟨b, hb, rfl⟩
   obtain ⟨k, rfl⟩ := (mem_pow7_iff b).mp hb
   split_ifs with hbit
   · left; have hmod : (u / 2 ^ k.1) % 2 = 0 := (nat_beq_iff _ _).mp hbit
     exact ⟨hu, by fin_cases k <;> simp only [Nat.add_eq] at hmod ⊢ <;> omega, k, hmod, rfl⟩
   · right; have hmod : (u / 2 ^ k.1) % 2 ≠ 0 := fun h => hbit ((nat_beq_iff _ _).mpr h)
     refine ⟨by fin_cases k <;> simp only [Nat.sub_eq] at hmod ⊢ <;> omega, hu, k, ?_, ?_⟩
     · fin_cases k <;> simp only [Nat.sub_eq] at hmod ⊢ <;> omega
     · fin_cases k <;> simp only [Nat.sub_eq] at hmod ⊢ <;> omega
 · rintro (⟨_, _, k, hmod, rfl⟩ | ⟨_, _, k, hmod, hsum⟩)
   · refine ⟨2 ^ k.1, (mem_pow7_iff _).mpr ⟨k, rfl⟩, ?_⟩
     have hbit : Nat.beq (Nat.mod (Nat.div u (2 ^ k.1)) 2) 0 = true := (nat_beq_iff _ _).mpr hmod
     simp [hbit]
   · refine ⟨2 ^ k.1, (mem_pow7_iff _).mpr ⟨k, rfl⟩, ?_⟩
     have hbit : Nat.beq (Nat.mod (Nat.div u (2 ^ k.1)) 2) 0 = false :=
      Bool.eq_false_iff.mpr fun ht => by
       have hz : (u / 2 ^ k.1) % 2 = 0 := (nat_beq_iff _ _).mp ht
       fin_cases k <;> simp at hmod hsum hz <;> omega
     simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]; omega
def toPt (p : ℕ × ℕ) : Pt := ((p.1 : ℝ), (p.2 : ℝ))
lemma toPt_inj : Function.Injective toPt := by
 intro a b h
 have h1 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
 have h2 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
 exact Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2)
def nOrientSign (ax ay bx by_ cx cy : ℕ) : ℕ :=
 let lhs := Nat.add (Nat.add (Nat.mul bx cy) (Nat.mul ax by_)) (Nat.mul cx ay)
 let rhs := Nat.add (Nat.add (Nat.mul by_ cx) (Nat.mul ay bx)) (Nat.mul cy ax)
 if Nat.ble (Nat.add rhs 1) lhs then 2 else if Nat.ble (Nat.add lhs 1) rhs then 1 else 0
lemma orient2_nat_eq (ax ay bx by_ cx cy : ℕ) :
 orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (cx, cy)) =
  (((bx * cy + ax * by_ + cx * ay : ℕ) : ℝ) -
   ((by_ * cx + ay * bx + cy * ax : ℕ) : ℝ)) := by
 simp only [orient2, cross2, toPt, Nat.cast_add, Nat.cast_mul]
 ring
lemma cmpSign_eq_two (lhs rhs : ℕ) :
 (if Nat.ble (rhs + 1) lhs then (2 : ℕ) else if Nat.ble (lhs + 1) rhs then 1 else 0) = 2 ↔
  (0 : ℝ) < (lhs : ℝ) - (rhs : ℝ) := by
 split_ifs with h1 h2
 · have : (rhs : ℝ) < (lhs : ℝ) := Nat.cast_lt.mpr (by have := (nat_ble_iff _ _).mp h1; omega)
   exact ⟨fun _ => by linarith, fun _ => rfl⟩
 all_goals
  have : (lhs : ℝ) ≤ (rhs : ℝ) := Nat.cast_le.mpr (by have : ¬ rhs + 1 ≤ lhs := fun h => h1 ((nat_ble_iff _ _).mpr h); omega)
  exact ⟨fun h => (by cases h), fun h => by linarith⟩
lemma cmpSign_eq_one (lhs rhs : ℕ) :
 (if Nat.ble (rhs + 1) lhs then (2 : ℕ) else if Nat.ble (lhs + 1) rhs then 1 else 0) = 1 ↔
  (lhs : ℝ) - (rhs : ℝ) < 0 := by
 split_ifs with h1 h2
 · have : (rhs : ℝ) < (lhs : ℝ) := Nat.cast_lt.mpr (by have := (nat_ble_iff _ _).mp h1; omega)
   exact ⟨fun h => (by cases h), fun h => by linarith⟩
 · have : (lhs : ℝ) < (rhs : ℝ) := Nat.cast_lt.mpr (by have := (nat_ble_iff _ _).mp h2; omega)
   exact ⟨fun _ => by linarith, fun _ => rfl⟩
 · have heq : lhs = rhs := by
    have : ¬ rhs + 1 ≤ lhs := fun h => h1 ((nat_ble_iff _ _).mpr h)
    have : ¬ lhs + 1 ≤ rhs := fun h => h2 ((nat_ble_iff _ _).mpr h); omega
   exact ⟨fun h => (by cases h), fun h => by rw [heq] at h; linarith⟩
lemma nOrientSign_eq_two (ax ay bx by_ cx cy : ℕ) :
 nOrientSign ax ay bx by_ cx cy = 2 ↔
  0 < orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (cx, cy)) := by
 rw [orient2_nat_eq]
 dsimp only [nOrientSign]
 simp only [Nat.add_eq, Nat.mul_eq]
 exact cmpSign_eq_two _ _
lemma nOrientSign_eq_one (ax ay bx by_ cx cy : ℕ) :
 nOrientSign ax ay bx by_ cx cy = 1 ↔
  orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (cx, cy)) < 0 := by
 rw [orient2_nat_eq]
 dsimp only [nOrientSign]
 simp only [Nat.add_eq, Nat.mul_eq]
 exact cmpSign_eq_one _ _
lemma nOrientSign_eq_zero (ax ay bx by_ cx cy : ℕ) :
 nOrientSign ax ay bx by_ cx cy = 0 ↔
  orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (cx, cy)) = 0 := by
 have h2 := nOrientSign_eq_two ax ay bx by_ cx cy
 have h1 := nOrientSign_eq_one ax ay bx by_ cx cy
 have hle : nOrientSign ax ay bx by_ cx cy ≤ 2 := by dsimp only [nOrientSign]; split_ifs <;> omega
 constructor
 · intro h0
   rcases lt_trichotomy (orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (cx, cy))) 0 with hn | hz | hp
   · have := h1.mpr hn; omega
   · exact hz
   · have := h2.mpr hp; omega
 · intro hz
   have hn1 : nOrientSign ax ay bx by_ cx cy ≠ 1 := fun h => by linarith [h1.mp h]
   have hn2 : nOrientSign ax ay bx by_ cx cy ≠ 2 := fun h => by linarith [h2.mp h]
   omega
def nDotNeg (px py q1x q1y q2x q2y : ℕ) : Bool :=
 let lhs := Nat.add (Nat.add (Nat.mul q1x q2x) (Nat.mul px px)) (Nat.add (Nat.mul q1y q2y) (Nat.mul py py))
 let rhs := Nat.add (Nat.mul px (Nat.add q1x q2x)) (Nat.mul py (Nat.add q1y q2y))
 Nat.ble (Nat.add lhs 1) rhs
lemma nDotNeg_sound (px py q1x q1y q2x q2y : ℕ)
 (h : nDotNeg px py q1x q1y q2x q2y = true) :
 dot2 (sub2 (toPt (q1x, q1y)) (toPt (px, py)))
  (sub2 (toPt (q2x, q2y)) (toPt (px, py))) < 0 := by
 dsimp only [nDotNeg] at h
 simp only [Nat.add_eq, Nat.mul_eq] at h
 have hlt : q1x * q2x + px * px + (q1y * q2y + py * py) <
  px * (q1x + q2x) + py * (q1y + q2y) := by
  have := (nat_ble_iff _ _).mp h; omega
 have hltR : ((q1x * q2x + px * px + (q1y * q2y + py * py) : ℕ) : ℝ) <
  ((px * (q1x + q2x) + py * (q1y + q2y) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
 have hEq : dot2 (sub2 (toPt (q1x, q1y)) (toPt (px, py)))
  (sub2 (toPt (q2x, q2y)) (toPt (px, py))) =
  ((q1x * q2x + px * px + (q1y * q2y + py * py) : ℕ) : ℝ) -
  ((px * (q1x + q2x) + py * (q1y + q2y) : ℕ) : ℝ) := by
  simp only [dot2, sub2, toPt, Nat.cast_add, Nat.cast_mul]
  ring
 linarith
def nOkCorner (px py q1x q1y q2x q2y : ℕ) : Bool :=
 !(Nat.beq (nOrientSign px py q1x q1y q2x q2y) 0) || nDotNeg px py q1x q1y q2x q2y
lemma nOkCorner_sound (px py q1x q1y q2x q2y : ℕ)
 (h : nOkCorner px py q1x q1y q2x q2y = true) :
 SegMeetAt (toPt (px, py)) (toPt (q1x, q1y))
  (toPt (px, py)) (toPt (q2x, q2y)) (toPt (px, py)) := by
 unfold nOkCorner at h
 rcases Bool.or_eq_true_iff.mp h with ho | hd
 · have hne0 : nOrientSign px py q1x q1y q2x q2y ≠ 0 := by
    intro h0
    have hb : Nat.beq (nOrientSign px py q1x q1y q2x q2y) 0 = true :=
     (nat_beq_iff _ _).mpr h0
    simp [hb] at ho
   have hor : orient2 (toPt (px, py)) (toPt (q1x, q1y)) (toPt (q2x, q2y)) ≠ 0 :=
    fun hz => hne0 ((nOrientSign_eq_zero _ _ _ _ _ _).mpr hz)
   exact segMeetAt_of_noncollinear _ _ _ hor
 · exact segMeetAt_of_opposite_ray _ _ _ (nDotNeg_sound _ _ _ _ _ _ hd)
lemma segClosed_bounds (a b : ℕ × ℕ) {p : Pt} (hp : p ∈ segClosed (toPt a) (toPt b)) :
 ((min a.1 b.1 : ℕ) : ℝ) ≤ p.1 ∧ p.1 ≤ ((max a.1 b.1 : ℕ) : ℝ) ∧
 ((min a.2 b.2 : ℕ) : ℝ) ≤ p.2 ∧ p.2 ≤ ((max a.2 b.2 : ℕ) : ℝ) := by
 rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
 have hbound : ∀ x y : ℕ, ((min x y : ℕ) : ℝ) ≤ (1 - t) * (x : ℝ) + t * (y : ℝ) ∧
  (1 - t) * (x : ℝ) + t * (y : ℝ) ≤ ((max x y : ℕ) : ℝ) := fun x y => by
  have h1 : ((min x y : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
  have h2 : ((min x y : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  have h3 : (x : ℝ) ≤ ((max x y : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have h4 : (y : ℝ) ≤ ((max x y : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  exact ⟨by nlinarith, by nlinarith⟩
 exact ⟨(hbound a.1 b.1).1, (hbound a.1 b.1).2, (hbound a.2 b.2).1, (hbound a.2 b.2).2⟩
lemma segClosed_disj_of_bbox (a₁ b₁ a₂ b₂ : ℕ × ℕ)
 (h : max a₁.1 b₁.1 < min a₂.1 b₂.1 ∨ max a₂.1 b₂.1 < min a₁.1 b₁.1 ∨
  max a₁.2 b₁.2 < min a₂.2 b₂.2 ∨ max a₂.2 b₂.2 < min a₁.2 b₁.2) :
 segClosed (toPt a₁) (toPt b₁) ∩ segClosed (toPt a₂) (toPt b₂) = ∅ := by
 ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
 intro hp1 hp2
 have hb1 := segClosed_bounds a₁ b₁ hp1; have hb2 := segClosed_bounds a₂ b₂ hp2
 rcases h with h1 | h2 | h3 | h4
 · have : ((max a₁.1 b₁.1 : ℕ) : ℝ) < ((min a₂.1 b₂.1 : ℕ) : ℝ) := Nat.cast_lt.mpr h1; linarith
 · have : ((max a₂.1 b₂.1 : ℕ) : ℝ) < ((min a₁.1 b₁.1 : ℕ) : ℝ) := Nat.cast_lt.mpr h2; linarith
 · have : ((max a₁.2 b₁.2 : ℕ) : ℝ) < ((min a₂.2 b₂.2 : ℕ) : ℝ) := Nat.cast_lt.mpr h3; linarith
 · have : ((max a₂.2 b₂.2 : ℕ) : ℝ) < ((min a₁.2 b₁.2 : ℕ) : ℝ) := Nat.cast_lt.mpr h4; linarith
lemma segCross_inter_nonempty {a b c d : Pt} (h : SegCross a b c d) :
 (segClosed a b ∩ segClosed c d).Nonempty := by
 set oA := orient2 c d a; set oB := orient2 c d b; set oC := orient2 a b c; set oD := orient2 a b d
 have h1 : oC * oD < 0 := h.1; have h2 : oA * oB < 0 := h.2
 have hIcc : ∀ {x y : ℝ}, x * y < 0 → x - y ≠ 0 ∧ x / (x - y) ∈ Icc (0 : ℝ) 1 := fun {x y} hxy => by
  rcases mul_neg_iff.mp hxy with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · have hpos : 0 < x - y := by linarith
    exact ⟨hpos.ne', div_nonneg hp.le hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  · have hneg : x - y < 0 := by linarith
    have h1' : 0 ≤ (-x) / (-(x - y)) := div_nonneg (by linarith) (by linarith)
    have h2' : (-x) / (-(x - y)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [neg_div_neg_eq] at h1' h2'; exact ⟨hneg.ne, h1', h2'⟩
 obtain ⟨hAB_ne, ht⟩ := hIcc h2; obtain ⟨hCD_ne, hs⟩ := hIcc h1
 have hEq : segPt a b (oA / (oA - oB)) = segPt c d (oC / (oC - oD)) := by ext <;> (simp only [segPt]; field_simp [hAB_ne, hCD_ne]; simp only [oA, oB, oC, oD, orient2, cross2]; ring)
 exact ⟨_, ⟨_, ht, rfl⟩, ⟨_, hs, hEq.symm⟩⟩
lemma not_segCross_of_disj {a b c d : Pt} (h : segClosed a b ∩ segClosed c d = ∅) :
 ¬ SegCross a b c d := fun hc => by obtain ⟨p, hp⟩ := segCross_inter_nonempty hc; rw [h] at hp; exact hp
lemma pt_not_mem_segClosed_of_bbox (a b p : ℕ × ℕ)
 (h : max a.1 b.1 < p.1 ∨ p.1 < min a.1 b.1 ∨ max a.2 b.2 < p.2 ∨ p.2 < min a.2 b.2) :
 toPt p ∉ segClosed (toPt a) (toPt b) := fun hp => by
 have hb := segClosed_bounds a b hp; simp only [toPt] at hb
 rcases h with h1 | h2 | h3 | h4
 · have : ((max a.1 b.1 : ℕ) : ℝ) < (p.1 : ℝ) := Nat.cast_lt.mpr h1; linarith
 · have : (p.1 : ℝ) < ((min a.1 b.1 : ℕ) : ℝ) := Nat.cast_lt.mpr h2; linarith
 · have : ((max a.2 b.2 : ℕ) : ℝ) < (p.2 : ℝ) := Nat.cast_lt.mpr h3; linarith
 · have : (p.2 : ℝ) < ((min a.2 b.2 : ℕ) : ℝ) := Nat.cast_lt.mpr h4; linarith
lemma pt_not_mem_segClosed_of_orient_ne (a b p : Pt) (h : orient2 a b p ≠ 0) :
 p ∉ segClosed a b := by
 rintro ⟨t, -, rfl⟩
 exact h (orient2_segPt_self a b t)
def vertPt (u : ℕ) : ℕ × ℕ := q7Verts.getD u (0, 0)
def vertSign (u : ℕ) : Bool := q7Sigma.getD u false
def q7Pos (v : Fin 7 → Bool) : Pt := toPt (vertPt (vToNat v))
def q7Sign (v : Fin 7 → Bool) : Bool := vertSign (vToNat v)
def ptEq (a b : ℕ × ℕ) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2
lemma ptEq_iff (a b : ℕ × ℕ) : ptEq a b = true ↔ a = b := by
 unfold ptEq
 rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff]
 exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩
def allDistinctPts : List (ℕ × ℕ) → Bool
 | [] => true
 | p :: rest => rest.all (fun q => !(ptEq p q)) && allDistinctPts rest
lemma allDistinctPts_nodup : ∀ L : List (ℕ × ℕ), allDistinctPts L = true → L.Nodup
 | [], _ => List.nodup_nil
 | p :: rest, h => by
  unfold allDistinctPts at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  rw [List.nodup_cons]
  refine ⟨?_, allDistinctPts_nodup rest h.2⟩
  intro hmem
  have hne := h.1 p hmem
  have hpp : ptEq p p = true := (ptEq_iff p p).mpr rfl
  simp [hpp] at hne
def segNeList : List (ℕ × ℕ) → Bool
 | a :: b :: rest => !(ptEq a b) && segNeList (b :: rest)
 | _ => true
lemma segNeList_sound : ∀ (L : List (ℕ × ℕ)), segNeList L = true →
 ∀ (i : ℕ) (hi : i + 1 < L.length), L[i] ≠ L[i + 1]
 | [], _, i, hi => by simp at hi
 | [_], _, i, hi => by simp at hi
 | a :: b :: rest, h, i, hi => by
  unfold segNeList at h
  rw [Bool.and_eq_true] at h
  cases i with
  | zero =>
   simp only [List.getElem_cons_zero, List.getElem_cons_succ]
   intro heq
   have ht : ptEq a b = true := (ptEq_iff a b).mpr heq
   simp [ht] at h
  | succ k =>
   simp only [List.getElem_cons_succ]
   exact segNeList_sound (b :: rest) h.2 k (by simp at hi ⊢; omega)
def consecMeetList : List (ℕ × ℕ) → Bool
 | a :: b :: c :: rest =>
  nOkCorner b.1 b.2 a.1 a.2 c.1 c.2 && consecMeetList (b :: c :: rest)
 | _ => true
lemma consecMeetList_sound : ∀ (L : List (ℕ × ℕ)), consecMeetList L = true →
 ∀ (i : ℕ) (hi : i + 2 < L.length),
  SegMeetAt (toPt L[i]) (toPt L[i + 1]) (toPt L[i + 1]) (toPt L[i + 2]) (toPt L[i + 1])
 | [], _, i, hi => by simp at hi
 | [_], _, i, hi => by simp at hi
 | [_, _], _, i, hi => by simp at hi
 | a :: b :: c :: rest, h, i, hi => by
  unfold consecMeetList at h
  rw [Bool.and_eq_true] at h
  cases i with
  | zero =>
   simp only [List.getElem_cons_zero, List.getElem_cons_succ]
   have hm := nOkCorner_sound b.1 b.2 a.1 a.2 c.1 c.2 h.1
   unfold SegMeetAt at hm ⊢
   rw [← segClosed_symm (toPt a) (toPt b)]
   exact hm
  | succ k =>
   simp only [List.getElem_cons_succ]
   exact consecMeetList_sound (b :: c :: rest) h.2 k (by simp at hi ⊢; omega)
def checkOneEdge (u v : ℕ) (pts : List (ℕ × ℕ)) : Bool :=
 match pts with
 | p0 :: p1 :: rest =>
  let rev := (p0 :: p1 :: rest).reverse
  let last := rev.getD 0 (0, 0)
  let prev := rev.getD 1 (0, 0)
  let pu := vertPt u
  let pv := vertPt v
  ptEq p0 pu && ptEq last pv &&
  segNeList (p0 :: p1 :: rest) && consecMeetList (p0 :: p1 :: rest) &&
  !(Nat.beq p1.1 pu.1) && !(Nat.beq prev.1 pv.1) &&
  (xor (vertSign u) (Nat.ble (Nat.add pu.1 1) p1.1) ==
   !(xor (vertSign v) (Nat.ble (Nat.add pv.1 1) prev.1)))
 | _ => false
def checkAllEdges : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
 | [] => true
 | (u, v, pts) :: rest => checkOneEdge u v pts && checkAllEdges rest
lemma checkAllEdges_mem : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))),
 checkAllEdges L = true → ∀ e ∈ L, checkOneEdge e.1 e.2.1 e.2.2 = true
 | [], _, _, hmem => by simp at hmem
 | (u, v, pts) :: rest, h, e, hmem => by
  unfold checkAllEdges at h
  rw [Bool.and_eq_true] at h
  rcases List.mem_cons.mp hmem with rfl | hm
  · exact h.1
  · exact checkAllEdges_mem rest h.2 e hm
structure SSeg where
 eid : ℕ
 idx : ℕ
 vu : ℕ
 vv : ℕ
 ax : ℕ
 ay : ℕ
 bx : ℕ
 by_ : ℕ
 xmin : ℕ
 xmax : ℕ
 ymin : ℕ
 ymax : ℕ
def SSeg.ptA (s : SSeg) : Pt := toPt (s.ax, s.ay)
def SSeg.ptB (s : SSeg) : Pt := toPt (s.bx, s.by_)
def SSeg.Valid (s : SSeg) : Prop :=
 s.xmin = min s.ax s.bx ∧ s.xmax = max s.ax s.bx ∧
 s.ymin = min s.ay s.by_ ∧ s.ymax = max s.ay s.by_ ∧
 (s.vu ≠ 128 → s.vu < 128 ∧ (s.ax, s.ay) = vertPt s.vu) ∧
 (s.vv ≠ 128 → s.vv < 128 ∧ (s.bx, s.by_) = vertPt s.vv)
def mkSSeg (eid idx vu vv ax ay bx by_ : ℕ) : SSeg :=
 ⟨eid, idx, vu, vv, ax, ay, bx, by_,
  if Nat.ble ax bx then ax else bx, if Nat.ble ax bx then bx else ax,
  if Nat.ble ay by_ then ay else by_, if Nat.ble ay by_ then by_ else ay⟩
lemma mkSSeg_box (eid idx vu vv ax ay bx by_ : ℕ) :
 let s := mkSSeg eid idx vu vv ax ay bx by_
 s.xmin = min ax bx ∧ s.xmax = max ax bx ∧ s.ymin = min ay by_ ∧ s.ymax = max ay by_ := by
 have hm : ∀ a b : ℕ, (if Nat.ble a b then a else b) = min a b ∧ (if Nat.ble a b then b else a) = max a b := fun a b => by
  by_cases h : Nat.ble a b = true
  · have hle : a ≤ b := (nat_ble_iff _ _).mp h
    simp [h, min_eq_left hle, max_eq_right hle]
  · have hle : b ≤ a := by have : ¬ a ≤ b := fun hh => h ((nat_ble_iff _ _).mpr hh); omega
    simp [h, min_eq_right hle, max_eq_left hle]
 exact ⟨(hm ax bx).1, (hm ax bx).2, (hm ay by_).1, (hm ay by_).2⟩
def edgeToSegs (eid u v : ℕ) : ℕ → List (ℕ × ℕ) → List SSeg
 | idx, a :: b :: rest =>
  let vu := if Nat.beq idx 0 then u else 128
  let vv := match rest with | [] => v | _ => 128
  mkSSeg eid idx vu vv a.1 a.2 b.1 b.2 :: edgeToSegs eid u v (Nat.add idx 1) (b :: rest)
 | _, _ => []
lemma edgeToSegs_length (eid u v : ℕ) : ∀ (idx : ℕ) (pts : List (ℕ × ℕ)),
 (edgeToSegs eid u v idx pts).length = pts.length - 1
 | _, [] => rfl
 | _, [_] => rfl
 | idx, a :: b :: rest => by
  simp only [edgeToSegs, List.length_cons]
  rw [edgeToSegs_length eid u v (Nat.add idx 1) (b :: rest)]
  simp
lemma edgeToSegs_getElem (eid u v : ℕ) : ∀ (idx : ℕ) (pts : List (ℕ × ℕ)) (k : ℕ)
 (hk : k + 1 < pts.length),
 (edgeToSegs eid u v idx pts)[k]'(by rw [edgeToSegs_length]; omega) =
  mkSSeg eid (idx + k)
   (if idx + k = 0 then u else 128)
   (if k + 2 = pts.length then v else 128)
   pts[k].1 pts[k].2 pts[k + 1].1 pts[k + 1].2
 | _, [], k, hk => by simp at hk
 | _, [_], k, hk => by simp at hk
 | idx, a :: b :: rest, k, hk => by
  cases k with
  | zero =>
   simp only [edgeToSegs, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
   have hvu : (if Nat.beq idx 0 = true then u else 128) = (if idx = 0 then u else 128) := by
    split_ifs with h1 h2
    · rfl
    · exact absurd ((nat_beq_iff _ _).mp h1) h2
    · exact absurd ((nat_beq_iff _ _).mpr ‹idx = 0›) h1
    · rfl
   rw [hvu]
   cases rest <;> simp
  | succ m =>
   simp only [edgeToSegs, List.getElem_cons_succ]
   have ih := edgeToSegs_getElem eid u v (Nat.add idx 1) (b :: rest) m (by simp at hk ⊢; omega)
   rw [ih]
   have h1 : Nat.add idx 1 + m = idx + (m + 1) := by simp only [Nat.add_eq]; omega
   have h2 : (m + 2 = (b :: rest).length) ↔ (m + 1 + 2 = (a :: b :: rest).length) := by simp
   simp only [h1, h2, List.getElem_cons_succ]
def allSegsAux : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → List SSeg
 | _, [] => []
 | eid, (u, v, pts) :: rest => edgeToSegs eid u v 0 pts ++ allSegsAux (Nat.add eid 1) rest
lemma allSegsAux_eq_flatMap : ∀ (base : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))),
 allSegsAux base L =
  (List.range L.length).flatMap fun i =>
   match L[i]? with
   | some (u, v, pts) => edgeToSegs (base + i) u v 0 pts
   | none => []
 | _, [] => by simp [allSegsAux]
 | base, (u, v, pts) :: rest => by
  simp only [allSegsAux, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
   List.getElem?_cons_zero, Nat.add_zero]
  congr 1
  rw [allSegsAux_eq_flatMap (Nat.add base 1) rest, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp only [List.getElem?_cons_succ, Nat.add_eq]
  have hadd : base + 1 + i = base + (i + 1) := by omega
  rw [hadd]
inductive BVH where
 | leaf (s : SSeg)
 | node (xmin xmax ymin ymax : ℕ) (l r : BVH)
def BVH.xmin : BVH → ℕ | .leaf s => s.xmin | .node x _ _ _ _ _ => x
def BVH.xmax : BVH → ℕ | .leaf s => s.xmax | .node _ x _ _ _ _ => x
def BVH.ymin : BVH → ℕ | .leaf s => s.ymin | .node _ _ y _ _ _ => y
def BVH.ymax : BVH → ℕ | .leaf s => s.ymax | .node _ _ _ y _ _ => y
def BVH.toList : BVH → List SSeg
 | .leaf s => [s]
 | .node _ _ _ _ l r => l.toList ++ r.toList
def BVH.BoxValid (t : BVH) : Prop :=
 ∀ s ∈ t.toList, t.xmin ≤ s.xmin ∧ s.xmax ≤ t.xmax ∧ t.ymin ≤ s.ymin ∧ s.ymax ≤ t.ymax
def BVH.AllBoxValid : BVH → Prop
 | .leaf _ => True
 | t@(.node _ _ _ _ l r) => t.BoxValid ∧ l.AllBoxValid ∧ r.AllBoxValid
lemma BVH.boxValid_of_allBoxValid : ∀ t : BVH, t.AllBoxValid → t.BoxValid
 | .leaf s, _ => by
  intro s' hs'
  simp only [BVH.toList, List.mem_singleton] at hs'
  subst hs'
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
 | .node _ _ _ _ _ _, h => h.1
def BVH.mkNode (l r : BVH) : BVH :=
 .node (if Nat.ble l.xmin r.xmin then l.xmin else r.xmin)
  (if Nat.ble l.xmax r.xmax then r.xmax else l.xmax)
  (if Nat.ble l.ymin r.ymin then l.ymin else r.ymin)
  (if Nat.ble l.ymax r.ymax then r.ymax else l.ymax) l r
lemma BVH.mkNode_allBoxValid {l r : BVH} (hl : l.AllBoxValid) (hr : r.AllBoxValid) :
 (BVH.mkNode l r).AllBoxValid := by
 have hbl := BVH.boxValid_of_allBoxValid l hl
 have hbr := BVH.boxValid_of_allBoxValid r hr
 refine ⟨?_, hl, hr⟩
 intro s hs
 simp only [BVH.toList, List.mem_append] at hs
 simp only [BVH.xmin, BVH.xmax, BVH.ymin, BVH.ymax]
 have hmin : ∀ a b c : ℕ, (a ≤ c ∨ b ≤ c) → (if Nat.ble a b then a else b) ≤ c := by
  intro a b c h
  split_ifs with hle
  · have := (nat_ble_iff _ _).mp hle; omega
  · have : ¬ (a ≤ b) := fun hh => hle ((nat_ble_iff _ _).mpr hh); omega
 have hmax : ∀ a b c : ℕ, (c ≤ a ∨ c ≤ b) → c ≤ (if Nat.ble a b then b else a) := by
  intro a b c h
  split_ifs with hle
  · have := (nat_ble_iff _ _).mp hle; omega
  · have : ¬ (a ≤ b) := fun hh => hle ((nat_ble_iff _ _).mpr hh); omega
 rcases hs with hsl | hsr
 · have ⟨h1, h2, h3, h4⟩ := hbl s hsl
   exact ⟨hmin _ _ _ (Or.inl h1), hmax _ _ _ (Or.inl h2),
    hmin _ _ _ (Or.inl h3), hmax _ _ _ (Or.inl h4)⟩
 · have ⟨h1, h2, h3, h4⟩ := hbr s hsr
   exact ⟨hmin _ _ _ (Or.inr h1), hmax _ _ _ (Or.inr h2),
    hmin _ _ _ (Or.inr h3), hmax _ _ _ (Or.inr h4)⟩
def centroidBounds : List SSeg → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
 | [], cxmin, cxmax, cymin, cymax => (cxmin, cxmax, cymin, cymax)
 | s :: rest, cxmin, cxmax, cymin, cymax =>
  let cx := Nat.add s.xmin s.xmax
  let cy := Nat.add s.ymin s.ymax
  centroidBounds rest
   (if Nat.ble cx cxmin then cx else cxmin)
   (if Nat.ble cxmax cx then cx else cxmax)
   (if Nat.ble cy cymin then cy else cymin)
   (if Nat.ble cymax cy then cy else cymax)
def splitEvenOdd : List SSeg → List SSeg → List SSeg → (List SSeg × List SSeg)
 | [], l, r => (l, r)
 | [s], l, r => (s :: l, r)
 | s1 :: s2 :: rest, l, r => splitEvenOdd rest (s1 :: l) (s2 :: r)
lemma splitEvenOdd_perm : ∀ (xs l r : List SSeg),
 let p := splitEvenOdd xs l r
 (p.1 ++ p.2).Perm (xs ++ l ++ r)
 | [], l, r => by simp [splitEvenOdd]
 | [s], l, r => by simp [splitEvenOdd]
 | s1 :: s2 :: rest, l, r => by
  dsimp only [splitEvenOdd]
  have ih := splitEvenOdd_perm rest (s1 :: l) (s2 :: r)
  refine ih.trans ?_
  have h1 : (rest ++ (s1 :: l) ++ (s2 :: r)).Perm (s1 :: s2 :: (rest ++ l ++ r)) := by
   have ha : (rest ++ s1 :: l).Perm (s1 :: (rest ++ l)) := List.perm_middle
   have hb : ((rest ++ s1 :: l) ++ s2 :: r).Perm ((s1 :: (rest ++ l)) ++ s2 :: r) := ha.append_right _
   refine hb.trans ?_
   simp only [List.cons_append]
   exact List.Perm.cons s1 List.perm_middle
  simpa [List.cons_append, List.append_assoc] using h1
def partX (th : ℕ) : List SSeg → List SSeg → List SSeg → (List SSeg × List SSeg)
 | [], l, r => (l, r)
 | s :: rest, l, r =>
  if Nat.ble (Nat.add s.xmin s.xmax) th then partX th rest (s :: l) r else partX th rest l (s :: r)
lemma partX_perm (th : ℕ) : ∀ (xs l r : List SSeg),
 let p := partX th xs l r
 (p.1 ++ p.2).Perm (xs ++ l ++ r)
 | [], l, r => by simp [partX]
 | s :: rest, l, r => by
  dsimp only [partX]
  split_ifs
  · have ih := partX_perm th rest (s :: l) r
    refine ih.trans ?_
    have h1 : (rest ++ s :: l ++ r).Perm (s :: (rest ++ l ++ r)) := by
     have hm := (List.perm_middle (a := s) (l₁ := rest) (l₂ := l)).append_right r
     simpa only [List.cons_append] using hm
    exact h1
  · have ih := partX_perm th rest l (s :: r)
    refine ih.trans ?_
    have h1 : (rest ++ l ++ s :: r).Perm (s :: (rest ++ l ++ r)) :=
     List.perm_middle (a := s) (l₁ := rest ++ l) (l₂ := r)
    exact h1
def partY (th : ℕ) : List SSeg → List SSeg → List SSeg → (List SSeg × List SSeg)
 | [], l, r => (l, r)
 | s :: rest, l, r =>
  if Nat.ble (Nat.add s.ymin s.ymax) th then partY th rest (s :: l) r else partY th rest l (s :: r)
lemma partY_perm (th : ℕ) : ∀ (xs l r : List SSeg),
 let p := partY th xs l r
 (p.1 ++ p.2).Perm (xs ++ l ++ r)
 | [], l, r => by simp [partY]
 | s :: rest, l, r => by
  dsimp only [partY]
  split_ifs
  · have ih := partY_perm th rest (s :: l) r
    refine ih.trans ?_
    have h1 : (rest ++ s :: l ++ r).Perm (s :: (rest ++ l ++ r)) := by
     have hm := (List.perm_middle (a := s) (l₁ := rest) (l₂ := l)).append_right r
     simpa only [List.cons_append] using hm
    exact h1
  · have ih := partY_perm th rest l (s :: r)
    refine ih.trans ?_
    have h1 : (rest ++ l ++ s :: r).Perm (s :: (rest ++ l ++ r)) :=
     List.perm_middle (a := s) (l₁ := rest ++ l) (l₂ := r)
    exact h1
def foldBVH : BVH → List SSeg → BVH
 | acc, [] => acc
 | acc, s :: rest => foldBVH (BVH.mkNode acc (.leaf s)) rest
lemma foldBVH_sound : ∀ (acc : BVH) (xs : List SSeg),
 acc.AllBoxValid →
 (foldBVH acc xs).toList.Perm (acc.toList ++ xs) ∧ (foldBVH acc xs).AllBoxValid
 | acc, [], hacc => by simp [foldBVH, hacc]
 | acc, s :: rest, hacc => by
  unfold foldBVH
  have hmk : (BVH.mkNode acc (.leaf s)).AllBoxValid := BVH.mkNode_allBoxValid hacc trivial
  have ⟨hp, hv⟩ := foldBVH_sound (BVH.mkNode acc (.leaf s)) rest hmk
  refine ⟨?_, hv⟩
  simpa [BVH.mkNode, BVH.toList, List.append_assoc] using hp
def buildBVH : ℕ → List SSeg → Option BVH
 | _, [] => none
 | _, [s] => some (.leaf s)
 | 0, s :: rest => some (foldBVH (.leaf s) rest)
 | fuel + 1, s :: rest =>
  let cx0 := Nat.add s.xmin s.xmax
  let cy0 := Nat.add s.ymin s.ymax
  let (cxmin, cxmax, cymin, cymax) := centroidBounds rest cx0 cx0 cy0 cy0
  let (l0, r0) :=
   if Nat.ble (Nat.sub cymax cymin) (Nat.sub cxmax cxmin) then
    partX (Nat.div (Nat.add cxmin cxmax) 2) (s :: rest) [] []
   else
    partY (Nat.div (Nat.add cymin cymax) 2) (s :: rest) [] []
  let (l, r) := match l0, r0 with
   | [], _ => splitEvenOdd (s :: rest) [] []
   | _, [] => splitEvenOdd (s :: rest) [] []
   | _, _ => (l0, r0)
  match buildBVH fuel l, buildBVH fuel r with
  | some tl, some tr => some (BVH.mkNode tl tr)
  | _, _ => none
lemma buildBVH_sound : ∀ (fuel : ℕ) (xs : List SSeg) (t : BVH),
 buildBVH fuel xs = some t → t.toList.Perm xs ∧ t.AllBoxValid
 | _, [], _, h => by simp [buildBVH] at h
 | _, [s], t, h => by
  simp only [buildBVH, Option.some.injEq] at h
  subst h
  exact ⟨List.Perm.refl _, trivial⟩
 | 0, s :: s2 :: rest, t, h => by
  simp only [buildBVH, Option.some.injEq] at h
  subst h
  have ⟨hp, hv⟩ := foldBVH_sound (.leaf s) (s2 :: rest) trivial
  exact ⟨by simpa [BVH.toList] using hp, hv⟩
 | fuel + 1, s :: s2 :: rest, t, h => by
  dsimp only [buildBVH] at h
  generalize hcb : centroidBounds (s2 :: rest) (Nat.add s.xmin s.xmax) (Nat.add s.xmin s.xmax)
   (Nat.add s.ymin s.ymax) (Nat.add s.ymin s.ymax) = cb at h
  rcases cb with ⟨cxmin, cxmax, cymin, cymax⟩
  dsimp only at h
  set p0 := if Nat.ble (Nat.sub cymax cymin) (Nat.sub cxmax cxmin) then
   partX (Nat.div (Nat.add cxmin cxmax) 2) (s :: s2 :: rest) [] []
   else
    partY (Nat.div (Nat.add cymin cymax) 2) (s :: s2 :: rest) [] []
  have hp0 : (p0.1 ++ p0.2).Perm (s :: s2 :: rest) := by
   dsimp only [p0]
   split_ifs
   · simpa using partX_perm _ (s :: s2 :: rest) [] []
   · simpa using partY_perm _ (s :: s2 :: rest) [] []
  set p := match p0.1, p0.2 with
   | [], _ => splitEvenOdd (s :: s2 :: rest) [] []
   | _, [] => splitEvenOdd (s :: s2 :: rest) [] []
   | _, _ => (p0.1, p0.2)
  have hp : (p.1 ++ p.2).Perm (s :: s2 :: rest) := by
   dsimp only [p]
   cases h1 : p0.1 with
   | nil => simp only; simpa using splitEvenOdd_perm (s :: s2 :: rest) [] []
   | cons a as =>
    cases h2 : p0.2 with
    | nil => simp only; simpa using splitEvenOdd_perm (s :: s2 :: rest) [] []
    | cons b bs => simpa [h1, h2] using hp0
  change (match buildBVH fuel p.1, buildBVH fuel p.2 with
   | some tl, some tr => some (BVH.mkNode tl tr)
   | _, _ => none) = some t at h
  cases hl : buildBVH fuel p.1 with
  | none => simp [hl] at h
  | some tl =>
   cases hr : buildBVH fuel p.2 with
   | none => simp [hl, hr] at h
   | some tr =>
    simp only [hl, hr, Option.some.injEq] at h
    subst h
    have ⟨hpl, hvl⟩ := buildBVH_sound fuel p.1 tl hl
    have ⟨hpr, hvr⟩ := buildBVH_sound fuel p.2 tr hr
    exact ⟨(hpl.append hpr).trans hp, BVH.mkNode_allBoxValid hvl hvr⟩
def SharesVertEp (s₁ s₂ : SSeg) : Prop :=
 (s₁.vu ≠ 128 ∧ (s₁.vu = s₂.vu ∨ s₁.vu = s₂.vv)) ∨
 (s₁.vv ≠ 128 ∧ (s₁.vv = s₂.vu ∨ s₁.vv = s₂.vv))
lemma SharesVertEp.symm {s₁ s₂ : SSeg} (h : SharesVertEp s₁ s₂) : SharesVertEp s₂ s₁ := by
 rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
 · left; exact ⟨h2 ▸ h1, Or.inl h2.symm⟩
 · right; exact ⟨h2 ▸ h1, Or.inl h2.symm⟩
 · left; exact ⟨h2 ▸ h1, Or.inr h2.symm⟩
 · right; exact ⟨h2 ▸ h1, Or.inr h2.symm⟩
def GoodPair (s₁ s₂ : SSeg) : Prop :=
 if s₁.eid = s₂.eid then
  s₁.idx + 1 = s₂.idx ∨ s₂.idx + 1 = s₁.idx ∨
  segClosed s₁.ptA s₁.ptB ∩ segClosed s₂.ptA s₂.ptB = ∅
 else
  (segClosed s₁.ptA s₁.ptB ∩ segClosed s₂.ptA s₂.ptB = ∅ ∧
   ¬ SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB) ∨
  SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB ∨
  (¬ SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB ∧
   segClosed s₁.ptA s₁.ptB ∩ segClosed s₂.ptA s₂.ptB ⊆ Set.range q7Pos ∧
   SharesVertEp s₁ s₂)
lemma GoodPair.symm {s₁ s₂ : SSeg} (h : GoodPair s₁ s₂) : GoodPair s₂ s₁ := by
 unfold GoodPair at h ⊢
 by_cases he : s₁.eid = s₂.eid
 · rw [if_pos he] at h
   rw [if_pos he.symm]
   rcases h with h1 | h2 | h3
   · exact Or.inr (Or.inl h1)
   · exact Or.inl h2
   · exact Or.inr (Or.inr (by rw [inter_comm]; exact h3))
 · have he' : s₂.eid ≠ s₁.eid := Ne.symm he
   rw [if_neg he] at h
   rw [if_neg he']
   rcases h with ⟨hd, hnc⟩ | hc | ⟨hnc, hsub, hsh⟩
   · exact Or.inl ⟨by rw [inter_comm]; exact hd, fun hc => hnc ((segCross_symm _ _ _ _).mp hc)⟩
   · exact Or.inr (Or.inl ((segCross_symm _ _ _ _).mp hc))
   · exact Or.inr (Or.inr ⟨fun hc => hnc ((segCross_symm _ _ _ _).mp hc),
      by rw [inter_comm]; exact hsub, hsh.symm⟩)
open Classical in
noncomputable def pairCrossInd (s₁ s₂ : SSeg) : ℕ :=
 if s₁.eid ≠ s₂.eid ∧ SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB then 1 else 0
lemma pairCrossInd_symm (s₁ s₂ : SSeg) : pairCrossInd s₁ s₂ = pairCrossInd s₂ s₁ := by
 unfold pairCrossInd
 by_cases h : s₁.eid ≠ s₂.eid ∧ SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB
 · have h' : s₂.eid ≠ s₁.eid ∧ SegCross s₂.ptA s₂.ptB s₁.ptA s₁.ptB :=
    ⟨Ne.symm h.1, (segCross_symm _ _ _ _).mp h.2⟩
   rw [if_pos h, if_pos h']
 · have h' : ¬ (s₂.eid ≠ s₁.eid ∧ SegCross s₂.ptA s₂.ptB s₁.ptA s₁.ptB) :=
    fun ⟨h1, h2⟩ => h ⟨Ne.symm h1, (segCross_symm _ _ _ _).mp h2⟩
   rw [if_neg h, if_neg h']
lemma pairCrossInd_self (s : SSeg) : pairCrossInd s s = 0 := by simp [pairCrossInd]
def nSharedVertOk (s1 s2 : SSeg) : Bool :=
 (!(Nat.beq s1.vu 128) && Nat.beq s1.vu s2.vu && nOkCorner s1.ax s1.ay s1.bx s1.by_ s2.bx s2.by_) ||
 (!(Nat.beq s1.vu 128) && Nat.beq s1.vu s2.vv && nOkCorner s1.ax s1.ay s1.bx s1.by_ s2.ax s2.ay) ||
 (!(Nat.beq s1.vv 128) && Nat.beq s1.vv s2.vu && nOkCorner s1.bx s1.by_ s1.ax s1.ay s2.bx s2.by_) ||
 (!(Nat.beq s1.vv 128) && Nat.beq s1.vv s2.vv && nOkCorner s1.bx s1.by_ s1.ax s1.ay s2.ax s2.ay)
lemma nSharedVertOk_sound {s₁ s₂ : SSeg} (hv₁ : s₁.Valid) (hv₂ : s₂.Valid)
 (h : nSharedVertOk s₁ s₂ = true) :
 segClosed s₁.ptA s₁.ptB ∩ segClosed s₂.ptA s₂.ptB ⊆ Set.range q7Pos ∧ SharesVertEp s₁ s₂ := by
 have haux : ∀ {w : ℕ} (p₁ q₁ p₂ q₂ : ℕ × ℕ), w < 128 → p₁ = vertPt w → p₂ = vertPt w →
  nOkCorner p₁.1 p₁.2 q₁.1 q₁.2 q₂.1 q₂.2 = true →
  segClosed (toPt p₁) (toPt q₁) ∩ segClosed (toPt p₂) (toPt q₂) ⊆ Set.range q7Pos := by
  intro w p₁ q₁ p₂ q₂ hw h1 h2 hc p hp
  have hpt : p₁ = p₂ := h1.trans h2.symm
  have hs : p ∈ ({toPt p₁} : Set Pt) := nOkCorner_sound _ _ _ _ _ _ hc (by simpa only [hpt] using hp)
  rw [Set.mem_singleton_iff.mp hs, h1]
  exact ⟨natToV w, by simp [q7Pos, vToNat_natToV hw]⟩
 have h128 : ∀ {a b : ℕ} {c : Bool}, ((!(Nat.beq a 128) && Nat.beq a b) && c) = true →
  a ≠ 128 ∧ a = b ∧ c = true := fun h => by
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨fun he => by simp [(nat_beq_iff _ _).mpr he] at h, (nat_beq_iff _ _).mp h.1.2, h.2⟩
 unfold nSharedVertOk at h
 rcases Bool.or_eq_true_iff.mp h with h123 | h4
 · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
   · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
     · obtain ⟨hne, heq, hc⟩ := h128 h1
       obtain ⟨hlt, ha1⟩ := hv₁.2.2.2.2.1 hne; obtain ⟨_, ha2⟩ := hv₂.2.2.2.2.1 (heq ▸ hne)
       exact ⟨haux (s₁.ax, s₁.ay) (s₁.bx, s₁.by_) (s₂.ax, s₂.ay) (s₂.bx, s₂.by_) hlt ha1 (heq ▸ ha2) hc, Or.inl ⟨hne, Or.inl heq⟩⟩
     · obtain ⟨hne, heq, hc⟩ := h128 h2
       obtain ⟨hlt, ha1⟩ := hv₁.2.2.2.2.1 hne; obtain ⟨_, hb2⟩ := hv₂.2.2.2.2.2 (heq ▸ hne)
       refine ⟨fun p hp => haux (s₁.ax, s₁.ay) (s₁.bx, s₁.by_) (s₂.bx, s₂.by_) (s₂.ax, s₂.ay) hlt ha1 (heq ▸ hb2) hc ?_, Or.inl ⟨hne, Or.inr heq⟩⟩
       rw [← segClosed_symm (toPt (s₂.bx, s₂.by_)) (toPt (s₂.ax, s₂.ay))]; exact hp
   · obtain ⟨hne, heq, hc⟩ := h128 h3
     obtain ⟨hlt, hb1⟩ := hv₁.2.2.2.2.2 hne; obtain ⟨_, ha2⟩ := hv₂.2.2.2.2.1 (heq ▸ hne)
     refine ⟨fun p hp => haux (s₁.bx, s₁.by_) (s₁.ax, s₁.ay) (s₂.ax, s₂.ay) (s₂.bx, s₂.by_) hlt hb1 (heq ▸ ha2) hc ?_, Or.inr ⟨hne, Or.inl heq⟩⟩
     rw [← segClosed_symm (toPt (s₁.bx, s₁.by_)) (toPt (s₁.ax, s₁.ay))]; exact hp
 · obtain ⟨hne, heq, hc⟩ := h128 h4
   obtain ⟨hlt, hb1⟩ := hv₁.2.2.2.2.2 hne; obtain ⟨_, hb2⟩ := hv₂.2.2.2.2.2 (heq ▸ hne)
   refine ⟨fun p hp => haux (s₁.bx, s₁.by_) (s₁.ax, s₁.ay) (s₂.bx, s₂.by_) (s₂.ax, s₂.ay) hlt hb1 (heq ▸ hb2) hc ?_, Or.inr ⟨hne, Or.inr heq⟩⟩
   rw [← segClosed_symm (toPt (s₁.bx, s₁.by_)) (toPt (s₁.ax, s₁.ay)),
    ← segClosed_symm (toPt (s₂.bx, s₂.by_)) (toPt (s₂.ax, s₂.ay))]; exact hp
def checkSSegPair (s1 s2 : SSeg) (acc : ℕ) : Option ℕ :=
 if Nat.ble (Nat.add s1.xmax 1) s2.xmin || Nat.ble (Nat.add s2.xmax 1) s1.xmin ||
  Nat.ble (Nat.add s1.ymax 1) s2.ymin || Nat.ble (Nat.add s2.ymax 1) s1.ymin then some acc
 else if Nat.beq s1.eid s2.eid then
  if Nat.beq (Nat.add s1.idx 1) s2.idx || Nat.beq (Nat.add s2.idx 1) s1.idx then
   some acc
  else
   let o1 := nOrientSign s1.ax s1.ay s1.bx s1.by_ s2.ax s2.ay
   let o2 := nOrientSign s1.ax s1.ay s1.bx s1.by_ s2.bx s2.by_
   if (Nat.beq o1 2 && Nat.beq o2 2) || (Nat.beq o1 1 && Nat.beq o2 1) then some acc
   else
    let o3 := nOrientSign s2.ax s2.ay s2.bx s2.by_ s1.ax s1.ay
    let o4 := nOrientSign s2.ax s2.ay s2.bx s2.by_ s1.bx s1.by_
    if (Nat.beq o3 2 && Nat.beq o4 2) || (Nat.beq o3 1 && Nat.beq o4 1) then some acc
    else none
 else
  let o1 := nOrientSign s1.ax s1.ay s1.bx s1.by_ s2.ax s2.ay
  let o2 := nOrientSign s1.ax s1.ay s1.bx s1.by_ s2.bx s2.by_
  if (Nat.beq o1 2 && Nat.beq o2 2) || (Nat.beq o1 1 && Nat.beq o2 1) then some acc
  else
   let o3 := nOrientSign s2.ax s2.ay s2.bx s2.by_ s1.ax s1.ay
   let o4 := nOrientSign s2.ax s2.ay s2.bx s2.by_ s1.bx s1.by_
   if (Nat.beq o3 2 && Nat.beq o4 2) || (Nat.beq o3 1 && Nat.beq o4 1) then some acc
   else if !(Nat.beq o1 0) && !(Nat.beq o2 0) && !(Nat.beq o3 0) && !(Nat.beq o4 0) then
    some (Nat.add acc 1)
   else if nSharedVertOk s1 s2 then some acc else none
lemma goodPair_of_disj {s₁ s₂ : SSeg}
 (hdisj : segClosed s₁.ptA s₁.ptB ∩ segClosed s₂.ptA s₂.ptB = ∅) :
 GoodPair s₁ s₂ ∧ pairCrossInd s₁ s₂ = 0 := by
 have hnc : ¬ SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB := not_segCross_of_disj hdisj
 constructor
 · unfold GoodPair
   split_ifs
   · exact Or.inr (Or.inr hdisj)
   · exact Or.inl ⟨hdisj, hnc⟩
 · simp [pairCrossInd, hnc]
lemma orient_same_sign_pos {ax ay bx by_ cx cy dx dy : ℕ}
 (h : ((Nat.beq (nOrientSign ax ay bx by_ cx cy) 2 && Nat.beq (nOrientSign ax ay bx by_ dx dy) 2) ||
  (Nat.beq (nOrientSign ax ay bx by_ cx cy) 1 && Nat.beq (nOrientSign ax ay bx by_ dx dy) 1)) = true) :
 0 < orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (cx, cy)) *
  orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (dx, dy)) := by
 rcases Bool.or_eq_true_iff.mp h with h2 | h1
 · rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at h2
   exact mul_pos ((nOrientSign_eq_two _ _ _ _ _ _).mp h2.1) ((nOrientSign_eq_two _ _ _ _ _ _).mp h2.2)
 · rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at h1
   exact mul_pos_of_neg_of_neg ((nOrientSign_eq_one _ _ _ _ _ _).mp h1.1)
    ((nOrientSign_eq_one _ _ _ _ _ _).mp h1.2)
lemma orient_opp_sign_neg {ax ay bx by_ cx cy dx dy : ℕ}
 (hnsame : ¬ (((Nat.beq (nOrientSign ax ay bx by_ cx cy) 2 && Nat.beq (nOrientSign ax ay bx by_ dx dy) 2) ||
  (Nat.beq (nOrientSign ax ay bx by_ cx cy) 1 && Nat.beq (nOrientSign ax ay bx by_ dx dy) 1)) = true))
 (hn0a : nOrientSign ax ay bx by_ cx cy ≠ 0)
 (hn0b : nOrientSign ax ay bx by_ dx dy ≠ 0) :
 orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (cx, cy)) *
 orient2 (toPt (ax, ay)) (toPt (bx, by_)) (toPt (dx, dy)) < 0 := by
 have ha : nOrientSign ax ay bx by_ cx cy ≤ 2 := by dsimp only [nOrientSign]; split_ifs <;> omega
 have hb : nOrientSign ax ay bx by_ dx dy ≤ 2 := by dsimp only [nOrientSign]; split_ifs <;> omega
 have hcases : (nOrientSign ax ay bx by_ cx cy = 2 ∧ nOrientSign ax ay bx by_ dx dy = 1) ∨
  (nOrientSign ax ay bx by_ cx cy = 1 ∧ nOrientSign ax ay bx by_ dx dy = 2) := by
  by_contra hc
  have : (nOrientSign ax ay bx by_ cx cy = 2 ∧ nOrientSign ax ay bx by_ dx dy = 2) ∨
   (nOrientSign ax ay bx by_ cx cy = 1 ∧ nOrientSign ax ay bx by_ dx dy = 1) := by omega
  apply hnsame
  rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simp [e1, e2]
  · simp [e1, e2]
 rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩
 · exact mul_neg_of_pos_of_neg ((nOrientSign_eq_two _ _ _ _ _ _).mp e1)
    ((nOrientSign_eq_one _ _ _ _ _ _).mp e2)
 · exact mul_neg_of_neg_of_pos ((nOrientSign_eq_one _ _ _ _ _ _).mp e1)
    ((nOrientSign_eq_two _ _ _ _ _ _).mp e2)
lemma checkSSegPair_sound {s₁ s₂ : SSeg} {acc acc' : ℕ}
 (hv₁ : s₁.Valid) (hv₂ : s₂.Valid)
 (h : checkSSegPair s₁ s₂ acc = some acc') :
 GoodPair s₁ s₂ ∧ acc' = acc + pairCrossInd s₁ s₂ := by
 dsimp only [checkSSegPair] at h
 by_cases hbox : (Nat.ble (Nat.add s₁.xmax 1) s₂.xmin || Nat.ble (Nat.add s₂.xmax 1) s₁.xmin ||
  Nat.ble (Nat.add s₁.ymax 1) s₂.ymin || Nat.ble (Nat.add s₂.ymax 1) s₁.ymin) = true
 · rw [if_pos hbox] at h
   injection h with hacc; subst hacc
   have hdisj_box : max s₁.ax s₁.bx < min s₂.ax s₂.bx ∨ max s₂.ax s₂.bx < min s₁.ax s₁.bx ∨
    max s₁.ay s₁.by_ < min s₂.ay s₂.by_ ∨ max s₂.ay s₂.by_ < min s₁.ay s₁.by_ := by
    rcases hv₁ with ⟨hx1, hx2, hy1, hy2, _, _⟩
    rcases hv₂ with ⟨gx1, gx2, gy1, gy2, _, _⟩
    rw [← hx1, ← hx2, ← hy1, ← hy2, ← gx1, ← gx2, ← gy1, ← gy2]
    simp only [Bool.or_eq_true, nat_ble_iff, Nat.add_eq] at hbox
    omega
   have ⟨hg, hi⟩ := goodPair_of_disj (segClosed_disj_of_bbox _ _ _ _ hdisj_box)
   exact ⟨hg, by omega⟩
 rw [if_neg hbox] at h
 by_cases heid : Nat.beq s₁.eid s₂.eid = true
 · rw [if_pos heid] at h
   by_cases hadj : (Nat.beq (Nat.add s₁.idx 1) s₂.idx || Nat.beq (Nat.add s₂.idx 1) s₁.idx) = true
   · rw [if_pos hadj] at h
     injection h with hacc; subst hacc
     have he : s₁.eid = s₂.eid := (nat_beq_iff _ _).mp heid
     simp only [Bool.or_eq_true, nat_beq_iff, Nat.add_eq] at hadj
     refine ⟨?_, ?_⟩
     · unfold GoodPair; rw [if_pos he]
       rcases hadj with h1 | h2
       · exact Or.inl h1
       · exact Or.inr (Or.inl h2)
     · simp [pairCrossInd, he]
   · rw [if_neg hadj] at h
     by_cases h12s : ((Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.ax s₂.ay) 2 &&
      Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.bx s₂.by_) 2) ||
      (Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.ax s₂.ay) 1 &&
       Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.bx s₂.by_) 1)) = true
     · rw [if_pos h12s] at h
       injection h with hacc; subst hacc
       have ⟨hg, hi⟩ := goodPair_of_disj (segClosed_disjoint_of_orient_pos _ _ _ _ (orient_same_sign_pos h12s))
       exact ⟨hg, by omega⟩
     · rw [if_neg h12s] at h
       by_cases h34s : ((Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.ax s₁.ay) 2 &&
        Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.bx s₁.by_) 2) ||
        (Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.ax s₁.ay) 1 &&
         Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.bx s₁.by_) 1)) = true
       · rw [if_pos h34s] at h
         injection h with hacc; subst hacc
         have ⟨hg, hi⟩ := goodPair_of_disj (segClosed_disjoint_of_orient_pos' _ _ _ _ (orient_same_sign_pos h34s))
         exact ⟨hg, by omega⟩
       · rw [if_neg h34s] at h; cases h
 · rw [if_neg heid] at h
   have hne : s₁.eid ≠ s₂.eid := fun he => heid ((nat_beq_iff _ _).mpr he)
   by_cases h12d : ((Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.ax s₂.ay) 2 &&
    Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.bx s₂.by_) 2) ||
    (Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.ax s₂.ay) 1 &&
     Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.bx s₂.by_) 1)) = true
   · rw [if_pos h12d] at h
     injection h with hacc; subst hacc
     have ⟨hg, hi⟩ := goodPair_of_disj (segClosed_disjoint_of_orient_pos _ _ _ _ (orient_same_sign_pos h12d))
     exact ⟨hg, by omega⟩
   · rw [if_neg h12d] at h
     by_cases h34d : ((Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.ax s₁.ay) 2 &&
      Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.bx s₁.by_) 2) ||
      (Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.ax s₁.ay) 1 &&
       Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.bx s₁.by_) 1)) = true
     · rw [if_pos h34d] at h
       injection h with hacc; subst hacc
       have ⟨hg, hi⟩ := goodPair_of_disj (segClosed_disjoint_of_orient_pos' _ _ _ _ (orient_same_sign_pos h34d))
       exact ⟨hg, by omega⟩
     · rw [if_neg h34d] at h
       by_cases hcr : (!(Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.ax s₂.ay) 0) &&
        !(Nat.beq (nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.bx s₂.by_) 0) &&
        !(Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.ax s₁.ay) 0) &&
        !(Nat.beq (nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.bx s₁.by_) 0)) = true
       · rw [if_pos hcr] at h
         injection h with hacc; subst hacc
         simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcr
         have hn1 : nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.ax s₂.ay ≠ 0 :=
          fun hz => by simp [(nat_beq_iff _ _).mpr hz] at hcr
         have hn2 : nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.bx s₂.by_ ≠ 0 :=
          fun hz => by simp [(nat_beq_iff _ _).mpr hz] at hcr
         have hn3 : nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.ax s₁.ay ≠ 0 :=
          fun hz => by simp [(nat_beq_iff _ _).mpr hz] at hcr
         have hn4 : nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.bx s₁.by_ ≠ 0 :=
          fun hz => by simp [(nat_beq_iff _ _).mpr hz] at hcr
         have hsc : SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB :=
          ⟨orient_opp_sign_neg h12d hn1 hn2, orient_opp_sign_neg h34d hn3 hn4⟩
         have hpair : s₁.eid ≠ s₂.eid ∧ SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB := ⟨hne, hsc⟩
         refine ⟨?_, ?_⟩
         · unfold GoodPair; rw [if_neg hne]; exact Or.inr (Or.inl hsc)
         · simp [pairCrossInd, hpair]
       · rw [if_neg hcr] at h
         by_cases hsh : nSharedVertOk s₁ s₂ = true
         · rw [if_pos hsh] at h
           injection h with hacc; subst hacc
           have hnc : ¬ SegCross s₁.ptA s₁.ptB s₂.ptA s₂.ptB := by
            intro ⟨hc1, hc2⟩
            apply hcr
            have h1 : nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.ax s₂.ay ≠ 0 := fun hz => by
             have := (nOrientSign_eq_zero _ _ _ _ _ _).mp hz
             simp [SSeg.ptA, SSeg.ptB, this] at hc1
            have h2 : nOrientSign s₁.ax s₁.ay s₁.bx s₁.by_ s₂.bx s₂.by_ ≠ 0 := fun hz => by
             have := (nOrientSign_eq_zero _ _ _ _ _ _).mp hz
             simp [SSeg.ptA, SSeg.ptB, this] at hc1
            have h3 : nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.ax s₁.ay ≠ 0 := fun hz => by
             have := (nOrientSign_eq_zero _ _ _ _ _ _).mp hz
             simp [SSeg.ptA, SSeg.ptB, this] at hc2
            have h4 : nOrientSign s₂.ax s₂.ay s₂.bx s₂.by_ s₁.bx s₁.by_ ≠ 0 := fun hz => by
             have := (nOrientSign_eq_zero _ _ _ _ _ _).mp hz
             simp [SSeg.ptA, SSeg.ptB, this] at hc2
            have bf : ∀ n : ℕ, n ≠ 0 → Nat.beq n 0 = false := fun n hn =>
             Bool.eq_false_iff.mpr fun ht => hn ((nat_beq_iff _ _).mp ht)
            simp [bf _ h1, bf _ h2, bf _ h3, bf _ h4]
           have ⟨hsub, hshv⟩ := nSharedVertOk_sound hv₁ hv₂ hsh
           refine ⟨?_, ?_⟩
           · unfold GoodPair; rw [if_neg hne]; exact Or.inr (Or.inr ⟨hnc, hsub, hshv⟩)
           · simp [pairCrossInd, hnc]
         · rw [if_neg hsh] at h; cases h
def checkCross : ℕ → BVH → BVH → ℕ → Option ℕ
 | 0, _, _, _ => none
 | _, .leaf s1, .leaf s2, acc => checkSSegPair s1 s2 acc
 | fuel + 1, a@(.leaf s1), .node bx1 bx2 by1 by2 bl br, acc =>
  if Nat.ble (Nat.add s1.xmax 1) bx1 || Nat.ble (Nat.add bx2 1) s1.xmin ||
   Nat.ble (Nat.add s1.ymax 1) by1 || Nat.ble (Nat.add by2 1) s1.ymin then some acc
  else match checkCross fuel a bl acc with
   | none => none
   | some acc' => checkCross fuel a br acc'
 | fuel + 1, .node ax1 ax2 ay1 ay2 al ar, b@(.leaf s2), acc =>
  if Nat.ble (Nat.add ax2 1) s2.xmin || Nat.ble (Nat.add s2.xmax 1) ax1 ||
   Nat.ble (Nat.add ay2 1) s2.ymin || Nat.ble (Nat.add s2.ymax 1) ay1 then some acc
  else match checkCross fuel al b acc with
   | none => none
   | some acc' => checkCross fuel ar b acc'
 | fuel + 1, a@(.node ax1 ax2 ay1 ay2 al ar), b@(.node bx1 bx2 by1 by2 bl br), acc =>
  if Nat.ble (Nat.add ax2 1) bx1 || Nat.ble (Nat.add bx2 1) ax1 ||
   Nat.ble (Nat.add ay2 1) by1 || Nat.ble (Nat.add by2 1) ay1 then some acc
  else
   let pa := Nat.add (Nat.sub ax2 ax1) (Nat.sub ay2 ay1)
   let pb := Nat.add (Nat.sub bx2 bx1) (Nat.sub by2 by1)
   if Nat.ble pb pa then
    match checkCross fuel al b acc with
    | none => none
    | some acc' => checkCross fuel ar b acc'
   else
    match checkCross fuel a bl acc with
    | none => none
    | some acc' => checkCross fuel a br acc'
noncomputable def crossSum (l₁ l₂ : List SSeg) : ℕ :=
 (l₁.map fun s₁ => (l₂.map fun s₂ => pairCrossInd s₁ s₂).sum).sum
lemma crossSum_append_left (a b c : List SSeg) :
 crossSum (a ++ b) c = crossSum a c + crossSum b c := by
 simp [crossSum, List.map_append, List.sum_append]
lemma crossSum_append_right (a b c : List SSeg) :
 crossSum a (b ++ c) = crossSum a b + crossSum a c := by
 induction a with
 | nil => simp [crossSum]
 | cons s rest ih =>
  simp only [crossSum, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
  omega
lemma crossSum_zero_of_zero {l₁ l₂ : List SSeg}
 (h : ∀ s₁ ∈ l₁, ∀ s₂ ∈ l₂, pairCrossInd s₁ s₂ = 0) :
 crossSum l₁ l₂ = 0 := by
 induction l₁ with
 | nil => simp [crossSum]
 | cons s rest ih =>
  simp only [crossSum, List.map_cons, List.sum_cons]
  have h1 : (l₂.map fun s₂ => pairCrossInd s s₂).sum = 0 := by
   apply List.sum_eq_zero
   intro x hx
   rcases List.mem_map.mp hx with ⟨s₂, hs₂, rfl⟩
   exact h s List.mem_cons_self s₂ hs₂
  have h2 : crossSum rest l₂ = 0 := ih (fun s₁ hs₁ => h s₁ (List.mem_cons_of_mem s hs₁))
  unfold crossSum at h2
  rw [h1, h2]
lemma bvh_box_disj_sound {a b : BVH}
 (hva : a.AllBoxValid) (hvb : b.AllBoxValid)
 (hsa : ∀ s ∈ a.toList, s.Valid) (hsb : ∀ s ∈ b.toList, s.Valid)
 (hdisj : (Nat.ble (Nat.add a.xmax 1) b.xmin || Nat.ble (Nat.add b.xmax 1) a.xmin ||
  Nat.ble (Nat.add a.ymax 1) b.ymin || Nat.ble (Nat.add b.ymax 1) a.ymin) = true) :
 (∀ s₁ ∈ a.toList, ∀ s₂ ∈ b.toList, GoodPair s₁ s₂) ∧ crossSum a.toList b.toList = 0 := by
 have hba := BVH.boxValid_of_allBoxValid a hva
 have hbb := BVH.boxValid_of_allBoxValid b hvb
 simp only [Bool.or_eq_true, nat_ble_iff, Nat.add_eq] at hdisj
 have hall : ∀ s₁ ∈ a.toList, ∀ s₂ ∈ b.toList, GoodPair s₁ s₂ ∧ pairCrossInd s₁ s₂ = 0 := by
  intro s₁ hs₁ s₂ hs₂
  have ⟨a1, a2, a3, a4⟩ := hba s₁ hs₁
  have ⟨b1, b2, b3, b4⟩ := hbb s₂ hs₂
  rcases hsa s₁ hs₁ with ⟨hx1, hx2, hy1, hy2, _, _⟩
  rcases hsb s₂ hs₂ with ⟨gx1, gx2, gy1, gy2, _, _⟩
  have hseg : max s₁.ax s₁.bx < min s₂.ax s₂.bx ∨ max s₂.ax s₂.bx < min s₁.ax s₁.bx ∨
   max s₁.ay s₁.by_ < min s₂.ay s₂.by_ ∨ max s₂.ay s₂.by_ < min s₁.ay s₁.by_ := by
   rw [← hx1, ← hx2, ← hy1, ← hy2, ← gx1, ← gx2, ← gy1, ← gy2]
   omega
  exact goodPair_of_disj (segClosed_disj_of_bbox _ _ _ _ hseg)
 exact ⟨fun s₁ hs₁ s₂ hs₂ => (hall s₁ hs₁ s₂ hs₂).1,
  crossSum_zero_of_zero fun s₁ hs₁ s₂ hs₂ => (hall s₁ hs₁ s₂ hs₂).2⟩
lemma checkCross_sound : ∀ (fuel : ℕ) (a b : BVH) (acc acc' : ℕ),
 a.AllBoxValid → b.AllBoxValid →
 (∀ s ∈ a.toList, s.Valid) → (∀ s ∈ b.toList, s.Valid) →
 checkCross fuel a b acc = some acc' →
 (∀ s₁ ∈ a.toList, ∀ s₂ ∈ b.toList, GoodPair s₁ s₂) ∧ acc' = acc + crossSum a.toList b.toList
 | 0, _, _, _, _, _, _, _, _, h => by simp [checkCross] at h
 | fuel + 1, .leaf s₁, .leaf s₂, acc, acc', _, _, hsa, hsb, h => by
  simp only [checkCross] at h
  have ⟨hg, hacc⟩ := checkSSegPair_sound (hsa s₁ List.mem_cons_self) (hsb s₂ List.mem_cons_self) h
  exact ⟨fun x hx y hy => by
   simp only [BVH.toList, List.mem_singleton] at hx hy; subst hx; subst hy; exact hg,
   by simp [crossSum, BVH.toList, hacc]⟩
 | fuel + 1, .leaf s₁, .node bx1 bx2 by1 by2 bl br, acc, acc', hva, hvb, hsa, hsb, h => by
  dsimp only [checkCross] at h
  split_ifs at h with hdisj
  · injection h with heq; subst heq
    have ⟨hg, hz⟩ := bvh_box_disj_sound hva hvb hsa hsb hdisj; exact ⟨hg, by omega⟩
  · cases h1 : checkCross fuel (.leaf s₁) bl acc with
    | none => simp [h1] at h
    | some acc1 =>
     simp only [h1] at h
     have ⟨hg1, ha1⟩ := checkCross_sound fuel (.leaf s₁) bl acc acc1 hva hvb.2.1 hsa (fun s hs => hsb s (List.mem_append_left _ hs)) h1
     have ⟨hg2, ha2⟩ := checkCross_sound fuel (.leaf s₁) br acc1 acc' hva hvb.2.2 hsa (fun s hs => hsb s (List.mem_append_right _ hs)) h
     exact ⟨fun x hx y hy => (List.mem_append.mp hy).elim (hg1 x hx y) (hg2 x hx y),
      by simp only [BVH.toList] at ha1 ha2 ⊢; rw [crossSum_append_right]; omega⟩
 | fuel + 1, .node ax1 ax2 ay1 ay2 al ar, .leaf s₂, acc, acc', hva, hvb, hsa, hsb, h => by
  dsimp only [checkCross] at h
  split_ifs at h with hdisj
  · injection h with heq; subst heq
    have ⟨hg, hz⟩ := bvh_box_disj_sound hva hvb hsa hsb hdisj; exact ⟨hg, by omega⟩
  · cases h1 : checkCross fuel al (.leaf s₂) acc with
    | none => simp [h1] at h
    | some acc1 =>
     simp only [h1] at h
     have ⟨hg1, ha1⟩ := checkCross_sound fuel al (.leaf s₂) acc acc1 hva.2.1 hvb (fun s hs => hsa s (List.mem_append_left _ hs)) hsb h1
     have ⟨hg2, ha2⟩ := checkCross_sound fuel ar (.leaf s₂) acc1 acc' hva.2.2 hvb (fun s hs => hsa s (List.mem_append_right _ hs)) hsb h
     exact ⟨fun x hx y hy => (List.mem_append.mp hx).elim (fun h => hg1 x h y hy) (fun h => hg2 x h y hy),
      by simp only [BVH.toList] at ha1 ha2 ⊢; rw [crossSum_append_left]; omega⟩
 | fuel + 1, .node ax1 ax2 ay1 ay2 al ar, .node bx1 bx2 by1 by2 bl br,
  acc, acc', hva, hvb, hsa, hsb, h => by
  dsimp only [checkCross] at h
  split_ifs at h with hdisj hperim
  · injection h with heq; subst heq
    have ⟨hg, hz⟩ := bvh_box_disj_sound hva hvb hsa hsb hdisj; exact ⟨hg, by omega⟩
  · cases h1 : checkCross fuel al (.node bx1 bx2 by1 by2 bl br) acc with
    | none => rw [h1] at h; cases h
    | some acc1 =>
     rw [h1] at h; dsimp only at h
     have ⟨hg1, ha1⟩ := checkCross_sound fuel al (.node bx1 bx2 by1 by2 bl br) acc acc1 hva.2.1 hvb (fun s hs => hsa s (List.mem_append_left _ hs)) hsb h1
     have ⟨hg2, ha2⟩ := checkCross_sound fuel ar (.node bx1 bx2 by1 by2 bl br) acc1 acc' hva.2.2 hvb (fun s hs => hsa s (List.mem_append_right _ hs)) hsb h
     exact ⟨fun x hx y hy => (List.mem_append.mp hx).elim (fun h => hg1 x h y hy) (fun h => hg2 x h y hy),
      by simp only [BVH.toList] at ha1 ha2 ⊢; rw [crossSum_append_left]; omega⟩
  · cases h1 : checkCross fuel (.node ax1 ax2 ay1 ay2 al ar) bl acc with
    | none => rw [h1] at h; cases h
    | some acc1 =>
     rw [h1] at h; dsimp only at h
     have ⟨hg1, ha1⟩ := checkCross_sound fuel (.node ax1 ax2 ay1 ay2 al ar) bl acc acc1 hva hvb.2.1 hsa (fun s hs => hsb s (List.mem_append_left _ hs)) h1
     have ⟨hg2, ha2⟩ := checkCross_sound fuel (.node ax1 ax2 ay1 ay2 al ar) br acc1 acc' hva hvb.2.2 hsa (fun s hs => hsb s (List.mem_append_right _ hs)) h
     exact ⟨fun x hx y hy => (List.mem_append.mp hy).elim (hg1 x hx y) (hg2 x hx y),
      by simp only [BVH.toList] at ha1 ha2 ⊢; rw [crossSum_append_right]; omega⟩
def checkSelf : BVH → ℕ → Option ℕ
 | .leaf _, acc => some acc
 | .node _ _ _ _ l r, acc =>
  match checkSelf l acc with
  | none => none
  | some acc1 =>
   match checkSelf r acc1 with
   | none => none
   | some acc2 => checkCross 60 l r acc2
noncomputable def listSelfCross : List SSeg → ℕ
 | [] => 0
 | s :: rest => (rest.map (pairCrossInd s)).sum + listSelfCross rest
lemma listSelfCross_append (l₁ l₂ : List SSeg) :
 listSelfCross (l₁ ++ l₂) = listSelfCross l₁ + listSelfCross l₂ + crossSum l₁ l₂ := by
 induction l₁ with
 | nil => simp [listSelfCross, crossSum]
 | cons s rest ih =>
  have hη : (l₂.map fun s₂ => pairCrossInd s s₂) = l₂.map (pairCrossInd s) := rfl
  simp only [List.cons_append, listSelfCross, crossSum, List.map_append, List.sum_append,
   List.map_cons, List.sum_cons, hη] at ih ⊢; omega
lemma listSelfCross_perm {l₁ l₂ : List SSeg} (h : l₁.Perm l₂) : listSelfCross l₁ = listSelfCross l₂ := by
 induction h with
 | nil => rfl
 | cons x h ih => simp only [listSelfCross, (h.map _).sum_eq, ih]
 | swap x y l => simp only [listSelfCross, List.map_cons, List.sum_cons, pairCrossInd_symm y x]; omega
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma crossSum_self_eq_two_mul (l : List SSeg) : crossSum l l = 2 * listSelfCross l := by
 induction l with
 | nil => simp [crossSum, listSelfCross]
 | cons s rest ih =>
  have hrow : ∀ xs : List SSeg,
   (xs.map fun x => pairCrossInd x s + (rest.map fun y => pairCrossInd x y).sum).sum =
   (xs.map fun x => pairCrossInd x s).sum + (xs.map fun x => (rest.map fun y => pairCrossInd x y).sum).sum := by
   intro xs; induction xs with | nil => simp | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega
  have hsym : (rest.map fun x => pairCrossInd x s).sum = (rest.map (pairCrossInd s)).sum := by congr 1; exact List.map_congr_left fun x _ => pairCrossInd_symm x s
  have hη : (rest.map fun s₂ => pairCrossInd s s₂) = rest.map (pairCrossInd s) := rfl
  simp only [listSelfCross, crossSum, List.map_cons, List.sum_cons] at ih ⊢
  rw [hrow rest, pairCrossInd_self, hsym, hη]; omega
lemma checkSelf_sound : ∀ (t : BVH) (acc acc' : ℕ),
 t.AllBoxValid → (∀ s ∈ t.toList, s.Valid) → checkSelf t acc = some acc' →
 t.toList.Pairwise GoodPair ∧ acc' = acc + listSelfCross t.toList
 | .leaf s, acc, acc', _, _, h => by
  simp only [checkSelf, Option.some.injEq] at h; subst h
  exact ⟨List.pairwise_singleton _ _, by simp [BVH.toList, listSelfCross]⟩
 | .node _ _ _ _ l r, acc, acc', hv, hs, h => by
  dsimp only [checkSelf] at h
  cases h1 : checkSelf l acc with
  | none => simp [h1] at h
  | some acc1 =>
   simp only [h1] at h
   cases h2 : checkSelf r acc1 with
   | none => simp [h2] at h
   | some acc2 =>
    simp only [h2] at h
    have hsl : ∀ s ∈ l.toList, s.Valid := fun s hm => hs s (List.mem_append_left _ hm)
    have hsr : ∀ s ∈ r.toList, s.Valid := fun s hm => hs s (List.mem_append_right _ hm)
    have ⟨hpl, hal⟩ := checkSelf_sound l acc acc1 hv.2.1 hsl h1
    have ⟨hpr, har⟩ := checkSelf_sound r acc1 acc2 hv.2.2 hsr h2
    have ⟨hgc, hac⟩ := checkCross_sound 60 l r acc2 acc' hv.2.1 hv.2.2 hsl hsr h
    exact ⟨by simp only [BVH.toList, List.pairwise_append]; exact ⟨hpl, hpr, hgc⟩,
     by simp only [BVH.toList, listSelfCross_append]; omega⟩
def checkVertBVH (w vx vy : ℕ) : BVH → Bool
 | .leaf s =>
  if Nat.ble (Nat.add s.xmax 1) vx || Nat.ble (Nat.add vx 1) s.xmin ||
   Nat.ble (Nat.add s.ymax 1) vy || Nat.ble (Nat.add vy 1) s.ymin then true
  else if Nat.beq w s.vu || Nat.beq w s.vv then true
  else !(Nat.beq (nOrientSign s.ax s.ay s.bx s.by_ vx vy) 0)
 | .node x1 x2 y1 y2 l r =>
  if Nat.ble (Nat.add x2 1) vx || Nat.ble (Nat.add vx 1) x1 ||
   Nat.ble (Nat.add y2 1) vy || Nat.ble (Nat.add vy 1) y1 then true
  else checkVertBVH w vx vy l && checkVertBVH w vx vy r
lemma checkVertBVH_sound (w vx vy : ℕ) : ∀ (t : BVH),
 t.AllBoxValid → (∀ s ∈ t.toList, s.Valid) → checkVertBVH w vx vy t = true →
 ∀ s ∈ t.toList, w ≠ s.vu → w ≠ s.vv → toPt (vx, vy) ∉ segClosed s.ptA s.ptB
 | .leaf s, _, hs, h, s', hs', hne1, hne2 => by
  simp only [BVH.toList, List.mem_singleton] at hs'; rcases hs' with rfl
  have hsv := hs s' List.mem_cons_self; unfold checkVertBVH at h
  split_ifs at h with hbox hep
  · rcases hsv with ⟨hx1, hx2, hy1, hy2, _, _⟩
    simp only [Bool.or_eq_true, nat_ble_iff, Nat.add_eq] at hbox
    exact pt_not_mem_segClosed_of_bbox (s'.ax, s'.ay) (s'.bx, s'.by_) (vx, vy) (by rw [← hx1, ← hx2, ← hy1, ← hy2]; omega)
  · exfalso; simp only [Bool.or_eq_true, nat_beq_iff] at hep; exact hep.elim hne1 hne2
  · exact pt_not_mem_segClosed_of_orient_ne _ _ _ fun hz => by
     have h0 := (nOrientSign_eq_zero _ _ _ _ _ _).mpr hz; simp [(nat_beq_iff _ _).mpr h0] at h
 | .node x1 x2 y1 y2 l r, hv, hs, h, s, hmem, hne1, hne2 => by
  dsimp only [checkVertBVH] at h
  split_ifs at h with hbox
  · have ⟨h1, h2, h3, h4⟩ := hv.1 s hmem; rcases hs s hmem with ⟨hx1, hx2, hy1, hy2, _, _⟩
    simp only [BVH.xmin, BVH.xmax, BVH.ymin, BVH.ymax] at h1 h2 h3 h4
    simp only [Bool.or_eq_true, nat_ble_iff, Nat.add_eq] at hbox
    exact pt_not_mem_segClosed_of_bbox (s.ax, s.ay) (s.bx, s.by_) (vx, vy) (by rw [← hx1, ← hx2, ← hy1, ← hy2]; omega)
  · rw [Bool.and_eq_true] at h
    rcases List.mem_append.mp hmem with hml | hmr
    · exact checkVertBVH_sound w vx vy l hv.2.1 (fun x hx => hs x (List.mem_append_left _ hx)) h.1 s hml hne1 hne2
    · exact checkVertBVH_sound w vx vy r hv.2.2 (fun x hx => hs x (List.mem_append_right _ hx)) h.2 s hmr hne1 hne2
def checkAllVerts (t : BVH) : ℕ → List (ℕ × ℕ) → Bool
 | _, [] => true
 | w, (vx, vy) :: rest => checkVertBVH w vx vy t && checkAllVerts t (Nat.add w 1) rest
lemma checkAllVerts_sound (t : BVH) : ∀ (base : ℕ) (vs : List (ℕ × ℕ)),
 t.AllBoxValid → (∀ s ∈ t.toList, s.Valid) → checkAllVerts t base vs = true →
 ∀ (k : ℕ) (hk : k < vs.length), ∀ s ∈ t.toList, base + k ≠ s.vu → base + k ≠ s.vv →
  toPt vs[k] ∉ segClosed s.ptA s.ptB
 | _, [], _, _, _, k, hk => by simp at hk
 | base, (vx, vy) :: rest, hv, hs, h, k, hk => by
  unfold checkAllVerts at h; rw [Bool.and_eq_true] at h
  cases k with
  | zero => exact fun s hsm h1 h2 => by simpa using checkVertBVH_sound base vx vy t hv hs h.1 s hsm h1 h2
  | succ m =>
   intro s hsm h1 h2
   have hadd : Nat.add base 1 + m = base + (m + 1) := by simp only [Nat.add_eq]; omega
   exact checkAllVerts_sound t (Nat.add base 1) rest hv hs h.2 m (by simp at hk ⊢; omega) s hsm
    (by rw [hadd]; exact h1) (by rw [hadd]; exact h2)
def lookupEdgeAux (u v : ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → List (ℕ × ℕ)
 | [] => []
 | (u', v', pts) :: rest =>
  if Nat.beq u u' && Nat.beq v v' then pts else lookupEdgeAux u v rest
def lookupEdge (u v : ℕ) : List (ℕ × ℕ) := lookupEdgeAux u v q7Edges
def rawEdgePts (u v : ℕ) : List (ℕ × ℕ) :=
 if Nat.ble (Nat.add u 1) v then lookupEdge u v else (lookupEdge v u).reverse
def checkSlopesPair (px py : ℕ) : List (ℕ × ℕ) → Bool
 | [] => true
 | q :: rest =>
  let sq := Nat.ble (Nat.add px 1) q.1
  rest.all (fun r =>
   let sr := Nat.ble (Nat.add px 1) r.1
   if sq == sr then !(Nat.beq (nOrientSign px py q.1 q.2 r.1 r.2) 0) else true) &&
  checkSlopesPair px py rest
def checkOneVertExits (u : ℕ) : Bool :=
 let pu := vertPt u
 let exits := (nbrs u).map (fun v => (rawEdgePts u v).getD 1 (0, 0))
 let rdeg := exits.countP (fun q => Nat.ble (Nat.add pu.1 1) q.1)
 let ldeg := exits.countP (fun q => Nat.ble (Nat.add q.1 1) pu.1)
 ((Nat.beq ldeg 3 && Nat.beq rdeg 4) || (Nat.beq ldeg 4 && Nat.beq rdeg 3)) &&
 checkSlopesPair pu.1 pu.2 exits
def checkAllVertExits : List ℕ → Bool
 | [] => true
 | u :: rest => checkOneVertExits u && checkAllVertExits rest
def runBVHCheck : Option ℕ :=
 match buildBVH 25 (allSegsAux 0 q7Edges) with
 | none => none
 | some t =>
  if checkAllVerts t 0 q7Verts then checkSelf t 0 else none
lemma check_verts_len : q7Verts.length = 128 := by rfl
set_option maxRecDepth 20000 in
lemma check_verts_distinct : allDistinctPts q7Verts = true := by rfl
set_option maxRecDepth 20000 in
lemma check_edges_keys : q7Edges.map (fun e => (e.1, e.2.1)) = canonicalQ7EdgePairs := by rfl
set_option maxRecDepth 20000 in
lemma check_edges_ok : checkAllEdges q7Edges = true := by rfl
def checkOneVertExitsWith (es : List (ℕ × ℕ × List (ℕ × ℕ))) (u : ℕ) : Bool :=
 let pu := vertPt u
 let exits := (nbrs u).map (fun v =>
  (if Nat.ble (Nat.add u 1) v then lookupEdgeAux u v es else (lookupEdgeAux v u es).reverse).getD 1 (0, 0))
 let rdeg := exits.countP (fun q => Nat.ble (Nat.add pu.1 1) q.1)
 let ldeg := exits.countP (fun q => Nat.ble (Nat.add q.1 1) pu.1)
 ((Nat.beq ldeg 3 && Nat.beq rdeg 4) || (Nat.beq ldeg 4 && Nat.beq rdeg 3)) &&
 checkSlopesPair pu.1 pu.2 exits
def checkAllVertExitsWith (es : List (ℕ × ℕ × List (ℕ × ℕ))) : List ℕ → Bool
 | [] => true
 | u :: rest => checkOneVertExitsWith es u && checkAllVertExitsWith es rest
lemma checkAllVertExitsWith_eq : ∀ L, checkAllVertExitsWith q7Edges L = checkAllVertExits L
 | [] => rfl
 | u :: rest => congrArg (checkOneVertExits u && ·) (checkAllVertExitsWith_eq rest)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma check_vert_exits_with_ok : checkAllVertExitsWith q7Edges (List.range 128) = true := by rfl
lemma check_vert_exits_ok : checkAllVertExits (List.range 128) = true := by rw [← checkAllVertExitsWith_eq]; exact check_vert_exits_with_ok
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma check_bvh_ok : runBVHCheck = some 1744 := by rfl
lemma q7Verts_nodup : q7Verts.Nodup :=
 allDistinctPts_nodup q7Verts check_verts_distinct
lemma vertPt_eq_getElem {u : ℕ} (hu : u < 128) :
 vertPt u = q7Verts[u]'(by rw [check_verts_len]; exact hu) := by
 unfold vertPt
 simp [check_verts_len, hu]
lemma vertPt_inj {u v : ℕ} (hu : u < 128) (hv : v < 128) (h : vertPt u = vertPt v) : u = v := by
 rw [vertPt_eq_getElem hu, vertPt_eq_getElem hv] at h
 exact (List.Nodup.getElem_inj_iff q7Verts_nodup).mp h
lemma q7Pos_inj : Function.Injective q7Pos := by
 intro u v h
 exact vToNat_inj (vertPt_inj (vToNat_lt u) (vToNat_lt v) (toPt_inj h))
lemma q7Edges_keys_nodup : (q7Edges.map fun e => (e.1, e.2.1)).Nodup := by
 rw [check_edges_keys]
 exact canonicalQ7EdgePairs_nodup
lemma lookupEdgeAux_getElem : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ)))
 (_ : (L.map fun e => (e.1, e.2.1)).Nodup) (i : ℕ) (hi : i < L.length),
 lookupEdgeAux L[i].1 L[i].2.1 L = L[i].2.2
 | [], _, _, hi => by simp at hi
 | (u, v, pts) :: rest, hnd, i, hi => by
  simp only [List.map_cons, List.nodup_cons] at hnd
  cases i with
  | zero =>
   simp only [List.getElem_cons_zero, lookupEdgeAux]
   have hu : Nat.beq u u = true := (nat_beq_iff u u).mpr rfl
   have hv : Nat.beq v v = true := (nat_beq_iff v v).mpr rfl
   rw [hu, hv]; rfl
  | succ k =>
   have hk : k < rest.length := by simp at hi; omega
   simp only [List.getElem_cons_succ, lookupEdgeAux]
   have hmem : (rest[k].1, rest[k].2.1) ∈ rest.map fun e => (e.1, e.2.1) :=
    List.mem_map.mpr ⟨rest[k], List.getElem_mem hk, rfl⟩
   have hne : (rest[k].1, rest[k].2.1) ≠ (u, v) := fun heq => hnd.1 (heq ▸ hmem)
   have hcond : (Nat.beq rest[k].1 u && Nat.beq rest[k].2.1 v) = false := by
    rw [Bool.eq_false_iff]
    intro ht
    rw [Bool.and_eq_true, nat_beq_iff, nat_beq_iff] at ht
    exact hne (Prod.ext ht.1 ht.2)
   rw [hcond]
   exact lookupEdgeAux_getElem rest hnd.2 k hk
lemma edge_isQ7Edge (i : Fin q7Edges.length) :
 isQ7Edge q7Edges[i.1].1 q7Edges[i.1].2.1 := by
 have hmem : (q7Edges[i.1].1, q7Edges[i.1].2.1) ∈ q7Edges.map fun e => (e.1, e.2.1) :=
  List.mem_map.mpr ⟨q7Edges[i.1], List.getElem_mem i.2, rfl⟩
 rw [check_edges_keys] at hmem
 exact (mem_canonicalQ7EdgePairs_iff _ _).mp hmem
lemma lookupEdge_getElem (i : Fin q7Edges.length) :
 lookupEdge q7Edges[i.1].1 q7Edges[i.1].2.1 = q7Edges[i.1].2.2 :=
 lookupEdgeAux_getElem q7Edges q7Edges_keys_nodup i.1 i.2
lemma exists_unique_edge_of_isQ7Edge {a b : ℕ} (h : isQ7Edge a b) :
 ∃! i : Fin q7Edges.length, q7Edges[i.1].1 = a ∧ q7Edges[i.1].2.1 = b := by
 have hmem : (a, b) ∈ q7Edges.map fun e => (e.1, e.2.1) := by rw [check_edges_keys]; exact (mem_canonicalQ7EdgePairs_iff a b).mpr h
 rcases List.mem_map.mp hmem with ⟨e, he, hpair⟩
 rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
 refine ⟨⟨i, hi⟩, Prod.mk.inj hpair, ?_⟩
 rintro ⟨j, hj⟩ ⟨hj1, hj2⟩
 apply Fin.ext
 have hmap_eq : (q7Edges.map fun e => (e.1, e.2.1))[j]'(by simp [hj]) =
  (q7Edges.map fun e => (e.1, e.2.1))[i]'(by simp [hi]) := by
  simp only [List.getElem_map]
  exact Prod.ext (hj1.trans (Prod.mk.inj hpair).1.symm) (hj2.trans (Prod.mk.inj hpair).2.symm)
 exact (List.Nodup.getElem_inj_iff q7Edges_keys_nodup).mp hmap_eq
lemma checkOneEdge_len {u v : ℕ} {pts : List (ℕ × ℕ)} (h : checkOneEdge u v pts = true) :
 2 ≤ pts.length := by
 cases pts with
 | nil => simp [checkOneEdge] at h
 | cons _ t => cases t with | nil => simp [checkOneEdge] at h | cons _ _ => simp
lemma checkOneEdge_props {u v : ℕ} {pts : List (ℕ × ℕ)} (h : checkOneEdge u v pts = true) :
 2 ≤ pts.length ∧
 pts.head (by have := checkOneEdge_len h; intro h0; simp [h0] at this) = vertPt u ∧
 pts.reverse.head (by have := checkOneEdge_len h; intro h0; simp [List.reverse_eq_nil_iff.mp h0] at this) = vertPt v ∧
 (∀ i (hi : i + 1 < pts.length), pts[i] ≠ pts[i + 1]) ∧
 (∀ i (hi : i + 2 < pts.length),
  SegMeetAt (toPt pts[i]) (toPt pts[i + 1]) (toPt pts[i + 1]) (toPt pts[i + 2]) (toPt pts[i + 1])) ∧
 (pts[1]'(by have := checkOneEdge_len h; omega)).1 ≠ (vertPt u).1 ∧
 (pts.reverse[1]'(by have := checkOneEdge_len h; simp; omega)).1 ≠ (vertPt v).1 ∧
 xor (vertSign u) (decide ((vertPt u).1 < (pts[1]'(by have := checkOneEdge_len h; omega)).1)) =
  !(xor (vertSign v) (decide ((vertPt v).1 < (pts.reverse[1]'(by have := checkOneEdge_len h; simp; omega)).1))) := by
 cases pts with
 | nil => simp [checkOneEdge] at h
 | cons p0 tail =>
  cases tail with
  | nil => simp [checkOneEdge] at h
  | cons p1 rest =>
   dsimp only [checkOneEdge] at h
   rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at h
   rcases h with ⟨⟨⟨⟨⟨⟨h0, hlast⟩, hne⟩, hconsec⟩, hdx1⟩, hdx2⟩, hsc⟩
   have hlen : 2 ≤ (p0 :: p1 :: rest).length := by simp
   have hrev_len : 2 ≤ (p0 :: p1 :: rest).reverse.length := by simp
   have hget0 : (p0 :: p1 :: rest).reverse.getD 0 (0, 0) = (p0 :: p1 :: rest).reverse.head (by simp) := by rw [List.getD_eq_getElem _ _ (by omega), List.head_eq_getElem_zero]
   have hget1 : (p0 :: p1 :: rest).reverse.getD 1 (0, 0) = (p0 :: p1 :: rest).reverse[1]'(by omega) := by rw [List.getD_eq_getElem _ _ (by omega)]
   refine ⟨hlen, (ptEq_iff _ _).mp h0, by rw [← hget0]; exact (ptEq_iff _ _).mp hlast,
    segNeList_sound _ hne, consecMeetList_sound _ hconsec, ?_, ?_, ?_⟩
   · intro heq; dsimp at heq; rw [(nat_beq_iff _ _).mpr heq] at hdx1; cases hdx1
   · intro heq; rw [← hget1] at heq; rw [(nat_beq_iff _ _).mpr heq] at hdx2; cases hdx2
   · have hble_dec : ∀ a b : ℕ, Nat.ble (Nat.add a 1) b = decide (a < b) := fun a b => by
      cases h1 : decide (a < b) with
      | true => exact (nat_ble_iff _ _).mpr (by have := of_decide_eq_true h1; simp only [Nat.add_eq]; omega)
      | false =>
       exact Bool.eq_false_iff.mpr fun ht => by
        have hge := of_decide_eq_false h1
        have hle := (nat_ble_iff _ _).mp ht; simp only [Nat.add_eq] at hle; omega
     rw [hget1, hble_dec, hble_dec] at hsc; exact beq_iff_eq.mp hsc
lemma edge_checkOneEdge (i : Fin q7Edges.length) :
 checkOneEdge q7Edges[i.1].1 q7Edges[i.1].2.1 q7Edges[i.1].2.2 = true :=
 checkAllEdges_mem q7Edges check_edges_ok q7Edges[i.1] (List.getElem_mem i.2)
def rawSegs : List SSeg := allSegsAux 0 q7Edges
def edgeSegs (i : Fin q7Edges.length) : List SSeg :=
 edgeToSegs i.1 q7Edges[i.1].1 q7Edges[i.1].2.1 0 q7Edges[i.1].2.2
lemma rawSegs_eq_flatMap :
 rawSegs = (List.finRange q7Edges.length).flatMap edgeSegs := by
 unfold rawSegs
 rw [allSegsAux_eq_flatMap 0 q7Edges]
 have hrange : List.range q7Edges.length = (List.finRange q7Edges.length).map Fin.val := by refine List.ext_getElem (by simp) fun i hi _ => by simp
 rw [hrange, List.flatMap_map]
 refine List.flatMap_congr fun i _ => ?_
 simp only [List.getElem?_eq_getElem i.2, Nat.zero_add, edgeSegs]
lemma edgeSegs_valid (i : Fin q7Edges.length) : ∀ s ∈ edgeSegs i, s.Valid := by
 intro s hs
 rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
 have hlen := edgeToSegs_length i.1 q7Edges[i.1].1 q7Edges[i.1].2.1 0 q7Edges[i.1].2.2
 have hk' : k + 1 < q7Edges[i.1].2.2.length := by
  unfold edgeSegs at hk; rw [hlen] at hk
  have h2 := (checkOneEdge_props (edge_checkOneEdge i)).1
  omega
 have heq := edgeToSegs_getElem i.1 q7Edges[i.1].1 q7Edges[i.1].2.1 0 q7Edges[i.1].2.2 k hk'
 change (edgeToSegs i.1 q7Edges[i.1].1 q7Edges[i.1].2.1 0 q7Edges[i.1].2.2)[k]'(by rw [hlen]; omega) |>.Valid
 rw [heq]
 have hbox := mkSSeg_box i.1 (0 + k) (if 0 + k = 0 then q7Edges[i.1].1 else 128)
  (if k + 2 = q7Edges[i.1].2.2.length then q7Edges[i.1].2.1 else 128)
  q7Edges[i.1].2.2[k].1 q7Edges[i.1].2.2[k].2 q7Edges[i.1].2.2[k + 1].1 q7Edges[i.1].2.2[k + 1].2
 have ⟨hu_lt, hv_lt, _⟩ := edge_isQ7Edge i
 have ⟨hlen2, hhead, hlast, _⟩ := checkOneEdge_props (edge_checkOneEdge i)
 refine ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2, ?_, ?_⟩
 · intro hne
   dsimp only [mkSSeg] at hne ⊢
   split_ifs at hne ⊢ with hk0
   · have hk0' : k = 0 := by omega
     subst hk0'
     refine ⟨hu_lt, ?_⟩
     rw [← hhead, List.head_eq_getElem_zero]
   · exact absurd rfl hne
 · intro hne
   dsimp only [mkSSeg] at hne ⊢
   split_ifs at hne ⊢ with hkl
   · refine ⟨hv_lt, ?_⟩
     have hne_rev : q7Edges[i.1].2.2.reverse ≠ [] := by
      intro h0
      have h1 : q7Edges[i.1].2.2 = [] := by simpa using h0
      rw [h1] at hlen2; simp at hlen2
     have hlast_idx : q7Edges[i.1].2.2[k + 1]'(by omega) =
      q7Edges[i.1].2.2.reverse.head hne_rev := by
      rw [List.head_eq_getElem_zero, List.getElem_reverse]
      congr 1; omega
     rw [← hlast, ← hlast_idx]
   · exact absurd rfl hne
lemma rawSegs_valid : ∀ s ∈ rawSegs, s.Valid := by
 rw [rawSegs_eq_flatMap]
 intro s hs
 rcases List.mem_flatMap.mp hs with ⟨i, _, hi⟩
 exact edgeSegs_valid i s hi
lemma rawSegs_master :
 rawSegs.Pairwise GoodPair ∧
 listSelfCross rawSegs = 1744 ∧
 (∀ (w : ℕ), w < 128 → ∀ s ∈ rawSegs, w ≠ s.vu → w ≠ s.vv →
  toPt (vertPt w) ∉ segClosed s.ptA s.ptB) := by
 have hbvh := check_bvh_ok
 unfold runBVHCheck at hbvh
 cases hbuild : buildBVH 25 (allSegsAux 0 q7Edges) with
 | none => simp [hbuild] at hbvh
 | some t =>
  simp only [hbuild] at hbvh
  have ⟨hperm, hboxv⟩ := buildBVH_sound 25 rawSegs t hbuild
  have ht_valid : ∀ s ∈ t.toList, s.Valid := fun s hs => rawSegs_valid s (hperm.subset hs)
  by_cases hverts : checkAllVerts t 0 q7Verts = true
  · rw [if_pos hverts] at hbvh
    have ⟨ht_pw, hcnt⟩ := checkSelf_sound t 0 1744 hboxv ht_valid hbvh
    have hpw : rawSegs.Pairwise GoodPair :=
     (List.Perm.pairwise_iff (fun {_ _} h => h.symm) hperm).mp ht_pw
    have hsc : listSelfCross rawSegs = 1744 := by rw [← listSelfCross_perm hperm]; omega
    have hav : ∀ (w : ℕ) (hw : w < 128), ∀ s ∈ rawSegs, w ≠ s.vu → w ≠ s.vv →
     toPt (vertPt w) ∉ segClosed s.ptA s.ptB := by
     intro w hw s hs hne1 hne2
     rw [vertPt_eq_getElem hw]
     exact checkAllVerts_sound t 0 q7Verts hboxv ht_valid hverts w
      (by rw [check_verts_len]; exact hw) s (hperm.symm.subset hs) (by omega) (by omega)
    exact ⟨hpw, hsc, hav⟩
  · rw [if_neg hverts] at hbvh; cases hbvh
lemma pairwise_of_flatMap {α β : Type} {R : β → β → Prop} (hsym : ∀ {x y}, R x y → R y x)
 {xs : List α} {f : α → List β} (h : (xs.flatMap f).Pairwise R) :
 (∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → ∀ a ∈ f xs[i], ∀ b ∈ f xs[j], R a b) ∧
 (∀ (i : ℕ) (hi : i < xs.length), (f xs[i]).Pairwise R) := by
 induction xs with
 | nil => exact ⟨fun _ _ hi => by simp at hi, fun _ hi => by simp at hi⟩
 | cons x rest ih =>
  simp only [List.flatMap_cons, List.pairwise_append] at h
  have ⟨hdiff, hsame⟩ := ih h.2.1
  refine ⟨fun i j hi hj hne a ha b hb => ?_, fun i hi => by cases i with | zero => simpa using h.1 | succ i' => exact hsame i' (by simp at hi; omega)⟩
  cases i with
  | zero => cases j with
   | zero => exact absurd rfl hne
   | succ j' =>
    simp only [List.getElem_cons_zero] at ha; simp only [List.getElem_cons_succ] at hb
    have hj' : j' < rest.length := by simp at hj; omega
    exact h.2.2 a ha b (List.mem_flatMap.mpr ⟨rest[j']'hj', List.getElem_mem hj', hb⟩)
  | succ i' => cases j with
   | zero =>
    simp only [List.getElem_cons_succ] at ha; simp only [List.getElem_cons_zero] at hb
    have hi' : i' < rest.length := by simp at hi; omega
    exact hsym (h.2.2 b hb a (List.mem_flatMap.mpr ⟨rest[i']'hi', List.getElem_mem hi', ha⟩))
   | succ j' =>
    simp only [List.getElem_cons_succ] at ha hb
    exact hdiff i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega) a ha b hb
lemma pairwise_flatMap_finRange {β : Type} {R : β → β → Prop}
 (hsym : ∀ {x y}, R x y → R y x) {n : ℕ} {f : Fin n → List β}
 (h : ((List.finRange n).flatMap f).Pairwise R) :
 (∀ e₁ e₂ : Fin n, e₁ ≠ e₂ → ∀ a ∈ f e₁, ∀ b ∈ f e₂, R a b) ∧ (∀ e : Fin n, (f e).Pairwise R) := by
 have ⟨hdiff, hsame⟩ := pairwise_of_flatMap hsym h
 have hget : ∀ e : Fin n, (List.finRange n)[e.1]'(by rw [List.length_finRange]; exact e.2) = e := fun e => Fin.ext (by simp)
 exact ⟨fun e₁ e₂ hne a ha b hb => hdiff e₁.1 e₂.1 (by simp) (by simp) (fun heq => hne (Fin.ext heq))
  a (by rw [hget]; exact ha) b (by rw [hget]; exact hb),
  fun e => by simpa only [hget e] using hsame e.1 (by simp)⟩
lemma goodPair_edgeSegs_diff {e₁ e₂ : Fin q7Edges.length} (hne : e₁ ≠ e₂)
 {s₁ s₂ : SSeg} (hs₁ : s₁ ∈ edgeSegs e₁) (hs₂ : s₂ ∈ edgeSegs e₂) :
 GoodPair s₁ s₂ := by
 have hpw := rawSegs_master.1
 rw [rawSegs_eq_flatMap] at hpw
 exact (pairwise_flatMap_finRange (fun h => h.symm) hpw).1 e₁ e₂ hne s₁ hs₁ s₂ hs₂
lemma goodPair_edgeSegs_same (e : Fin q7Edges.length) :
 (edgeSegs e).Pairwise GoodPair := by
 have hpw := rawSegs_master.1
 rw [rawSegs_eq_flatMap] at hpw
 exact (pairwise_flatMap_finRange (fun h => h.symm) hpw).2 e
def q7Pts (d : (hypercube 7).Dart) : List Pt :=
 (rawEdgePts (vToNat d.fst) (vToNat d.snd)).map toPt
lemma rawEdgePts_symm {u v : ℕ} (hne : u ≠ v) :
 rawEdgePts v u = (rawEdgePts u v).reverse := by
 unfold rawEdgePts
 by_cases hlt : u < v
 · have h1 : Nat.ble (Nat.add u 1) v = true := (nat_ble_iff _ _).mpr (by simp only [Nat.add_eq]; omega)
   have h2 : Nat.ble (Nat.add v 1) u = false := Bool.eq_false_iff.mpr fun ht => by
    have := (nat_ble_iff _ _).mp ht; simp only [Nat.add_eq] at this; omega
   simp [h1, h2]
 · have hlt' : v < u := by omega
   have h1 : Nat.ble (Nat.add v 1) u = true := (nat_ble_iff _ _).mpr (by simp only [Nat.add_eq]; omega)
   have h2 : Nat.ble (Nat.add u 1) v = false := Bool.eq_false_iff.mpr fun ht => by
    have := (nat_ble_iff _ _).mp ht; simp only [Nat.add_eq] at this; omega
   simp [h1, h2]
lemma q7Pts_symm (d : (hypercube 7).Dart) : q7Pts d.symm = (q7Pts d).reverse := by
 unfold q7Pts
 have hne : vToNat d.fst ≠ vToNat d.snd := fun h =>
  (hypercube 7).ne_of_adj d.adj (vToNat_inj h)
 change (rawEdgePts (vToNat d.snd) (vToNat d.fst)).map toPt =
  ((rawEdgePts (vToNat d.fst) (vToNat d.snd)).map toPt).reverse
 rw [rawEdgePts_symm hne, List.map_reverse]
lemma dart_canon_edge (d : (hypercube 7).Dart) :
 ∃ (e : Fin q7Edges.length),
  (q7Edges[e.1].1 = vToNat d.fst ∧ q7Edges[e.1].2.1 = vToNat d.snd ∧
   q7Pts d = q7Edges[e.1].2.2.map toPt) ∨
  (q7Edges[e.1].1 = vToNat d.snd ∧ q7Edges[e.1].2.1 = vToNat d.fst ∧
   q7Pts d = q7Edges[e.1].2.2.reverse.map toPt) := by
 rcases (adj_iff_isQ7Edge d.fst d.snd).mp d.adj with hf | hb
 · obtain ⟨e, ⟨he1, he2⟩, _⟩ := exists_unique_edge_of_isQ7Edge hf
   refine ⟨e, Or.inl ⟨he1, he2, ?_⟩⟩
   have hlt : vToNat d.fst < vToNat d.snd := isQ7Edge_lt hf
   have hble : Nat.ble (Nat.add (vToNat d.fst) 1) (vToNat d.snd) = true :=
    (nat_ble_iff _ _).mpr (by simp only [Nat.add_eq]; omega)
   unfold q7Pts rawEdgePts
   rw [if_pos hble, ← he1, ← he2, lookupEdge_getElem e]
 · obtain ⟨e, ⟨he1, he2⟩, _⟩ := exists_unique_edge_of_isQ7Edge hb
   refine ⟨e, Or.inr ⟨he1, he2, ?_⟩⟩
   have hlt : vToNat d.snd < vToNat d.fst := isQ7Edge_lt hb
   have hble : Nat.ble (Nat.add (vToNat d.fst) 1) (vToNat d.snd) = false :=
    Bool.eq_false_iff.mpr fun ht => by
     have := (nat_ble_iff _ _).mp ht; simp only [Nat.add_eq] at this; omega
   unfold q7Pts rawEdgePts
   simp only [hble, Bool.false_eq_true, ↓reduceIte]
   rw [← he1, ← he2, lookupEdge_getElem e]
lemma dart_seg_corresp (d : (hypercube 7).Dart) (e : Fin q7Edges.length)
 (he : (q7Edges[e.1].1 = vToNat d.fst ∧ q7Edges[e.1].2.1 = vToNat d.snd ∧
  q7Pts d = q7Edges[e.1].2.2.map toPt) ∨
  (q7Edges[e.1].1 = vToNat d.snd ∧ q7Edges[e.1].2.1 = vToNat d.fst ∧
   q7Pts d = q7Edges[e.1].2.2.reverse.map toPt))
 (i : ℕ) (hi : i + 1 < (q7Pts d).length) :
 ∃ (k : ℕ) (hk : k + 1 < q7Edges[e.1].2.2.length),
  let s := (edgeSegs e)[k]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega)
  s.eid = e.1 ∧ s.idx = k ∧ (q7Pts d).length = q7Edges[e.1].2.2.length ∧
  ((q7Pts d)[i] = s.ptA ∧ (q7Pts d)[i + 1] = s.ptB ∨
   (q7Pts d)[i] = s.ptB ∧ (q7Pts d)[i + 1] = s.ptA) ∧
  segClosed (q7Pts d)[i] (q7Pts d)[i + 1] = segClosed s.ptA s.ptB ∧
  ((s.vu ≠ 128 → (s.vu = vToNat d.fst ∧ i = 0) ∨ (s.vu = vToNat d.snd ∧ i + 2 = (q7Pts d).length)) ∧
   (s.vv ≠ 128 → (s.vv = vToNat d.fst ∧ i = 0) ∨ (s.vv = vToNat d.snd ∧ i + 2 = (q7Pts d).length))) ∧
  (k = i ∧ q7Edges[e.1].1 = vToNat d.fst ∨
   k + 2 + i = q7Edges[e.1].2.2.length ∧ q7Edges[e.1].1 = vToNat d.snd) := by
 let L := q7Edges[e.1].2.2
 have hLlen : L.length = q7Edges[e.1].2.2.length := rfl
 have hseg_eq : ∀ k (hk : k + 1 < L.length),
  (edgeSegs e)[k]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega) =
   mkSSeg e.1 k (if k = 0 then q7Edges[e.1].1 else 128) (if k + 2 = L.length then q7Edges[e.1].2.1 else 128)
    L[k].1 L[k].2 L[k + 1].1 L[k + 1].2 := fun k hk => by
  simpa [edgeSegs, L] using edgeToSegs_getElem e.1 q7Edges[e.1].1 q7Edges[e.1].2.1 0 L k hk
 rcases he with ⟨h1, h2, hpts⟩ | ⟨h1, h2, hpts⟩
 · have hlen : (q7Pts d).length = L.length := by rw [hpts, List.length_map]
   have hi' : i + 1 < L.length := by omega
   refine ⟨i, hi', ?_⟩; dsimp only; rw [hseg_eq i hi']
   have hpt1 : (q7Pts d)[i] = toPt L[i] := by simp [hpts, L]
   have hpt2 : (q7Pts d)[i + 1] = toPt L[i + 1] := by simp [hpts, L]
   refine ⟨rfl, rfl, hlen, Or.inl ⟨hpt1, hpt2⟩, by rw [hpt1, hpt2]; rfl, ⟨?_, ?_⟩, Or.inl ⟨rfl, h1⟩⟩
   · intro hne; dsimp [mkSSeg] at hne ⊢; split_ifs at hne ⊢ with hi0; exact Or.inl ⟨h1, hi0⟩; exact absurd rfl hne
   · intro hne; dsimp [mkSSeg] at hne ⊢; split_ifs at hne ⊢ with hil; exact Or.inr ⟨h2, by omega⟩; exact absurd rfl hne
 · have hlen : (q7Pts d).length = L.length := by rw [hpts, List.length_map, List.length_reverse]
   set k := L.length - 2 - i
   have hk' : k + 1 < L.length := by omega
   refine ⟨k, hk', ?_⟩; dsimp only; rw [hseg_eq k hk']
   have hpt1 : (q7Pts d)[i] = toPt L[k + 1] := by simp only [hpts, List.getElem_map, List.getElem_reverse, L]; congr 2; omega
   have hpt2 : (q7Pts d)[i + 1] = toPt L[k] := by simp only [hpts, List.getElem_map, List.getElem_reverse, L]; congr 2; omega
   refine ⟨rfl, rfl, hlen, Or.inr ⟨hpt1, hpt2⟩, by rw [hpt1, hpt2, segClosed_symm]; rfl, ⟨?_, ?_⟩, Or.inr ⟨by omega, h1⟩⟩
   · intro hne; dsimp [mkSSeg] at hne ⊢; split_ifs at hne ⊢ with hk0; exact Or.inr ⟨h1, by omega⟩; exact absurd rfl hne
   · intro hne; dsimp [mkSSeg] at hne ⊢; split_ifs at hne ⊢ with hkl; exact Or.inl ⟨h2, by omega⟩; exact absurd rfl hne
lemma q7Pts_len (d : (hypercube 7).Dart) : 2 ≤ (q7Pts d).length := by
 obtain ⟨e, he⟩ := dart_canon_edge d
 have hlen := (checkOneEdge_props (edge_checkOneEdge e)).1
 rcases he with ⟨_, _, hpts⟩ | ⟨_, _, hpts⟩ <;> simp only [hpts, List.length_map, List.length_reverse] <;> exact hlen
lemma segCross_of_eq_or_swap {a b c d a' b' c' d' : Pt}
 (h1 : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a'))
 (h2 : (c = c' ∧ d = d') ∨ (c = d' ∧ d = c')) :
 SegCross a b c d ↔ SegCross a' b' c' d' := by
 rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 · rfl
 · exact segCross_swap_right a b d c
 · exact segCross_swap_left b a c d
 · rw [segCross_swap_left, segCross_swap_right]
lemma checkSlopesPair_sound (px py : ℕ) : ∀ (L : List (ℕ × ℕ)),
 checkSlopesPair px py L = true →
 L.Pairwise fun q r =>
  (px < q.1 ↔ px < r.1) →
  cross2 (sub2 (toPt q) (toPt (px, py))) (sub2 (toPt r) (toPt (px, py))) ≠ 0
 | [], _ => List.Pairwise.nil
 | q :: rest, h => by
  dsimp only [checkSlopesPair] at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  rw [List.pairwise_cons]
  refine ⟨?_, checkSlopesPair_sound px py rest h.2⟩
  intro r hr hside
  have hq := h.1 r hr
  have hble_eq : Nat.ble (Nat.add px 1) q.1 = Nat.ble (Nat.add px 1) r.1 := by
   cases h1 : Nat.ble (Nat.add px 1) q.1 with
   | true =>
    have hlt1 : px < q.1 := by have := (nat_ble_iff _ _).mp h1; simp only [Nat.add_eq] at this; omega
    have hlt2 : px < r.1 := hside.mp hlt1
    exact ((nat_ble_iff _ _).mpr (by simp only [Nat.add_eq]; omega)).symm
   | false =>
    have hge1 : ¬ (px < q.1) := fun hlt => by
     have : Nat.ble (Nat.add px 1) q.1 = true := (nat_ble_iff _ _).mpr (by simp only [Nat.add_eq]; omega)
     rw [h1] at this; cases this
    have hge2 : ¬ (px < r.1) := fun hlt => hge1 (hside.mpr hlt)
    exact (Bool.eq_false_iff.mpr fun ht => by
     have := (nat_ble_iff _ _).mp ht; simp only [Nat.add_eq] at this; omega).symm
  simp only [hble_eq, beq_self_eq_true, ↓reduceIte] at hq
  have hne0 : nOrientSign px py q.1 q.2 r.1 r.2 ≠ 0 := fun hz => by
   simp [(nat_beq_iff _ _).mpr hz] at hq
  have hor : orient2 (toPt (px, py)) (toPt q) (toPt r) ≠ 0 :=
   fun hz => hne0 ((nOrientSign_eq_zero _ _ _ _ _ _).mpr hz)
  exact hor
lemma checkAllVertExits_mem : ∀ (L : List ℕ), checkAllVertExits L = true →
 ∀ u ∈ L, checkOneVertExits u = true
 | [], _, _, hmem => by simp at hmem
 | u :: rest, h, x, hmem => by
  unfold checkAllVertExits at h
  rw [Bool.and_eq_true] at h
  rcases List.mem_cons.mp hmem with rfl | hm
  · exact h.1
  · exact checkAllVertExits_mem rest h.2 x hm
lemma checkOneVertExits_of_lt {u : ℕ} (hu : u < 128) : checkOneVertExits u = true :=
 checkAllVertExits_mem (List.range 128) check_vert_exits_ok u (List.mem_range.mpr hu)
lemma dart_canon_edge_ne {d₁ d₂ : (hypercube 7).Dart} (hne : d₁.edge ≠ d₂.edge)
 {e₁ e₂ : Fin q7Edges.length}
 (he₁ : (q7Edges[e₁.1].1 = vToNat d₁.fst ∧ q7Edges[e₁.1].2.1 = vToNat d₁.snd ∧ q7Pts d₁ = q7Edges[e₁.1].2.2.map toPt) ∨
  (q7Edges[e₁.1].1 = vToNat d₁.snd ∧ q7Edges[e₁.1].2.1 = vToNat d₁.fst ∧ q7Pts d₁ = q7Edges[e₁.1].2.2.reverse.map toPt))
 (he₂ : (q7Edges[e₂.1].1 = vToNat d₂.fst ∧ q7Edges[e₂.1].2.1 = vToNat d₂.snd ∧ q7Pts d₂ = q7Edges[e₂.1].2.2.map toPt) ∨
  (q7Edges[e₂.1].1 = vToNat d₂.snd ∧ q7Edges[e₂.1].2.1 = vToNat d₂.fst ∧ q7Pts d₂ = q7Edges[e₂.1].2.2.reverse.map toPt)) :
 e₁ ≠ e₂ := by
 intro heq; subst heq; apply hne
 have hsym : ∀ a b c d : Fin 7 → Bool,
  ((vToNat a = vToNat c ∧ vToNat b = vToNat d) ∨ (vToNat a = vToNat d ∧ vToNat b = vToNat c)) →
  s(a, b) = s(c, d) := fun a b c d h => h.elim
  (fun ⟨h1, h2⟩ => by rw [vToNat_inj h1, vToNat_inj h2])
  (fun ⟨h1, h2⟩ => by rw [vToNat_inj h1, vToNat_inj h2, Sym2.eq_swap])
 apply hsym
 rcases he₁ with ⟨a1, b1, _⟩ | ⟨a1, b1, _⟩ <;> rcases he₂ with ⟨a2, b2, _⟩ | ⟨a2, b2, _⟩
 · exact Or.inl ⟨a1.symm.trans a2, b1.symm.trans b2⟩
 · exact Or.inr ⟨a1.symm.trans a2, b1.symm.trans b2⟩
 · exact Or.inr ⟨b1.symm.trans b2, a1.symm.trans a2⟩
 · exact Or.inl ⟨b1.symm.trans b2, a1.symm.trans a2⟩
noncomputable def q7SignedPoly : SignedPolyDrawing (hypercube 7) where
 pos := q7Pos
 pos_inj := q7Pos_inj
 pts := q7Pts
 pts_symm := q7Pts_symm
 pts_len := q7Pts_len
 pts_head := fun d => by
  obtain ⟨e, he⟩ := dart_canon_edge d
  have ⟨_, hhead, hlast, _⟩ := checkOneEdge_props (edge_checkOneEdge e)
  rcases he with ⟨h1, _, hpts⟩ | ⟨_, h2, hpts⟩
  · simp only [q7Pos, ← h1, ← hhead]; simp [hpts]
  · simp only [q7Pos, ← h2, ← hlast]; simp [hpts]
 seg_ne := fun d i hi => by
  obtain ⟨e, he⟩ := dart_canon_edge d
  have hne := (checkOneEdge_props (edge_checkOneEdge e)).2.2.2.1
  rcases he with ⟨_, _, hpts⟩ | ⟨_, _, hpts⟩
  · simp only [hpts, List.getElem_map]
    exact fun heq => hne i (by rw [hpts, List.length_map] at hi; exact hi) (toPt_inj heq)
  · simp only [hpts, List.getElem_map, List.getElem_reverse]
    have hi' : i + 1 < q7Edges[e.1].2.2.length := by rw [hpts, List.length_map, List.length_reverse] at hi; exact hi
    set k := q7Edges[e.1].2.2.length - 2 - i
    have h1 : q7Edges[e.1].2.2.length - 1 - i = k + 1 := by omega
    have h2 : q7Edges[e.1].2.2.length - 1 - (i + 1) = k := by omega
    simp only [h1, h2]
    exact fun heq => hne k (by omega) (toPt_inj heq).symm
 consec_meet := fun d i hi => by
  obtain ⟨e, he⟩ := dart_canon_edge d
  have hcm := (checkOneEdge_props (edge_checkOneEdge e)).2.2.2.2.1
  rcases he with ⟨_, _, hpts⟩ | ⟨_, _, hpts⟩
  · simp only [hpts, List.getElem_map]
    exact hcm i (by rw [hpts, List.length_map] at hi; exact hi)
  · simp only [hpts, List.getElem_map, List.getElem_reverse]
    have hi' : i + 2 < q7Edges[e.1].2.2.length := by rw [hpts, List.length_map, List.length_reverse] at hi; exact hi
    set k := q7Edges[e.1].2.2.length - 3 - i
    have h0 : q7Edges[e.1].2.2.length - 1 - i = k + 2 := by omega
    have h1 : q7Edges[e.1].2.2.length - 1 - (i + 1) = k + 1 := by omega
    have h2 : q7Edges[e.1].2.2.length - 1 - (i + 2) = k := by omega
    simp only [h0, h1, h2]
    have hm := hcm k (by omega)
    unfold SegMeetAt at hm ⊢
    rw [segClosed_symm, segClosed_symm (toPt q7Edges[e.1].2.2[k]) (toPt q7Edges[e.1].2.2[k + 1]), inter_comm]
    exact hm
 self_disj := fun d i j hi hj hij => by
  obtain ⟨e, he⟩ := dart_canon_edge d
  obtain ⟨ki, hki, heid_i, hidx_i, hlen_i, _, hseg_i, _, hdir_i⟩ := dart_seg_corresp d e he i hi
  obtain ⟨kj, hkj, heid_j, hidx_j, hlen_j, _, hseg_j, _, hdir_j⟩ := dart_seg_corresp d e he j hj
  have hki_kj_far : ki + 1 < kj ∨ kj + 1 < ki := by
   have hne_fv : vToNat d.fst ≠ vToNat d.snd := fun h => (hypercube 7).ne_of_adj d.adj (vToNat_inj h)
   rcases hdir_i with ⟨rfl, h1⟩ | ⟨hki_eq, h1⟩ <;> rcases hdir_j with ⟨rfl, h2⟩ | ⟨hkj_eq, h2⟩
   · left; omega
   · exact absurd (h1.symm.trans h2) hne_fv
   · exact absurd (h2.symm.trans h1) hne_fv
   · right; omega
  have hpw := goodPair_edgeSegs_same e
  have hgp : GoodPair
   ((edgeSegs e)[ki]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega))
   ((edgeSegs e)[kj]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega)) :=
   hki_kj_far.elim
    (fun hlt => List.pairwise_iff_getElem.mp hpw ki kj (by unfold edgeSegs; rw [edgeToSegs_length]; omega)
     (by unfold edgeSegs; rw [edgeToSegs_length]; omega) (by omega))
    (fun hlt => (List.pairwise_iff_getElem.mp hpw kj ki (by unfold edgeSegs; rw [edgeToSegs_length]; omega)
     (by unfold edgeSegs; rw [edgeToSegs_length]; omega) (by omega)).symm)
  unfold GoodPair at hgp
  rw [if_pos (heid_i.trans heid_j.symm)] at hgp
  rw [hseg_i, hseg_j]
  rcases hgp with _ | _ | h3
  · exfalso; omega
  · exfalso; omega
  · exact h3
 avoids_verts := fun d i hi v => by
  obtain ⟨e, he⟩ := dart_canon_edge d
  obtain ⟨k, hk, _, _, hlen, _, hseg, ⟨hvu_imp, hvv_imp⟩, _⟩ := dart_seg_corresp d e he i hi
  set s := (edgeSegs e)[k]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega)
  have hmem : s ∈ rawSegs := by rw [rawSegs_eq_flatMap]; exact List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.getElem_mem _⟩
  have hne_fv : vToNat d.fst ≠ vToNat d.snd := fun h => (hypercube 7).ne_of_adj d.adj (vToNat_inj h)
  have hav_ep : ∀ (w : Fin 7 → Bool),
   (∀ a, (a ≠ 128 → (a = vToNat d.fst ∧ i = 0) ∨ (a = vToNat d.snd ∧ i + 2 = (q7Pts d).length)) →
    vToNat w ≠ a) → q7Pos w ∉ segClosed (q7Pts d)[i] (q7Pts d)[i + 1] := by
   intro w hneq; rw [hseg]
   exact rawSegs_master.2.2 (vToNat w) (vToNat_lt w) s hmem (hneq s.vu hvu_imp) (hneq s.vv hvv_imp)
  refine ⟨fun ⟨hn1, hn2⟩ => hav_ep v fun a ha heq => ?_,
   fun hi0 => hav_ep d.fst fun a ha heq => ?_,
   fun hil => hav_ep d.snd fun a ha heq => ?_⟩
  · rcases ha (by have := vToNat_lt v; omega) with ⟨hf, _⟩ | ⟨hs, _⟩
    · exact hn1 (vToNat_inj (heq.trans hf))
    · exact hn2 (vToNat_inj (heq.trans hs))
  · rcases ha (by have := vToNat_lt d.fst; omega) with ⟨_, h0⟩ | ⟨hs, _⟩
    · omega
    · exact hne_fv (heq.trans hs)
  · rcases ha (by have := vToNat_lt d.snd; omega) with ⟨hf, _⟩ | ⟨_, h2⟩
    · exact hne_fv (heq.trans hf).symm
    · omega
 inter_good := fun d₁ d₂ hne_edge i hi j hj => by
  obtain ⟨e₁, he₁⟩ := dart_canon_edge d₁; obtain ⟨e₂, he₂⟩ := dart_canon_edge d₂
  have he_ne := dart_canon_edge_ne hne_edge he₁ he₂
  obtain ⟨k₁, hk₁, heid₁, _, _, hpt₁, hseg₁, _, _⟩ := dart_seg_corresp d₁ e₁ he₁ i hi
  obtain ⟨k₂, hk₂, heid₂, _, _, hpt₂, hseg₂, _, _⟩ := dart_seg_corresp d₂ e₂ he₂ j hj
  have hgp := goodPair_edgeSegs_diff he_ne
   (List.getElem_mem (by unfold edgeSegs; rw [edgeToSegs_length]; omega : k₁ < (edgeSegs e₁).length))
   (List.getElem_mem (by unfold edgeSegs; rw [edgeToSegs_length]; omega : k₂ < (edgeSegs e₂).length))
  unfold GoodPair at hgp
  have heid_ne : ((edgeSegs e₁)[k₁]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega)).eid ≠
   ((edgeSegs e₂)[k₂]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega)).eid := by
   rw [heid₁, heid₂]; exact fun h => he_ne (Fin.ext h)
  rw [if_neg heid_ne] at hgp
  rw [hseg₁, hseg₂, segCross_of_eq_or_swap hpt₁ hpt₂]
  rcases hgp with ⟨hd, _⟩ | hc | ⟨_, hsub, _⟩
  · exact Or.inl (by rw [hd]; exact Set.empty_subset _)
  · exact Or.inr hc
  · exact Or.inl hsub
 sign := q7Sign
 exit_dx_ne := fun d => by
  obtain ⟨e, he⟩ := dart_canon_edge d
  have hprops := checkOneEdge_props (edge_checkOneEdge e)
  rcases he with ⟨h1, _, hpts⟩ | ⟨_, h2, hpts⟩
  · simp only [q7Pos, ← h1, hpts, List.getElem_map, toPt]
    exact fun heq => hprops.2.2.2.2.2.1 (Nat.cast_injective heq)
  · simp only [q7Pos, ← h2, hpts, List.getElem_map, toPt]
    exact fun heq => hprops.2.2.2.2.2.2.1 (Nat.cast_injective heq)
 distinct_exit_slopes := fun d₁ d₂ hfst hne hside => by
  set u := vToNat d₁.fst
  have hu : u < 128 := vToNat_lt d₁.fst
  have hv₁ : vToNat d₁.snd ∈ nbrs u := (mem_nbrs_iff hu).mpr ((adj_iff_isQ7Edge d₁.fst d₁.snd).mp d₁.adj)
  have hv₂ : vToNat d₂.snd ∈ nbrs u := by have hadj := (adj_iff_isQ7Edge d₂.fst d₂.snd).mp d₂.adj; rw [← hfst] at hadj; exact (mem_nbrs_iff hu).mpr hadj
  have hv_ne : vToNat d₁.snd ≠ vToNat d₂.snd := fun heq =>
   hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst (vToNat_inj heq)))
  have hchk := checkOneVertExits_of_lt hu
  dsimp only [checkOneVertExits] at hchk
  have hpw := checkSlopesPair_sound (vertPt u).1 (vertPt u).2 _ ((Bool.and_eq_true _ _).mp hchk).2
  rcases List.getElem_of_mem hv₁ with ⟨i₁, hi₁, hget₁⟩
  rcases List.getElem_of_mem hv₂ with ⟨i₂, hi₂, hget₂⟩
  have hi_ne : i₁ ≠ i₂ := fun heq => by subst heq; exact hv_ne (hget₁.symm.trans hget₂)
  have hq₁ : (q7Pts d₁)[1]'(by have := q7Pts_len d₁; omega) = toPt ((rawEdgePts u (vToNat d₁.snd)).getD 1 (0, 0)) := by
   have hlen : 2 ≤ (rawEdgePts u (vToNat d₁.snd)).length := by have h := q7Pts_len d₁; unfold q7Pts at h; rwa [List.length_map] at h
   simp only [q7Pts, List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)]
  have hq₂ : (q7Pts d₂)[1]'(by have := q7Pts_len d₂; omega) = toPt ((rawEdgePts u (vToNat d₂.snd)).getD 1 (0, 0)) := by
   have hlen : 2 ≤ (rawEdgePts u (vToNat d₂.snd)).length := by have h := q7Pts_len d₂; unfold q7Pts at h; rwa [List.length_map, ← hfst] at h
   simp only [q7Pts, List.getElem_map, ← hfst]; rw [List.getD_eq_getElem _ _ (by omega)]
  have hsideN : (vertPt u).1 < ((rawEdgePts u (vToNat d₁.snd)).getD 1 (0, 0)).1 ↔
   (vertPt u).1 < ((rawEdgePts u (vToNat d₂.snd)).getD 1 (0, 0)).1 := by
   have hs := hside; rw [hq₁, hq₂] at hs; simpa [q7Pos, toPt, Nat.cast_lt] using hs
  rw [hq₁, hq₂]
  rcases lt_or_gt_of_ne hi_ne with hlt | hlt
  · have hrel := List.pairwise_iff_getElem.mp hpw i₁ i₂ (by simp [hi₁]) (by simp [hi₂]) hlt
    simp only [List.getElem_map, hget₁, hget₂] at hrel; exact hrel hsideN
  · have hrel := List.pairwise_iff_getElem.mp hpw i₂ i₁ (by simp [hi₂]) (by simp [hi₁]) hlt
    simp only [List.getElem_map, hget₁, hget₂] at hrel
    intro hz; apply hrel hsideN.symm
    have hanti : ∀ a b : Pt, cross2 b a = -cross2 a b := fun a b => by simp [cross2]; ring
    rw [hanti]; exact neg_eq_zero.mpr hz
 sign_compat := fun d => by
  obtain ⟨e, he⟩ := dart_canon_edge d
  have hsc := (checkOneEdge_props (edge_checkOneEdge e)).2.2.2.2.2.2.2
  have hlt_cast : ∀ a b : ℕ, decide ((a : ℝ) < (b : ℝ)) = decide (a < b) := fun a b => by simp [Nat.cast_lt]
  rcases he with ⟨h1, h2, hpts⟩ | ⟨h1, h2, hpts⟩
  · have hpts_symm : q7Pts d.symm = q7Edges[e.1].2.2.reverse.map toPt := by rw [q7Pts_symm, hpts, List.map_reverse]
    dsimp only; simp only [q7Sign, q7Pos, ← h1, ← h2, hpts, hpts_symm, List.getElem_map, toPt, hlt_cast]; exact hsc
  · have hpts_symm : q7Pts d.symm = q7Edges[e.1].2.2.map toPt := by rw [q7Pts_symm, hpts, List.map_reverse, List.reverse_reverse]
    dsimp only; simp only [q7Sign, q7Pos, ← h1, ← h2, hpts, hpts_symm, List.getElem_map, toPt, hlt_cast]
    exact (by decide : ∀ a b : Bool, a = !b → b = !a) _ _ hsc
 non_shared_disj_or_cross := fun d₁ d₂ hne_edge i hi j hj hnot_sh => by
  obtain ⟨e₁, he₁⟩ := dart_canon_edge d₁; obtain ⟨e₂, he₂⟩ := dart_canon_edge d₂
  have he_ne := dart_canon_edge_ne hne_edge he₁ he₂
  obtain ⟨k₁, hk₁, heid₁, _, _, hpt₁, hseg₁, ⟨hvu₁, hvv₁⟩, _⟩ := dart_seg_corresp d₁ e₁ he₁ i hi
  obtain ⟨k₂, hk₂, heid₂, _, _, hpt₂, hseg₂, ⟨hvu₂, hvv₂⟩, _⟩ := dart_seg_corresp d₂ e₂ he₂ j hj
  set s₁ := (edgeSegs e₁)[k₁]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega)
  set s₂ := (edgeSegs e₂)[k₂]'(by unfold edgeSegs; rw [edgeToSegs_length]; omega)
  have hgp := goodPair_edgeSegs_diff he_ne
   (List.getElem_mem (by unfold edgeSegs; rw [edgeToSegs_length]; omega : k₁ < (edgeSegs e₁).length))
   (List.getElem_mem (by unfold edgeSegs; rw [edgeToSegs_length]; omega : k₂ < (edgeSegs e₂).length))
  unfold GoodPair at hgp
  have heid_ne : s₁.eid ≠ s₂.eid := by rw [heid₁, heid₂]; exact fun h => he_ne (Fin.ext h)
  rw [if_neg heid_ne] at hgp
  rw [hseg₁, hseg₂, segCross_of_eq_or_swap hpt₁ hpt₂]
  rcases hgp with ⟨hd, _⟩ | hc | ⟨_, _, hsh⟩
  · exact Or.inl hd
  · exact Or.inr hc
  · exfalso; apply hnot_sh
    have hcase : ∀ {a b : ℕ}, a ≠ 128 → a = b →
     ((a = vToNat d₁.fst ∧ i = 0) ∨ (a = vToNat d₁.snd ∧ i + 2 = (q7Pts d₁).length)) →
     ((b = vToNat d₂.fst ∧ j = 0) ∨ (b = vToNat d₂.snd ∧ j + 2 = (q7Pts d₂).length)) →
     (i = 0 ∧ j = 0 ∧ d₁.fst = d₂.fst) ∨ (i = 0 ∧ j + 2 = (q7Pts d₂).length ∧ d₁.fst = d₂.snd) ∨
     (i + 2 = (q7Pts d₁).length ∧ j = 0 ∧ d₁.snd = d₂.fst) ∨
     (i + 2 = (q7Pts d₁).length ∧ j + 2 = (q7Pts d₂).length ∧ d₁.snd = d₂.snd) := by
     intro a b _ hab ha hb
     rcases ha with ⟨ha1, hi0⟩ | ⟨ha1, hil⟩ <;> rcases hb with ⟨hb1, hj0⟩ | ⟨hb1, hjl⟩
     · exact Or.inl ⟨hi0, hj0, vToNat_inj (ha1.symm.trans (hab.trans hb1))⟩
     · exact Or.inr (Or.inl ⟨hi0, hjl, vToNat_inj (ha1.symm.trans (hab.trans hb1))⟩)
     · exact Or.inr (Or.inr (Or.inl ⟨hil, hj0, vToNat_inj (ha1.symm.trans (hab.trans hb1))⟩))
     · exact Or.inr (Or.inr (Or.inr ⟨hil, hjl, vToNat_inj (ha1.symm.trans (hab.trans hb1))⟩))
    rcases hsh with ⟨hne1, heq | heq⟩ | ⟨hne1, heq | heq⟩
    · exact hcase hne1 heq (hvu₁ hne1) (hvu₂ (heq ▸ hne1))
    · exact hcase hne1 heq (hvu₁ hne1) (hvv₂ (heq ▸ hne1))
    · exact hcase hne1 heq (hvv₁ hne1) (hvu₂ (heq ▸ hne1))
    · exact hcase hne1 heq (hvv₁ hne1) (hvv₂ (heq ▸ hne1))
set_option maxRecDepth 2000 in
theorem q7SignedPoly_balanced : q7SignedPoly.IsBalanced 7 := by
 classical
 intro v
 set u := vToNat v
 have hu : u < 128 := vToNat_lt v
 have hchk := checkOneVertExits_of_lt hu
 dsimp only [checkOneVertExits] at hchk
 have hbal := (Bool.and_eq_true _ _).mp hchk |>.1
 have hget1 : ∀ d : (hypercube 7).Dart, d.fst = v →
  ((q7SignedPoly.pts d)[1]'(by have := q7SignedPoly.pts_len d; omega)) =
  toPt ((rawEdgePts u (vToNat d.snd)).getD 1 (0, 0)) := fun d hd => by
  have hlen : 2 ≤ (rawEdgePts u (vToNat d.snd)).length := by have := q7Pts_len d; unfold q7Pts at this; rwa [hd, List.length_map] at this
  change ((rawEdgePts (vToNat d.fst) (vToNat d.snd)).map toPt)[1]'_ = _
  simp only [hd, List.getElem_map]; rw [List.getD_eq_getElem _ _ (by omega)]
 have hcard_eq : ∀ (p : ℕ × ℕ → Bool),
  (Finset.univ.filter fun d : (hypercube 7).Dart =>
   d.fst = v ∧ p ((rawEdgePts u (vToNat d.snd)).getD 1 (0, 0)) = true).card =
  ((nbrs u).map (fun w => (rawEdgePts u w).getD 1 (0, 0))).countP p := by
  intro p; rw [List.countP_map, List.countP_eq_length_filter]
  have htofin : ((nbrs u).filter (fun w => p ((rawEdgePts u w).getD 1 (0, 0)))).length =
   ((nbrs u).toFinset.filter (fun w => p ((rawEdgePts u w).getD 1 (0, 0)) = true)).card := by
   rw [← List.toFinset_card_of_nodup ((nbrs_nodup u).filter _)]; congr 1; ext w; simp
  change _ = ((nbrs u).filter (fun w => p ((rawEdgePts u w).getD 1 (0, 0)))).length
  rw [htofin]
  refine Finset.card_bij (fun d _ => vToNat d.snd) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ heq => ?_) (fun w hw => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hd ⊢
    have hadj := (adj_iff_isQ7Edge d.fst d.snd).mp d.adj; rw [hd.1] at hadj
    exact ⟨(mem_nbrs_iff hu).mpr hadj, hd.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (hd₁.1.trans hd₂.1.symm) (vToNat_inj heq))
  · simp only [Finset.mem_filter, List.mem_toFinset] at hw
    have hvw := (mem_nbrs_iff hu).mp hw.1
    have hw_lt : w < 128 := hvw.elim (fun h => h.2.1) (fun h => h.1)
    refine ⟨⟨(v, natToV w), (adj_iff_isQ7Edge v (natToV w)).mpr (by rwa [vToNat_natToV hw_lt])⟩, ?_, vToNat_natToV hw_lt⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vToNat_natToV hw_lt]; exact hw.2
 have hdeg : ∀ (P : ℝ → ℝ → Prop) (b : ℕ → ℕ → Bool),
  (∀ x y : ℕ, P (x : ℝ) (y : ℝ) ↔ b x y = true) →
  (Finset.univ.filter fun d : (hypercube 7).Dart =>
   d.fst = v ∧ P (q7SignedPoly.pos v).1 ((q7SignedPoly.pts d)[1]'(by have := q7SignedPoly.pts_len d; omega)).1).card =
  ((nbrs u).map (fun w => (rawEdgePts u w).getD 1 (0, 0))).countP (fun q => b (vertPt u).1 q.1) := by
  intro P b hPb; rw [← hcard_eq]; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hd, hp⟩ => ⟨hd, by rw [hget1 d hd] at hp; exact (hPb _ _).mp hp⟩,
   fun ⟨hd, hb⟩ => ⟨hd, by rw [hget1 d hd]; exact (hPb _ _).mpr hb⟩⟩
 have hrdeg : q7SignedPoly.rightDeg v =
  ((nbrs u).map (fun w => (rawEdgePts u w).getD 1 (0, 0))).countP (fun q => Nat.ble (Nat.add (vertPt u).1 1) q.1) :=
  hdeg (· < ·) (fun x y => Nat.ble (Nat.add x 1) y) fun x y => by
   rw [Nat.cast_lt, nat_ble_iff, Nat.add_eq]; omega
 have hldeg : q7SignedPoly.leftDeg v =
  ((nbrs u).map (fun w => (rawEdgePts u w).getD 1 (0, 0))).countP (fun q => Nat.ble (Nat.add q.1 1) (vertPt u).1) :=
  hdeg (fun x y => y < x) (fun x y => Nat.ble (Nat.add y 1) x) fun x y => by
   rw [Nat.cast_lt, nat_ble_iff, Nat.add_eq]; omega
 rw [hrdeg, hldeg]
 simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_iff] at hbal
 exact hbal
lemma crossSum_flatMap_left {α : Type} (xs : List α) (f : α → List SSeg) (ys : List SSeg) :
 crossSum (xs.flatMap f) ys = (xs.map fun x => crossSum (f x) ys).sum := by
 induction xs with
 | nil => simp [crossSum]
 | cons x rest ih =>
  simp only [List.flatMap_cons, crossSum_append_left, List.map_cons, List.sum_cons, ih]
lemma crossSum_flatMap_right {α : Type} (xs : List SSeg) (ys : List α) (g : α → List SSeg) :
 crossSum xs (ys.flatMap g) = (ys.map fun y => crossSum xs (g y)).sum := by
 induction ys with
 | nil =>
  induction xs with
  | nil => simp [crossSum]
  | cons s r _ => simp [crossSum]
 | cons y rest ih =>
  simp only [List.flatMap_cons, crossSum_append_right, List.map_cons, List.sum_cons, ih]
lemma dartOfEdge_adj (e : Fin q7Edges.length) (b : Bool) :
 let u := natToV q7Edges[e.1].1
 let v := natToV q7Edges[e.1].2.1
 (hypercube 7).Adj (if b then v else u) (if b then u else v) := by
 have h := edge_isQ7Edge e
 have hu : q7Edges[e.1].1 < 128 := h.1
 have hv : q7Edges[e.1].2.1 < 128 := h.2.1
 cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
 · exact (adj_iff_isQ7Edge _ _).mpr (Or.inl (by rwa [vToNat_natToV hu, vToNat_natToV hv]))
 · exact (adj_iff_isQ7Edge _ _).mpr (Or.inr (by rwa [vToNat_natToV hu, vToNat_natToV hv]))
def dartOfEdge (p : Fin q7Edges.length × Bool) : (hypercube 7).Dart :=
 ⟨(if p.2 then natToV q7Edges[p.1.1].2.1 else natToV q7Edges[p.1.1].1,
  if p.2 then natToV q7Edges[p.1.1].1 else natToV q7Edges[p.1.1].2.1),
  dartOfEdge_adj p.1 p.2⟩
lemma dartOfEdge_bijective : Function.Bijective dartOfEdge := by
 constructor
 · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ heq
   have hf' := congrArg (fun d : (hypercube 7).Dart => vToNat d.fst) heq
   have hs' := congrArg (fun d : (hypercube 7).Dart => vToNat d.snd) heq
   have h1 := edge_isQ7Edge e₁; have h2 := edge_isQ7Edge e₂
   have hlt1 := isQ7Edge_lt h1; have hlt2 := isQ7Edge_lt h2
   have ⟨_, _, huniq⟩ := exists_unique_edge_of_isQ7Edge h1
   cases b₁ <;> cases b₂ <;>
    simp only [dartOfEdge, Bool.false_eq_true, ↓reduceIte,
     vToNat_natToV h1.1, vToNat_natToV h1.2.1, vToNat_natToV h2.1, vToNat_natToV h2.2.1] at hf' hs'
   · exact Prod.ext ((huniq e₁ ⟨rfl, rfl⟩).trans (huniq e₂ ⟨hf'.symm, hs'.symm⟩).symm) rfl
   · omega
   · omega
   · exact Prod.ext ((huniq e₁ ⟨rfl, rfl⟩).trans (huniq e₂ ⟨hs'.symm, hf'.symm⟩).symm) rfl
 · intro d
   obtain ⟨e, he⟩ := dart_canon_edge d
   rcases he with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
   · exact ⟨(e, false), SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [dartOfEdge, h1, natToV_vToNat]) (by simp [dartOfEdge, h2, natToV_vToNat]))⟩
   · exact ⟨(e, true), SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [dartOfEdge, h2, natToV_vToNat]) (by simp [dartOfEdge, h1, natToV_vToNat]))⟩
lemma dartOfEdge_edge_ne_iff (p₁ p₂ : Fin q7Edges.length × Bool) :
 (dartOfEdge p₁).edge ≠ (dartOfEdge p₂).edge ↔ p₁.1 ≠ p₂.1 := by
 have h1 := edge_isQ7Edge p₁.1; have h2 := edge_isQ7Edge p₂.1
 have hlt1 := isQ7Edge_lt h1; have hlt2 := isQ7Edge_lt h2
 have hedge : ∀ p : Fin q7Edges.length × Bool,
  (dartOfEdge p).edge = s(natToV q7Edges[p.1.1].1, natToV q7Edges[p.1.1].2.1) := fun ⟨e, b⟩ => by
  cases b <;> simp [dartOfEdge, SimpleGraph.Dart.edge, Sym2.eq_swap]
 rw [hedge p₁, hedge p₂, ne_eq, ne_eq, not_iff_not]
 refine ⟨fun heq => ?_, fun heq => by simp only [heq]⟩
 rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
 · have ha' := congrArg vToNat ha; have hb' := congrArg vToNat hb
   rw [vToNat_natToV h1.1, vToNat_natToV h2.1] at ha'; rw [vToNat_natToV h1.2.1, vToNat_natToV h2.2.1] at hb'
   have ⟨_, _, huniq⟩ := exists_unique_edge_of_isQ7Edge h1
   exact (huniq p₁.1 ⟨rfl, rfl⟩).trans (huniq p₂.1 ⟨ha'.symm, hb'.symm⟩).symm
 · have ha' := congrArg vToNat ha; have hb' := congrArg vToNat hb
   rw [vToNat_natToV h1.1, vToNat_natToV h2.2.1] at ha'; rw [vToNat_natToV h1.2.1, vToNat_natToV h2.1] at hb'
   omega
lemma fin_cast_val {m n : ℕ} (h : m = n) (i : Fin m) : (Equiv.cast (congrArg Fin h) i).1 = i.1 := by subst h; rfl
open Classical in
lemma card_filter_segCross_eq_crossSum
 (L₁ L₂ : List Pt) (hL₁ : 2 ≤ L₁.length) (hL₂ : 2 ≤ L₂.length) (S₁ S₂ : List SSeg)
 (φ₁ : Fin (L₁.length - 1) ≃ Fin S₁.length) (φ₂ : Fin (L₂.length - 1) ≃ Fin S₂.length)
 (hmatch : ∀ (i : Fin (L₁.length - 1)) (j : Fin (L₂.length - 1)),
  (if SegCross (L₁[i.1]'(by omega)) (L₁[i.1 + 1]'(by omega))
   (L₂[j.1]'(by omega)) (L₂[j.1 + 1]'(by omega)) then 1 else 0) =
  pairCrossInd S₁[(φ₁ i).1] S₂[(φ₂ j).1]) :
 (Finset.univ.filter fun p : Fin (L₁.length - 1) × Fin (L₂.length - 1) =>
  SegCross (L₁[p.1.1]'(by omega)) (L₁[p.1.1 + 1]'(by omega))
   (L₂[p.2.1]'(by omega)) (L₂[p.2.1 + 1]'(by omega))).card = crossSum S₁ S₂ := by
 have hlist_sum : ∀ {α : Type} (L : List α) (f : α → ℕ), (L.map f).sum = ∑ i : Fin L.length, f L[i.1] := by intro α L f; rw [Fin.sum_univ_def]; congr 1; exact List.ext_getElem (by simp) fun i hi _ => by simp
 have hcs_eq : crossSum S₁ S₂ = ∑ p : Fin S₁.length × Fin S₂.length, pairCrossInd S₁[p.1.1] S₂[p.2.1] := by unfold crossSum; rw [hlist_sum S₁]; simp_rw [hlist_sum S₂]; rw [Fintype.sum_prod_type]
 rw [hcs_eq, Finset.card_filter]
 exact Fintype.sum_equiv (Equiv.prodCongr φ₁ φ₂) _ _ fun ⟨i, j⟩ => hmatch i j
open Classical in
lemma dartCrossCount_eq_crossSum (e₁ e₂ : Fin q7Edges.length) (b₁ b₂ : Bool) :
 (if (dartOfEdge (e₁, b₁)).edge ≠ (dartOfEdge (e₂, b₂)).edge
  then q7SignedPoly.toPolyDrawing.dartCrossCount (dartOfEdge (e₁, b₁)) (dartOfEdge (e₂, b₂))
  else 0) = crossSum (edgeSegs e₁) (edgeSegs e₂) := by
 simp only [dartOfEdge_edge_ne_iff]
 by_cases hne : e₁ ≠ e₂
 · rw [if_pos hne]
   set d₁ := dartOfEdge (e₁, b₁); set d₂ := dartOfEdge (e₂, b₂)
   have hidx_map : ∀ (e : Fin q7Edges.length) (b : Bool),
    let d := dartOfEdge (e, b)
    ∃ (φ : Fin ((q7Pts d).length - 1) ≃ Fin (edgeSegs e).length),
     ∀ i : Fin ((q7Pts d).length - 1),
      let s := (edgeSegs e)[(φ i).1]
      s.eid = e.1 ∧
      (((q7Pts d)[i.1]'(by have := q7Pts_len d; omega) = s.ptA ∧
       (q7Pts d)[i.1 + 1]'(by have := q7Pts_len d; omega) = s.ptB) ∨
       ((q7Pts d)[i.1]'(by have := q7Pts_len d; omega) = s.ptB ∧
        (q7Pts d)[i.1 + 1]'(by have := q7Pts_len d; omega) = s.ptA)) := by
    intro e b
    set d := dartOfEdge (e, b); let L := q7Edges[e.1].2.2
    have hlen2 : 2 ≤ L.length := (checkOneEdge_props (edge_checkOneEdge e)).1
    have he_eq : (edgeSegs e).length = L.length - 1 := by unfold edgeSegs; exact edgeToSegs_length _ _ _ _ _
    have h := edge_isQ7Edge e; have hlt := isQ7Edge_lt h
    have hseg_at : ∀ k (hk : k + 1 < L.length),
     ((edgeSegs e)[k]'(by omega)).eid = e.1 ∧
     ((edgeSegs e)[k]'(by omega)).ptA = toPt L[k] ∧
     ((edgeSegs e)[k]'(by omega)).ptB = toPt L[k + 1] := fun k hk => by
     have hs := edgeToSegs_getElem e.1 q7Edges[e.1].1 q7Edges[e.1].2.1 0 L k hk
     change ((edgeToSegs e.1 q7Edges[e.1].1 q7Edges[e.1].2.1 0 L)[k]'(by rw [edgeToSegs_length]; omega)).eid = _ ∧
      ((edgeToSegs e.1 q7Edges[e.1].1 q7Edges[e.1].2.1 0 L)[k]'(by rw [edgeToSegs_length]; omega)).ptA = _ ∧
      ((edgeToSegs e.1 q7Edges[e.1].1 q7Edges[e.1].2.1 0 L)[k]'(by rw [edgeToSegs_length]; omega)).ptB = _
     rw [hs]; exact ⟨rfl, rfl, rfl⟩
    cases b with
    | false =>
     have hpts : q7Pts d = L.map toPt := by
      have hf : vToNat d.fst = q7Edges[e.1].1 := by simp [d, dartOfEdge, vToNat_natToV h.1]
      have hs : vToNat d.snd = q7Edges[e.1].2.1 := by simp [d, dartOfEdge, vToNat_natToV h.2.1]
      have hble : Nat.ble (Nat.add q7Edges[e.1].1 1) q7Edges[e.1].2.1 = true :=
       (nat_ble_iff _ _).mpr (by simp only [Nat.add_eq]; omega)
      unfold q7Pts rawEdgePts; rw [hf, hs, if_pos hble, lookupEdge_getElem e]
     have hlen_d : (q7Pts d).length - 1 = (edgeSegs e).length := by rw [hpts, List.length_map, he_eq]
     refine ⟨Equiv.cast (congrArg Fin hlen_d), fun i => ?_⟩
     have hcv : (Equiv.cast (congrArg Fin hlen_d) i).1 = i.1 := fin_cast_val hlen_d i
     have hi : i.1 + 1 < L.length := by have := i.2; omega
     have ⟨heid, hpa, hpb⟩ := hseg_at i.1 hi
     have hget : (edgeSegs e)[(Equiv.cast (congrArg Fin hlen_d) i).1] = (edgeSegs e)[i.1]'(by omega) := by congr 1
     dsimp only; rw [hget, heid, hpa, hpb]
     refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
     · change (q7Pts d)[i.1]'_ = toPt L[i.1]; simp only [hpts, List.getElem_map]
     · change (q7Pts d)[i.1 + 1]'_ = toPt L[i.1 + 1]; simp only [hpts, List.getElem_map]
    | true =>
     have hpts : q7Pts d = L.reverse.map toPt := by
      have hf : vToNat d.fst = q7Edges[e.1].2.1 := by simp [d, dartOfEdge, vToNat_natToV h.2.1]
      have hs : vToNat d.snd = q7Edges[e.1].1 := by simp [d, dartOfEdge, vToNat_natToV h.1]
      have hble : Nat.ble (Nat.add q7Edges[e.1].2.1 1) q7Edges[e.1].1 = false :=
       Bool.eq_false_iff.mpr fun ht => by have := (nat_ble_iff _ _).mp ht; simp only [Nat.add_eq] at this; omega
      unfold q7Pts rawEdgePts; rw [hf, hs]; simp only [hble, Bool.false_eq_true, ↓reduceIte]; rw [lookupEdge_getElem e]
     have hlen_d : (q7Pts d).length - 1 = (edgeSegs e).length := by rw [hpts, List.length_map, List.length_reverse, he_eq]
     let φ : Fin ((q7Pts d).length - 1) ≃ Fin (edgeSegs e).length := (Equiv.cast (congrArg Fin hlen_d)).trans Fin.revPerm
     refine ⟨φ, fun i => ?_⟩
     set k := (edgeSegs e).length - 1 - i.1
     have hi_lt : i.1 < (q7Pts d).length - 1 := i.2
     have hk : k + 1 < L.length := by omega
     have hφ_val : (φ i).1 = k := by
      change (Fin.rev (Equiv.cast (congrArg Fin hlen_d) i)).1 = k
      rw [Fin.val_rev, fin_cast_val hlen_d i]; omega
     have ⟨heid, hpa, hpb⟩ := hseg_at k hk
     have hget : (edgeSegs e)[(φ i).1] = (edgeSegs e)[k]'(by omega) := by congr 1
     dsimp only; rw [hget, heid, hpa, hpb]
     have h1 : L.length - 1 - i.1 = k + 1 := by omega
     have h2 : L.length - 1 - (i.1 + 1) = k := by omega
     refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
     · change (q7Pts d)[i.1]'_ = toPt L[k + 1]; simp only [hpts, List.getElem_map, List.getElem_reverse, h1]
     · change (q7Pts d)[i.1 + 1]'_ = toPt L[k]; simp only [hpts, List.getElem_map, List.getElem_reverse, h2]
   obtain ⟨φ₁, hφ₁⟩ := hidx_map e₁ b₁; obtain ⟨φ₂, hφ₂⟩ := hidx_map e₂ b₂
   unfold PolyDrawing.dartCrossCount; dsimp only [q7SignedPoly]
   refine card_filter_segCross_eq_crossSum (q7Pts d₁) (q7Pts d₂) (q7Pts_len d₁) (q7Pts_len d₂)
    (edgeSegs e₁) (edgeSegs e₂) φ₁ φ₂ fun i j => ?_
   have ⟨heid₁, hpt₁⟩ := hφ₁ i; have ⟨heid₂, hpt₂⟩ := hφ₂ j
   have heid_ne : (edgeSegs e₁)[(φ₁ i).1].eid ≠ (edgeSegs e₂)[(φ₂ j).1].eid := by rw [heid₁, heid₂]; exact fun h => hne (Fin.ext h)
   unfold pairCrossInd; simp only [heid_ne, ne_eq, not_false_eq_true, true_and]; dsimp only [d₁, d₂]
   exact if_congr (segCross_of_eq_or_swap hpt₁ hpt₂) rfl rfl
 · rw [if_neg hne]; obtain rfl : e₁ = e₂ := not_not.mp hne; symm
   refine crossSum_zero_of_zero fun s₁ hs₁ s₂ hs₂ => ?_
   have heid : ∀ s ∈ edgeSegs e₁, s.eid = e₁.1 := fun s hs => by
    rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
    have hlen2 : 2 ≤ q7Edges[e₁.1].2.2.length := (checkOneEdge_props (edge_checkOneEdge e₁)).1
    have hlen := edgeToSegs_length e₁.1 q7Edges[e₁.1].1 q7Edges[e₁.1].2.1 0 q7Edges[e₁.1].2.2
    have hk' : k + 1 < q7Edges[e₁.1].2.2.length := by unfold edgeSegs at hk; rw [hlen] at hk; omega
    have hget := edgeToSegs_getElem e₁.1 q7Edges[e₁.1].1 q7Edges[e₁.1].2.1 0 q7Edges[e₁.1].2.2 k hk'
    change ((edgeToSegs e₁.1 q7Edges[e₁.1].1 q7Edges[e₁.1].2.1 0 q7Edges[e₁.1].2.2)[k]'(by rw [hlen]; omega)).eid = _
    rw [hget]; rfl
   simp [pairCrossInd, heid s₁ hs₁, heid s₂ hs₂]
lemma double_sum_eq_four_mul_crossSum
 {n : ℕ} {D : Type} [Fintype D] (eDart : Fin n × Bool ≃ D) (F : D → D → ℕ) (g : Fin n → List SSeg)
 (hF : ∀ e₁ e₂ b₁ b₂, F (eDart (e₁, b₁)) (eDart (e₂, b₂)) = crossSum (g e₁) (g e₂)) :
 (∑ d₁ : D, ∑ d₂ : D, F d₁ d₂) = 4 * crossSum ((List.finRange n).flatMap g) ((List.finRange n).flatMap g) := by
 rw [← Fintype.sum_equiv eDart _ _ (fun _ => rfl)]
 have hinner : ∀ p₁ : Fin n × Bool, (∑ d₂ : D, F (eDart p₁) d₂) = ∑ p₂ : Fin n × Bool, crossSum (g p₁.1) (g p₂.1) :=
  fun p₁ => (Fintype.sum_equiv eDart _ _ fun p₂ => (hF p₁.1 p₂.1 p₁.2 p₂.2).symm).symm
 have hsb : ∀ f : Fin n → ℕ, (∑ p : Fin n × Bool, f p.1) = 2 * ∑ e : Fin n, f e := fun f => by
  rw [Fintype.sum_prod_type]; simp [Finset.sum_const, two_mul, Finset.mul_sum]
 simp_rw [hinner]
 have h1 : ∀ p₁ : Fin n × Bool, (∑ p₂ : Fin n × Bool, crossSum (g p₁.1) (g p₂.1)) =
  2 * ∑ e₂ : Fin n, crossSum (g p₁.1) (g e₂) := fun p₁ => hsb (fun e₂ => crossSum (g p₁.1) (g e₂))
 simp_rw [h1]
 rw [hsb (fun e₁ => 2 * ∑ e₂ : Fin n, crossSum (g e₁) (g e₂)), ← Finset.mul_sum,
  crossSum_flatMap_left]
 simp_rw [crossSum_flatMap_right, ← Fin.sum_univ_def]; ring
open Classical in
theorem q7SignedPoly_cross_eq : q7SignedPoly.toPolyDrawing.totalDartCross = 8 * 1744 := by
 let eDart : Fin q7Edges.length × Bool ≃ (hypercube 7).Dart :=
  Equiv.ofBijective dartOfEdge dartOfEdge_bijective
 unfold PolyDrawing.totalDartCross
 rw [double_sum_eq_four_mul_crossSum eDart
  (fun d₁ d₂ => if d₁.edge ≠ d₂.edge then q7SignedPoly.toPolyDrawing.dartCrossCount d₁ d₂ else 0)
  edgeSegs
  (fun e₁ e₂ b₁ b₂ => dartCrossCount_eq_crossSum e₁ e₂ b₁ b₂)]
 rw [← rawSegs_eq_flatMap, crossSum_self_eq_two_mul, rawSegs_master.2.1]
theorem q7SignedPoly_cross : q7SignedPoly.toPolyDrawing.totalDartCross ≤ 8 * 1744 :=
 le_of_eq q7SignedPoly_cross_eq

end HypercubeQ7Cert

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R1.H1 := by
  intro d
  obtain ⟨PD, B, hB_le, hcross⟩ :=
    HypercubeDoubling.exists_polyDrawing_bound_all
      HypercubeQ7Cert.q7SignedPoly
      HypercubeQ7Cert.q7SignedPoly_balanced
      HypercubeQ7Cert.q7SignedPoly_cross d
  exact (Nat.cast_le.mpr (HypercubeDoubling.PolyDrawing.cr_le PD B hcross)).trans hB_le
