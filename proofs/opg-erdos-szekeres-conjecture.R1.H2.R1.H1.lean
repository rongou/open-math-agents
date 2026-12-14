import OMAReductions.R_opg_erdos_szekeres_conjecture_R1_H2_R1

-- Credit: @Jivatmanx

/-!
Proves `opg-erdos-szekeres-conjecture.R1.H2.R1.H1`, the theorem of Esther Klein (1933): five
points of the plane in general position contain four points in convex position.

Write `orient a b c` for twice the signed area of the triangle `a b c`. Points in general position
give nonzero values on all ten triples of the five points. A point of the convex hull of `a, b, c`
lies, for each side of the triangle, in the closed half-plane bounded by that side which contains
the third vertex, so its three signs against the sides agree with the sign of `orient a b c`.
Hence the signs of the four values on a four-point subset show that it is in convex position
whenever no point of it passes this triangle test. For four points the identity
`orient b c d - orient a c d + orient a b d - orient a b c = 0` rules out two of the sixteen sign
patterns. A finite check (`decide`, over all `2 ^ 10` sign assignments of the ten triples) shows
that every assignment obeying these identities on the five four-point subsets leaves some
four-point subset in convex position.
-/

open OMA.S_opg_erdos_szekeres_conjecture

namespace OMA.P_opg_erdos_szekeres_conjecture_R1_H2_R1_H1

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of the triangle `a b c`. -/
def orient (a b c : E2) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma collinear_of_orient_eq_zero {a b c : E2} (hab : a ≠ b) (h : orient a b c = 0) :
    Collinear ℝ ({a, b, c} : Set E2) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hab
    ext i
    fin_cases i
    · simp
      linarith [hcon.1]
    · simp
      linarith [hcon.2]
  rcases hp with hp | hp | hp <;> rw [hp]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · unfold orient at h
    rcases hne with h0 | h1
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp
        field_simp
        ring
      · simp
        field_simp
        linear_combination h
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp
        field_simp
        linear_combination -h
      · simp
        field_simp
        ring

lemma orient_affine (a b x y : E2) (s t : ℝ) (hst : s + t = 1) :
    orient a b (s • x + t • y) = s * orient a b x + t * orient a b y := by
  have ht : t = 1 - s := by linarith
  subst ht
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma convex_halfplane (a b : E2) (k : ℝ) : Convex ℝ {q : E2 | 0 ≤ k * orient a b q} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [orient_affine a b x y s t hst]
  calc (0 : ℝ) ≤ s * (k * orient a b x) + t * (k * orient a b y) :=
        add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
    _ = k * (s * orient a b x + t * orient a b y) := by ring

lemma orient_self_left (a b : E2) : orient a b a = 0 := by unfold orient; ring

lemma orient_self_right (a b : E2) : orient a b b = 0 := by unfold orient; ring

lemma orient_cycle (a b c : E2) : orient b c a = orient a b c := by unfold orient; ring

/-- A point of the triangle `a b c` is on the inner side of each of its three sides. -/
lemma hull3 {a b c p : E2} (hp : p ∈ convexHull ℝ ({a, b, c} : Set E2)) :
    0 ≤ orient a b c * orient a b p ∧ 0 ≤ orient a b c * orient b c p ∧
      0 ≤ orient a b c * orient c a p := by
  refine ⟨?_, ?_, ?_⟩
  · have hsub : ({a, b, c} : Set E2) ⊆ {q | 0 ≤ orient a b c * orient a b q} := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      simp only [Set.mem_ofPred_eq]
      rcases hq with hq | hq | hq <;> rw [hq]
      · simp [orient_self_left]
      · simp [orient_self_right]
      · exact mul_self_nonneg _
    exact convexHull_min hsub (convex_halfplane _ _ _) hp
  · have hsub : ({a, b, c} : Set E2) ⊆ {q | 0 ≤ orient a b c * orient b c q} := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      simp only [Set.mem_ofPred_eq]
      rcases hq with hq | hq | hq <;> rw [hq]
      · rw [orient_cycle a b c]
        exact mul_self_nonneg _
      · simp [orient_self_left]
      · simp [orient_self_right]
    exact convexHull_min hsub (convex_halfplane _ _ _) hp
  · have hsub : ({a, b, c} : Set E2) ⊆ {q | 0 ≤ orient a b c * orient c a q} := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      simp only [Set.mem_ofPred_eq]
      rcases hq with hq | hq | hq <;> rw [hq]
      · simp [orient_self_right]
      · rw [orient_cycle b c a, orient_cycle a b c]
        exact mul_self_nonneg _
      · simp [orient_self_left]
    exact convexHull_min hsub (convex_halfplane _ _ _) hp

lemma dpos_of_pos {x : ℝ} (h : 0 < x) : decide (0 < x) = true := decide_eq_true h

lemma dpos_of_neg {x : ℝ} (h : x < 0) : decide (0 < x) = false :=
  decide_eq_false (not_lt.mpr h.le)

lemma dpos_eq_of_mul_nonneg {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : 0 ≤ x * y) :
    decide (0 < x) = decide (0 < y) := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [dpos_of_neg hx', dpos_of_neg hy']
  · nlinarith
  · nlinarith
  · rw [dpos_of_pos hx', dpos_of_pos hy']

lemma dpos_neg {x : ℝ} (hx : x ≠ 0) : decide (0 < -x) = !decide (0 < x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [dpos_of_pos (neg_pos.mpr h), dpos_of_neg h]
    rfl
  · rw [dpos_of_neg (neg_neg_of_pos h), dpos_of_pos h]
    rfl

/-- The signs `s1 s2 s3 s4` of `orient a b c`, `orient a b d`, `orient a c d`, `orient b c d`
show that none of the points `d`, `c`, `b`, `a` passes the triangle test for the other three. -/
def pat (s1 s2 s3 s4 : Bool) : Bool :=
  !((s2 == s1 && s4 == s1 && s3 != s1) || (s1 == s2 && s4 != s2 && s3 == s2) ||
    (s1 != s3 && s4 == s3 && s2 == s3) || (s1 == s4 && s3 == s4 && s2 != s4))

/-- The sign patterns allowed by `orient b c d - orient a c d + orient a b d - orient a b c = 0`. -/
def fourOK (s1 s2 s3 s4 : Bool) : Bool :=
  !((!s1 && s2 && !s3 && s4) || (s1 && !s2 && s3 && !s4))

/-- The finite check: indices are the ten triples of `0, 1, 2, 3, 4`. -/
theorem core : ∀ s012 s013 s014 s023 s024 s034 s123 s124 s134 s234 : Bool,
    fourOK s012 s013 s023 s123 = true → fourOK s012 s014 s024 s124 = true →
    fourOK s013 s014 s034 s134 = true → fourOK s023 s024 s034 s234 = true →
    fourOK s123 s124 s134 s234 = true →
    pat s012 s013 s023 s123 = true ∨ pat s012 s014 s024 s124 = true ∨
    pat s013 s014 s034 s134 = true ∨ pat s023 s024 s034 s234 = true ∨
    pat s123 s124 s134 s234 = true := by
  decide

lemma fourOK_of {x1 x2 x3 x4 : ℝ} (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) (h4 : x4 ≠ 0)
    (h : x4 - x3 + x2 - x1 = 0) :
    fourOK (decide (0 < x1)) (decide (0 < x2)) (decide (0 < x3)) (decide (0 < x4)) = true := by
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;> rcases lt_or_gt_of_ne h4 with h4 | h4 <;>
    simp only [dpos_of_neg, h1, h2, h3, h4] <;>
    first
    | rfl
    | (exfalso; linarith)

lemma four_identity (a b c d : E2) :
    orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
  unfold orient
  ring

lemma erase4_a {a b c d : E2} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    (↑(({a, b, c, d} : Finset E2).erase a) : Set E2) = {b, c, d} := by
  rw [Finset.erase_insert (by simp [hab, hac, had])]
  simp

lemma erase4_b {a b c d : E2} (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) :
    (↑(({a, b, c, d} : Finset E2).erase b) : Set E2) = {a, c, d} := by
  rw [Finset.erase_insert_of_ne hab, Finset.erase_insert (by simp [hbc, hbd])]
  simp

lemma erase4_c {a b c d : E2} (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
    (↑(({a, b, c, d} : Finset E2).erase c) : Set E2) = {a, b, d} := by
  rw [Finset.erase_insert_of_ne hac, Finset.erase_insert_of_ne hbc,
    Finset.erase_insert (by simp [hcd])]
  simp

lemma erase4_d {a b c d : E2} (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    (↑(({a, b, c, d} : Finset E2).erase d) : Set E2) = {a, b, c} := by
  rw [Finset.erase_insert_of_ne had, Finset.erase_insert_of_ne hbd,
    Finset.erase_insert_of_ne hcd, Finset.erase_singleton]
  simp

lemma convex4 {a b c d : E2} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (o1 : orient a b c ≠ 0) (o2 : orient a b d ≠ 0) (o3 : orient a c d ≠ 0)
    (o4 : orient b c d ≠ 0)
    (hp : pat (decide (0 < orient a b c)) (decide (0 < orient a b d)) (decide (0 < orient a c d))
      (decide (0 < orient b c d)) = true) :
    InConvexPosition ({a, b, c, d} : Finset E2) := by
  intro p hpT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpT
  rcases hpT with hq | hq | hq | hq <;> rw [hq]
  · -- the point `a` against the triangle `b c d`
    rw [erase4_a hab hac had]
    intro hin
    obtain ⟨i1, i2, i3⟩ := hull3 hin
    rw [orient_cycle a b c] at i1
    rw [orient_cycle a c d] at i2
    rw [show orient d b a = -orient a b d by unfold orient; ring] at i3
    have e1 := dpos_eq_of_mul_nonneg o4 o1 i1
    have e2 := dpos_eq_of_mul_nonneg o4 o3 i2
    have e3 := (dpos_eq_of_mul_nonneg o4 (neg_ne_zero.mpr o2) i3).trans (dpos_neg o2)
    revert hp e1 e2 e3
    generalize decide (0 < orient a b c) = s1
    generalize decide (0 < orient a b d) = s2
    generalize decide (0 < orient a c d) = s3
    generalize decide (0 < orient b c d) = s4
    revert s1 s2 s3 s4
    decide
  · -- the point `b` against the triangle `a c d`
    rw [erase4_b hab hbc hbd]
    intro hin
    obtain ⟨i1, i2, i3⟩ := hull3 hin
    rw [show orient a c b = -orient a b c by unfold orient; ring] at i1
    rw [show orient c d b = orient b c d by unfold orient; ring] at i2
    rw [show orient d a b = orient a b d by unfold orient; ring] at i3
    have e1 := (dpos_eq_of_mul_nonneg o3 (neg_ne_zero.mpr o1) i1).trans (dpos_neg o1)
    have e2 := dpos_eq_of_mul_nonneg o3 o4 i2
    have e3 := dpos_eq_of_mul_nonneg o3 o2 i3
    revert hp e1 e2 e3
    generalize decide (0 < orient a b c) = s1
    generalize decide (0 < orient a b d) = s2
    generalize decide (0 < orient a c d) = s3
    generalize decide (0 < orient b c d) = s4
    revert s1 s2 s3 s4
    decide
  · -- the point `c` against the triangle `a b d`
    rw [erase4_c hac hbc hcd]
    intro hin
    obtain ⟨i1, i2, i3⟩ := hull3 hin
    rw [show orient b d c = -orient b c d by unfold orient; ring] at i2
    rw [show orient d a c = orient a c d by unfold orient; ring] at i3
    have e1 := dpos_eq_of_mul_nonneg o2 o1 i1
    have e2 := (dpos_eq_of_mul_nonneg o2 (neg_ne_zero.mpr o4) i2).trans (dpos_neg o4)
    have e3 := dpos_eq_of_mul_nonneg o2 o3 i3
    revert hp e1 e2 e3
    generalize decide (0 < orient a b c) = s1
    generalize decide (0 < orient a b d) = s2
    generalize decide (0 < orient a c d) = s3
    generalize decide (0 < orient b c d) = s4
    revert s1 s2 s3 s4
    decide
  · -- the point `d` against the triangle `a b c`
    rw [erase4_d had hbd hcd]
    intro hin
    obtain ⟨i1, i2, i3⟩ := hull3 hin
    rw [show orient c a d = -orient a c d by unfold orient; ring] at i3
    have e1 := dpos_eq_of_mul_nonneg o1 o2 i1
    have e2 := dpos_eq_of_mul_nonneg o1 o4 i2
    have e3 := (dpos_eq_of_mul_nonneg o1 (neg_ne_zero.mpr o3) i3).trans (dpos_neg o3)
    revert hp e1 e2 e3
    generalize decide (0 < orient a b c) = s1
    generalize decide (0 < orient a b d) = s2
    generalize decide (0 < orient a c d) = s3
    generalize decide (0 < orient b c d) = s4
    revert s1 s2 s3 s4
    decide

/-- Klein's theorem. -/
theorem klein (S : Finset E2) (hS : IsGeneralPosition S) (hcard : S.card = 5) :
    ∃ T : Finset E2, T ⊆ S ∧ T.card = 4 ∧ InConvexPosition T := by
  obtain ⟨p0, S1, h0, rfl, hS1⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨p1, S2, h1, rfl, hS2⟩ := Finset.card_eq_succ.mp hS1
  obtain ⟨p2, p3, p4, h23, h24, h34, rfl⟩ := Finset.card_eq_three.mp hS2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0 h1
  obtain ⟨h01, h02, h03, h04⟩ := h0
  obtain ⟨h12, h13, h14⟩ := h1
  have gp : ∀ x ∈ ({p0, p1, p2, p3, p4} : Finset E2), ∀ y ∈ ({p0, p1, p2, p3, p4} : Finset E2),
      ∀ z ∈ ({p0, p1, p2, p3, p4} : Finset E2), x ≠ y → y ≠ z → x ≠ z → orient x y z ≠ 0 := by
    intro x hx y hy z hz hxy hyz hxz h
    exact hS x hx y hy z hz hxy hyz hxz (collinear_of_orient_eq_zero hxy h)
  have o012 := gp p0 (by simp) p1 (by simp) p2 (by simp) h01 h12 h02
  have o013 := gp p0 (by simp) p1 (by simp) p3 (by simp) h01 h13 h03
  have o014 := gp p0 (by simp) p1 (by simp) p4 (by simp) h01 h14 h04
  have o023 := gp p0 (by simp) p2 (by simp) p3 (by simp) h02 h23 h03
  have o024 := gp p0 (by simp) p2 (by simp) p4 (by simp) h02 h24 h04
  have o034 := gp p0 (by simp) p3 (by simp) p4 (by simp) h03 h34 h04
  have o123 := gp p1 (by simp) p2 (by simp) p3 (by simp) h12 h23 h13
  have o124 := gp p1 (by simp) p2 (by simp) p4 (by simp) h12 h24 h14
  have o134 := gp p1 (by simp) p3 (by simp) p4 (by simp) h13 h34 h14
  have o234 := gp p2 (by simp) p3 (by simp) p4 (by simp) h23 h34 h24
  have f0123 := fourOK_of o012 o013 o023 o123 (four_identity p0 p1 p2 p3)
  have f0124 := fourOK_of o012 o014 o024 o124 (four_identity p0 p1 p2 p4)
  have f0134 := fourOK_of o013 o014 o034 o134 (four_identity p0 p1 p3 p4)
  have f0234 := fourOK_of o023 o024 o034 o234 (four_identity p0 p2 p3 p4)
  have f1234 := fourOK_of o123 o124 o134 o234 (four_identity p1 p2 p3 p4)
  have hsub : ∀ T : Finset E2, (∀ x ∈ T, x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4) →
      T ⊆ {p0, p1, p2, p3, p4} := by
    intro T hT x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hT x hx
  rcases core _ _ _ _ _ _ _ _ _ _ f0123 f0124 f0134 f0234 f1234 with h | h | h | h | h
  · refine ⟨{p0, p1, p2, p3}, hsub _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with hx | hx | hx | hx <;> simp [hx]), ?_,
      convex4 h01 h02 h03 h12 h13 h23 o012 o013 o023 o123 h⟩
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  · refine ⟨{p0, p1, p2, p4}, hsub _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with hx | hx | hx | hx <;> simp [hx]), ?_,
      convex4 h01 h02 h04 h12 h14 h24 o012 o014 o024 o124 h⟩
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h04]),
      Finset.card_insert_of_notMem (by simp [h12, h14]), Finset.card_pair h24]
  · refine ⟨{p0, p1, p3, p4}, hsub _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with hx | hx | hx | hx <;> simp [hx]), ?_,
      convex4 h01 h03 h04 h13 h14 h34 o013 o014 o034 o134 h⟩
    rw [Finset.card_insert_of_notMem (by simp [h01, h03, h04]),
      Finset.card_insert_of_notMem (by simp [h13, h14]), Finset.card_pair h34]
  · refine ⟨{p0, p2, p3, p4}, hsub _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with hx | hx | hx | hx <;> simp [hx]), ?_,
      convex4 h02 h03 h04 h23 h24 h34 o023 o024 o034 o234 h⟩
    rw [Finset.card_insert_of_notMem (by simp [h02, h03, h04]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  · refine ⟨{p1, p2, p3, p4}, hsub _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with hx | hx | hx | hx <;> simp [hx]), ?_,
      convex4 h12 h13 h14 h23 h24 h34 o123 o124 o134 o234 h⟩
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

end OMA.P_opg_erdos_szekeres_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1.H1 := by
  intro S hS hcard _
  exact OMA.P_opg_erdos_szekeres_conjecture_R1_H2_R1_H1.klein S hS hcard
