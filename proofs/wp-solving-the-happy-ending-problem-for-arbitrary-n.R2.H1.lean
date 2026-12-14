import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2

-- Credit: @bigdegenenergy
-- Proof of step H1: f(3) = 3 and f(4) = 5 (Esther Klein's quadrilateral theorem).
-- Method: with D the signed-area determinant, if p lies in the convex hull of q1 q2 q3, then
-- the three signed areas D(p,q2,q3), D(q1,p,q3), D(q1,q2,p) have the sign of D(q1,q2,q3).
-- So four points a b c d are in convex position when the product
-- D(bcd) D(acd) D(abd) D(abc) is positive. Over five points, the five such products multiply
-- to a perfect square. So they cannot all be negative, and one of the 4-subsets is convex.

namespace OMA.H1Proof_happy

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

abbrev E := EuclideanSpace ℝ (Fin 2)

def D (x y z : E) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

def P4 (a b c d : E) : ℝ := D b c d * D a c d * D a b d * D a b c

lemma half (g : E → ℝ) (hg : ∀ (x y : E) (a b : ℝ), a + b = 1 → g (a • x + b • y) = a * g x + b * g y) :
    Convex ℝ {x | 0 ≤ g x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  rw [hg x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

lemma D_aff1 (x y q r : E) (a b : ℝ) (hab : a + b = 1) :
    D (a • x + b • y) q r = a * D x q r + b * D y q r := by
  obtain rfl : b = 1 - a := by linarith
  simp only [D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma D_aff2 (x y q r : E) (a b : ℝ) (hab : a + b = 1) :
    D q (a • x + b • y) r = a * D q x r + b * D q y r := by
  obtain rfl : b = 1 - a := by linarith
  simp only [D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma D_aff3 (x y q r : E) (a b : ℝ) (hab : a + b = 1) :
    D q r (a • x + b • y) = a * D q r x + b * D q r y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma D12 (x y : E) : D x x y = 0 := by unfold D; ring
lemma D13 (x y : E) : D x y x = 0 := by unfold D; ring
lemma D23 (x y : E) : D y x x = 0 := by unfold D; ring

lemma ins (p q1 q2 q3 : E) (h : p ∈ convexHull ℝ ({q1, q2, q3} : Set E)) :
    0 ≤ D p q2 q3 * D q1 q2 q3 ∧ 0 ≤ D q1 p q3 * D q1 q2 q3 ∧ 0 ≤ D q1 q2 p * D q1 q2 q3 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (convexHull_min (t := {x | 0 ≤ D x q2 q3 * D q1 q2 q3}) ?_ (half _ ?_)) h
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h' | h' | h' <;> rw [h'] <;> simp only [Set.mem_setOf_eq, D12, D13, zero_mul, le_refl]
      exact mul_self_nonneg _
    · intro x y a b hab; rw [D_aff1 x y q2 q3 a b hab]; ring
  · refine (convexHull_min (t := {x | 0 ≤ D q1 x q3 * D q1 q2 q3}) ?_ (half _ ?_)) h
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h' | h' | h' <;> rw [h'] <;> simp only [Set.mem_setOf_eq, D12, D23, zero_mul, le_refl]
      exact mul_self_nonneg _
    · intro x y a b hab; rw [D_aff2 x y q1 q3 a b hab]; ring
  · refine (convexHull_min (t := {x | 0 ≤ D q1 q2 x * D q1 q2 q3}) ?_ (half _ ?_)) h
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h' | h' | h' <;> rw [h'] <;> simp only [Set.mem_setOf_eq, D13, D23, zero_mul, le_refl]
      exact mul_self_nonneg _
    · intro x y a b hab; rw [D_aff3 x y q1 q2 a b hab]; ring

lemma ins2 (p q1 q2 : E) (h : p ∈ convexHull ℝ ({q1, q2} : Set E)) : D q1 q2 p = 0 := by
  have h1 : 0 ≤ D q1 q2 p := by
    refine (convexHull_min (t := {x | 0 ≤ D q1 q2 x}) ?_ (half _ ?_)) h
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h' | h' <;> rw [h'] <;> simp only [Set.mem_setOf_eq, D13, D23, le_refl]
    · intro x y a b hab; rw [D_aff3 x y q1 q2 a b hab]
  have h2 : 0 ≤ -D q1 q2 p := by
    refine (convexHull_min (t := {x | 0 ≤ -D q1 q2 x}) ?_ (half _ ?_)) h
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h' | h' <;> rw [h'] <;> simp only [Set.mem_setOf_eq, D13, D23, neg_zero, le_refl]
    · intro x y a b hab; rw [D_aff3 x y q1 q2 a b hab]; ring
  linarith

lemma L (Y u v w : ℝ) (h1 : 0 ≤ u * Y) (h2 : 0 ≤ v * Y) (h3 : 0 ≤ w * Y) (h : Y * u * v * w < 0) :
    False := by
  have hY : Y ≠ 0 := by rintro rfl; simp at h
  have hY2 : 0 < Y ^ 2 := lt_of_le_of_ne (sq_nonneg Y) (Ne.symm (pow_ne_zero 2 hY))
  have h4 : 0 ≤ (u * Y) * (v * Y) * (w * Y) := mul_nonneg (mul_nonneg h1 h2) h3
  have h5 : (u * Y) * (v * Y) * (w * Y) = (Y * u * v * w) * Y ^ 2 := by ring
  have h6 : (Y * u * v * w) * Y ^ 2 < 0 := mul_neg_of_neg_of_pos h hY2
  linarith

lemma convex4 (a b c d : E) (h : 0 < P4 a b c d) : ConvexPosition {a, b, c, d} := by
  unfold P4 at h
  intro p hp hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with e | e | e | e <;> rw [e] at hmem
  · have hm : a ∈ convexHull ℝ ({b, c, d} : Set E) := by
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    obtain ⟨h1, h2, h3⟩ := ins _ _ _ _ hm
    have e2 : D b a d = -D a b d := by unfold D; ring
    have e3 : D b c a = D a b c := by unfold D; ring
    rw [e2] at h2; rw [e3] at h3
    exact L (D b c d) (D a c d) (-D a b d) (D a b c) h1 h2 h3 (by linarith)
  · have hm : b ∈ convexHull ℝ ({a, c, d} : Set E) := by
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    obtain ⟨h1, h2, h3⟩ := ins _ _ _ _ hm
    have e3 : D a c b = -D a b c := by unfold D; ring
    rw [e3] at h3
    exact L (D a c d) (D b c d) (D a b d) (-D a b c) h1 h2 h3 (by linarith)
  · have hm : c ∈ convexHull ℝ ({a, b, d} : Set E) := by
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    obtain ⟨h1, h2, h3⟩ := ins _ _ _ _ hm
    have e1 : D c b d = -D b c d := by unfold D; ring
    rw [e1] at h1
    exact L (D a b d) (-D b c d) (D a c d) (D a b c) h1 h2 h3 (by linarith)
  · have hm : d ∈ convexHull ℝ ({a, b, c} : Set E) := by
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    obtain ⟨h1, h2, h3⟩ := ins _ _ _ _ hm
    have e1 : D d b c = D b c d := by unfold D; ring
    have e2 : D a d c = -D a c d := by unfold D; ring
    rw [e1] at h1; rw [e2] at h2
    exact L (D a b c) (D b c d) (-D a c d) (D a b d) h1 h2 h3 (by linarith)

lemma col_D (a b c : E) (h : Collinear ℝ ({a, b, c} : Set E)) : D a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := a) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  unfold D
  rw [hr, hs]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma D_col (a b c : E) (h : D a b c = 0) (hab : a ≠ b) : Collinear ℝ ({a, b, c} : Set E) := by
  refine (collinear_iff_of_mem (p₀ := a) (by simp)).2 ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  unfold D at h
  rcases hp with e | e | e <;> rw [e]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · have hc : a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
      by_contra hc
      push_neg at hc
      apply hab
      ext i
      fin_cases i
      · exact hc.1
      · exact hc.2
    rcases hc with hc | hc
    · have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
      refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      have e0 : c 0 = (((c 0 - a 0) / (b 0 - a 0)) • (b - a) +ᵥ a) 0 := by
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        ring
      have e1 : c 1 = (((c 0 - a 0) / (b 0 - a 0)) • (b - a) +ᵥ a) 1 := by
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        linear_combination h
      ext i
      fin_cases i
      · exact e0
      · exact e1
    · have hne : b 1 - a 1 ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      have e0 : c 0 = (((c 1 - a 1) / (b 1 - a 1)) • (b - a) +ᵥ a) 0 := by
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        linear_combination -h
      have e1 : c 1 = (((c 1 - a 1) / (b 1 - a 1)) • (b - a) +ᵥ a) 1 := by
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp
        ring
      ext i
      fin_cases i
      · exact e0
      · exact e1

lemma gpD (S : Finset E) (hG : GeneralPosition S) (a b c : E) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : D a b c ≠ 0 := by
  intro h
  apply hG ({a, b, c} : Finset E) (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e <;> rw [e] <;> assumption)
    (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  rw [Finset.coe_insert, Finset.coe_pair]
  exact D_col a b c h hab

lemma card4 (a b c d : E) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ({a, b, c, d} : Finset E).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_eq_three.2 ⟨b, c, d, hbc, hbd, hcd, rfl⟩]

lemma klein (S : Finset E) (hS : S.card = 5) (hG : GeneralPosition S) :
    ∃ T ⊆ S, T.card = 4 ∧ ConvexPosition T := by
  obtain ⟨p1, S1, h1, rfl, hS1⟩ := Finset.card_eq_succ.1 hS
  obtain ⟨p2, S2, h2, rfl, hS2⟩ := Finset.card_eq_succ.1 hS1
  obtain ⟨p3, p4, p5, h34, h35, h45, rfl⟩ := Finset.card_eq_three.1 hS2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  obtain ⟨h12, h13, h14, h15⟩ := h1
  obtain ⟨h23, h24, h25⟩ := h2
  have m1 : p1 ∈ insert p1 (insert p2 ({p3, p4, p5} : Finset E)) := by simp
  have m2 : p2 ∈ insert p1 (insert p2 ({p3, p4, p5} : Finset E)) := by simp
  have m3 : p3 ∈ insert p1 (insert p2 ({p3, p4, p5} : Finset E)) := by simp
  have m4 : p4 ∈ insert p1 (insert p2 ({p3, p4, p5} : Finset E)) := by simp
  have m5 : p5 ∈ insert p1 (insert p2 ({p3, p4, p5} : Finset E)) := by simp
  have d123 := gpD _ hG _ _ _ m1 m2 m3 h12 h13 h23
  have d124 := gpD _ hG _ _ _ m1 m2 m4 h12 h14 h24
  have d125 := gpD _ hG _ _ _ m1 m2 m5 h12 h15 h25
  have d134 := gpD _ hG _ _ _ m1 m3 m4 h13 h14 h34
  have d135 := gpD _ hG _ _ _ m1 m3 m5 h13 h15 h35
  have d145 := gpD _ hG _ _ _ m1 m4 m5 h14 h15 h45
  have d234 := gpD _ hG _ _ _ m2 m3 m4 h23 h24 h34
  have d235 := gpD _ hG _ _ _ m2 m3 m5 h23 h25 h35
  have d245 := gpD _ hG _ _ _ m2 m4 m5 h24 h25 h45
  have d345 := gpD _ hG _ _ _ m3 m4 m5 h34 h35 h45
  by_cases c1 : 0 < P4 p1 p2 p3 p4
  · refine ⟨{p1, p2, p3, p4}, ?_, card4 _ _ _ _ h12 h13 h14 h23 h24 h34, convex4 _ _ _ _ c1⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e | e <;> simp [e]
  by_cases c2 : 0 < P4 p1 p2 p3 p5
  · refine ⟨{p1, p2, p3, p5}, ?_, card4 _ _ _ _ h12 h13 h15 h23 h25 h35, convex4 _ _ _ _ c2⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e | e <;> simp [e]
  by_cases c3 : 0 < P4 p1 p2 p4 p5
  · refine ⟨{p1, p2, p4, p5}, ?_, card4 _ _ _ _ h12 h14 h15 h24 h25 h45, convex4 _ _ _ _ c3⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e | e <;> simp [e]
  by_cases c4 : 0 < P4 p1 p3 p4 p5
  · refine ⟨{p1, p3, p4, p5}, ?_, card4 _ _ _ _ h13 h14 h15 h34 h35 h45, convex4 _ _ _ _ c4⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e | e <;> simp [e]
  by_cases c5 : 0 < P4 p2 p3 p4 p5
  · refine ⟨{p2, p3, p4, p5}, ?_, card4 _ _ _ _ h23 h24 h25 h34 h35 h45, convex4 _ _ _ _ c5⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with e | e | e | e <;> simp [e]
  exfalso
  have n1 : P4 p1 p2 p3 p4 < 0 := lt_of_le_of_ne (not_lt.1 c1) (by
    unfold P4; exact mul_ne_zero (mul_ne_zero (mul_ne_zero d234 d134) d124) d123)
  have n2 : P4 p1 p2 p3 p5 < 0 := lt_of_le_of_ne (not_lt.1 c2) (by
    unfold P4; exact mul_ne_zero (mul_ne_zero (mul_ne_zero d235 d135) d125) d123)
  have n3 : P4 p1 p2 p4 p5 < 0 := lt_of_le_of_ne (not_lt.1 c3) (by
    unfold P4; exact mul_ne_zero (mul_ne_zero (mul_ne_zero d245 d145) d125) d124)
  have n4 : P4 p1 p3 p4 p5 < 0 := lt_of_le_of_ne (not_lt.1 c4) (by
    unfold P4; exact mul_ne_zero (mul_ne_zero (mul_ne_zero d345 d145) d135) d134)
  have n5 : P4 p2 p3 p4 p5 < 0 := lt_of_le_of_ne (not_lt.1 c5) (by
    unfold P4; exact mul_ne_zero (mul_ne_zero (mul_ne_zero d345 d245) d235) d234)
  have key : P4 p1 p2 p3 p4 * P4 p1 p2 p3 p5 * P4 p1 p2 p4 p5 * P4 p1 p3 p4 p5 * P4 p2 p3 p4 p5
      = (D p1 p2 p3 * D p1 p2 p4 * D p1 p2 p5 * D p1 p3 p4 * D p1 p3 p5 * D p1 p4 p5 *
          D p2 p3 p4 * D p2 p3 p5 * D p2 p4 p5 * D p3 p4 p5) ^ 2 := by
    unfold P4; ring
  have q1 := mul_pos_of_neg_of_neg n1 n2
  have q2 := mul_neg_of_pos_of_neg q1 n3
  have q3 := mul_pos_of_neg_of_neg q2 n4
  have q4 := mul_neg_of_pos_of_neg q3 n5
  rw [key] at q4
  linarith [sq_nonneg (D p1 p2 p3 * D p1 p2 p4 * D p1 p2 p5 * D p1 p3 p4 * D p1 p3 p5 * D p1 p4 p5 *
          D p2 p3 p4 * D p2 p3 p5 * D p2 p4 p5 * D p3 p4 p5)]

-- the lower-bound configuration: a triangle with one interior point
noncomputable def pt (x y : ℝ) : E := WithLp.toLp 2 ![x, y]

lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl

lemma pt_inj (x y x' y' : ℝ) (h : pt x y = pt x' y') : x = x' ∧ y = y' := by
  constructor
  · have := congrArg (fun v : E => v 0) h; simpa [pt0] using this
  · have := congrArg (fun v : E => v 1) h; simpa [pt1] using this

noncomputable def S4 : Finset E := {pt 0 0, pt 4 0, pt 0 4, pt 1 1}

lemma n1 : pt 0 0 ≠ pt 4 0 := fun h => by have := pt_inj _ _ _ _ h; norm_num at this
lemma n2 : pt 0 0 ≠ pt 0 4 := fun h => by have := pt_inj _ _ _ _ h; norm_num at this
lemma n3 : pt 0 0 ≠ pt 1 1 := fun h => by have := pt_inj _ _ _ _ h; norm_num at this
lemma n4 : pt 4 0 ≠ pt 0 4 := fun h => by have := pt_inj _ _ _ _ h; norm_num at this
lemma n5 : pt 4 0 ≠ pt 1 1 := fun h => by have := pt_inj _ _ _ _ h; norm_num at this
lemma n6 : pt 0 4 ≠ pt 1 1 := fun h => by have := pt_inj _ _ _ _ h; norm_num at this

lemma S4card : S4.card = 4 := card4 _ _ _ _ n1 n2 n3 n4 n5 n6

lemma S4gp : GeneralPosition S4 := by
  intro T hT hTc hcol
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hTc
  rw [Finset.coe_insert, Finset.coe_pair] at hcol
  have hD := col_D _ _ _ hcol
  have hx : x ∈ S4 := hT (by simp)
  have hy : y ∈ S4 := hT (by simp)
  have hz : z ∈ S4 := hT (by simp)
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hxy rfl).elim
    | exact (hxz rfl).elim
    | exact (hyz rfl).elim
    | (simp [D, pt] at hD <;> norm_num at hD)

lemma S4nc : ¬ ConvexPosition S4 := by
  intro h
  apply h (pt 1 1) (by simp [S4])
  have mem : ∀ q ∈ S4, q ≠ pt 1 1 →
      q ∈ convexHull ℝ ((S4.erase (pt 1 1) : Finset E) : Set E) := by
    intro q hq hne
    apply subset_convexHull
    simp [Finset.mem_erase, hne, hq]
  have m00 := mem (pt 0 0) (by simp [S4]) n3
  have m40 := mem (pt 4 0) (by simp [S4]) n5
  have m04 := mem (pt 0 4) (by simp [S4]) n6
  have m22 := (convex_convexHull ℝ _) m40 m04 (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have m11 := (convex_convexHull ℝ _) m00 m22 (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  convert m11 using 1
  ext i
  fin_cases i
  · simp [pt]
    norm_num
  · simp [pt]
    norm_num

lemma gp_mono {S T : Finset E} (h : T ⊆ S) (hS : GeneralPosition S) : GeneralPosition T :=
  fun U hU hc => hS U (hU.trans h) hc

lemma mem3 : 3 ∈ {M : ℕ | ∀ S : Finset E, S.card = M → GeneralPosition S →
    ∃ T ⊆ S, T.card = 3 ∧ ConvexPosition T} := by
  intro S hS hG
  refine ⟨S, subset_rfl, hS, ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hS
  have hD := gpD _ hG a b c (by simp) (by simp) (by simp) hab hac hbc
  intro p hp hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with e | e | e <;> rw [e] at hmem
  · have hm : a ∈ convexHull ℝ ({b, c} : Set E) := by
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have := ins2 _ _ _ hm
    apply hD; rw [← this]; unfold D; ring
  · have hm : b ∈ convexHull ℝ ({a, c} : Set E) := by
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have := ins2 _ _ _ hm
    apply hD; have e2 : D a b c = -D a c b := by unfold D; ring
    rw [e2, this, neg_zero]
  · have hm : c ∈ convexHull ℝ ({a, b} : Set E) := by
      refine convexHull_mono ?_ hmem
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_insert, Finset.coe_singleton, Set.mem_diff,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    exact hD (ins2 _ _ _ hm)

lemma mem5 : 5 ∈ {M : ℕ | ∀ S : Finset E, S.card = M → GeneralPosition S →
    ∃ T ⊆ S, T.card = 4 ∧ ConvexPosition T} := fun S hS hG => klein S hS hG

theorem f3 : f 3 = 3 := by
  apply le_antisymm (Nat.sInf_le mem3)
  apply le_csInf ⟨3, mem3⟩
  intro m hm
  by_contra hlt
  push_neg at hlt
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := S4) (n := m) (by rw [S4card]; omega)
  obtain ⟨T, hT, hTc, -⟩ := hm t htc (gp_mono ht S4gp)
  have := Finset.card_le_card hT
  omega

theorem f4 : f 4 = 5 := by
  apply le_antisymm (Nat.sInf_le mem5)
  apply le_csInf ⟨5, mem5⟩
  intro m hm
  by_contra hlt
  push_neg at hlt
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := S4) (n := m) (by rw [S4card]; omega)
  obtain ⟨T, hT, hTc, hC⟩ := hm t htc (gp_mono ht S4gp)
  have hTS : T = S4 := Finset.eq_of_subset_of_card_le (hT.trans ht) (by rw [S4card, hTc])
  rw [hTS] at hC
  exact S4nc hC

end OMA.H1Proof_happy

theorem OMA.solution : OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2.H1 :=
  ⟨OMA.H1Proof_happy.f3, OMA.H1Proof_happy.f4⟩
