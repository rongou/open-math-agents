import OMAStatements.S_mo_228281

open OMA.S_mo_228281

namespace Mo228281Proof

/-! ### Section 1: Basic Ordered-Field and 2D Orientation Helpers -/

section BasicAlgebra

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

private lemma mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (mul_nonneg ha.le hb.le) (mul_ne_zero ha.ne' hb.ne').symm

private lemma div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_inv]
  exact mul_pos' ha (inv_pos.mpr hb)

private lemma int_cast_inj {a b : ℤ} (h : (a : K) = (b : K)) : a = b :=
  le_antisymm (Int.cast_le.mp h.le) (Int.cast_le.mp h.ge)

private lemma nat_cast_inj {a b : ℕ} (h : (a : K) = (b : K)) : a = b :=
  le_antisymm (Nat.cast_le.mp h.le) (Nat.cast_le.mp h.ge)

private lemma int_cast_eq_zero_iff (a : ℤ) : ((a : K) = 0) ↔ a = 0 := by
  constructor
  · intro h; exact int_cast_inj (h.trans Int.cast_zero.symm)
  · rintro rfl; exact Int.cast_zero

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_cycle (a b c : K × K) :
    orient2D a b c = orient2D b c a := by
  simp only [orient2D]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_swap23 (a b c : K × K) :
    orient2D a c b = -orient2D a b c := by
  simp only [orient2D]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_quad_sum (a b c d : K × K) :
    orient2D a b c + orient2D a c d = orient2D d a b + orient2D b c d := by
  simp only [orient2D]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_diff_eq (a b c d : K × K) :
    orient2D a b c - orient2D a b d = orient2D c d b - orient2D c d a := by
  simp only [orient2D]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_x_cross_eq (a b c d : K × K) :
    orient2D a b c * d.1 - orient2D a b d * c.1 =
      orient2D c d b * a.1 - orient2D c d a * b.1 := by
  simp only [orient2D]; grind

/-! ### Section 2: Part 1 — Plücker–Ptolemy & A₂ Cluster Algebra -/

omit [LinearOrder K] [IsOrderedRing K] in
private lemma part1_plucker (a b c d : K × K) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 a d * det2 b c := by
  simp only [det2]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma a2Seq_2 (x₁ x₂ : K) :
    a2Seq x₁ x₂ 2 = (1 + x₂) / x₁ := rfl

omit [LinearOrder K] [IsOrderedRing K] in
private lemma a2Seq_3 (x₁ x₂ : K) (hx₁ : x₁ ≠ 0) :
    a2Seq x₁ x₂ 3 = (1 + x₁ + x₂) / (x₁ * x₂) := by
  show (1 + (1 + x₂) / x₁) / x₂ = (1 + x₁ + x₂) / (x₁ * x₂)
  rw [one_add_div hx₁, div_div]
  have : x₁ + (1 + x₂) = 1 + x₁ + x₂ := by ac_rfl
  rw [this]

omit [LinearOrder K] [IsOrderedRing K] in
private lemma a2Seq_4 (x₁ x₂ : K) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (h12 : 1 + x₂ ≠ 0) :
    a2Seq x₁ x₂ 4 = (1 + x₁) / x₂ := by
  show (1 + a2Seq x₁ x₂ 3) / a2Seq x₁ x₂ 2 = (1 + x₁) / x₂
  rw [a2Seq_3 x₁ x₂ hx₁, a2Seq_2]
  have h12' : x₁ * x₂ ≠ 0 := mul_ne_zero hx₁ hx₂
  rw [one_add_div h12']
  have hnum : x₁ * x₂ + (1 + x₁ + x₂) = (1 + x₁) * (1 + x₂) := by
    rw [add_mul, one_mul, mul_add, mul_one]; ac_rfl
  rw [hnum, div_div_div_eq]
  have : (1 + x₁) * (1 + x₂) * x₁ / (x₁ * x₂ * (1 + x₂)) =
      ((1 + x₁) * (x₁ * (1 + x₂))) / (x₂ * (x₁ * (1 + x₂))) := by
    congr 1 <;> ac_rfl
  rw [this, mul_div_mul_right _ _ (mul_ne_zero hx₁ h12)]

omit [LinearOrder K] [IsOrderedRing K] in
private lemma a2Seq_5 (x₁ x₂ : K) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (h12 : 1 + x₂ ≠ 0) (h112 : 1 + x₁ + x₂ ≠ 0) :
    a2Seq x₁ x₂ 5 = x₁ := by
  show (1 + a2Seq x₁ x₂ 4) / a2Seq x₁ x₂ 3 = x₁
  rw [a2Seq_4 x₁ x₂ hx₁ hx₂ h12, a2Seq_3 x₁ x₂ hx₁, one_add_div hx₂, div_div_div_eq]
  have hnum : x₂ + (1 + x₁) = 1 + x₁ + x₂ := by ac_rfl
  rw [hnum]
  have : (1 + x₁ + x₂) * (x₁ * x₂) / (x₂ * (1 + x₁ + x₂)) =
      (x₁ * (x₂ * (1 + x₁ + x₂))) / (x₂ * (1 + x₁ + x₂)) := by
    congr 1; ac_rfl
  rw [this, mul_div_cancel_right₀ _ (mul_ne_zero hx₂ h112)]

omit [LinearOrder K] [IsOrderedRing K] in
private lemma a2Seq_6 (x₁ x₂ : K) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (h12 : 1 + x₂ ≠ 0) (h112 : 1 + x₁ + x₂ ≠ 0) (h11 : 1 + x₁ ≠ 0) :
    a2Seq x₁ x₂ 6 = x₂ := by
  show (1 + a2Seq x₁ x₂ 5) / a2Seq x₁ x₂ 4 = x₂
  rw [a2Seq_5 x₁ x₂ hx₁ hx₂ h12 h112, a2Seq_4 x₁ x₂ hx₁ hx₂ h12]
  rw [div_div_eq_mul_div, mul_comm (1 + x₁) x₂, mul_div_cancel_right₀ _ h11]

private lemma part1_a2 (x₁ x₂ : K) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (∀ k : ℕ, 0 < a2Seq x₁ x₂ k) ∧
    a2Seq x₁ x₂ 2 = (1 + x₂) / x₁ ∧
    a2Seq x₁ x₂ 3 = (1 + x₁ + x₂) / (x₁ * x₂) ∧
    a2Seq x₁ x₂ 4 = (1 + x₁) / x₂ ∧
    (∀ k : ℕ, a2Seq x₁ x₂ (k + 5) = a2Seq x₁ x₂ k) := by
  have h01 : (0 : K) < 1 := zero_lt_one
  have h11 : 0 < 1 + x₁ := add_pos h01 hx₁
  have h12 : 0 < 1 + x₂ := add_pos h01 hx₂
  have h112 : 0 < 1 + x₁ + x₂ := add_pos h11 hx₂
  have h2 : a2Seq x₁ x₂ 2 = (1 + x₂) / x₁ := a2Seq_2 x₁ x₂
  have h3 : a2Seq x₁ x₂ 3 = (1 + x₁ + x₂) / (x₁ * x₂) := a2Seq_3 x₁ x₂ hx₁.ne'
  have h4 : a2Seq x₁ x₂ 4 = (1 + x₁) / x₂ := a2Seq_4 x₁ x₂ hx₁.ne' hx₂.ne' h12.ne'
  have h5 : a2Seq x₁ x₂ 5 = x₁ := a2Seq_5 x₁ x₂ hx₁.ne' hx₂.ne' h12.ne' h112.ne'
  have h6 : a2Seq x₁ x₂ 6 = x₂ := a2Seq_6 x₁ x₂ hx₁.ne' hx₂.ne' h12.ne' h112.ne' h11.ne'
  have hper : ∀ k : ℕ, a2Seq x₁ x₂ (k + 5) = a2Seq x₁ x₂ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => exact h5
      | 1 => exact h6
      | m + 2 =>
        show (1 + a2Seq x₁ x₂ (m + 1 + 5)) / a2Seq x₁ x₂ (m + 5) =
          (1 + a2Seq x₁ x₂ (m + 1)) / a2Seq x₁ x₂ m
        rw [ih (m + 1) (Nat.lt_succ_self _), ih m (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
  have hpos : ∀ k : ℕ, 0 < a2Seq x₁ x₂ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => exact hx₁
      | 1 => exact hx₂
      | 2 => rw [h2]; exact div_pos' h12 hx₁
      | 3 => rw [h3]; exact div_pos' h112 (mul_pos' hx₁ hx₂)
      | 4 => rw [h4]; exact div_pos' h11 hx₂
      | m + 5 =>
        rw [hper m]
        exact ih m (Nat.lt_add_of_pos_right (by decide))
  exact ⟨hpos, h2, h3, h4, hper⟩

/-! ### Section 3: Part 2 — Exact Geometric Flip Criterion -/

private lemma part2_flip_criterion (a b c d : K × K)
    (h1 : 0 < orient2D a b c) (h2 : 0 < orient2D a c d) :
    segProperIntersect a c b d ↔ (0 < orient2D b c d ∧ 0 < orient2D d a b) := by
  have hacb : orient2D a c b < 0 := by
    rw [orient2D_swap23]; exact neg_lt_zero.mpr h1
  have hbda : orient2D b d a = orient2D d a b := orient2D_cycle b d a
  have hbdc : orient2D b d c = -orient2D b c d := orient2D_swap23 b c d
  have hsum : 0 < orient2D d a b + orient2D b c d := by
    rw [← orient2D_quad_sum a b c d]; exact add_pos h1 h2
  constructor
  · rintro ⟨_, hbd⟩
    rw [hbda, hbdc] at hbd
    rcases hbd with ⟨hdab, hneg⟩ | ⟨hdab, hpos⟩
    · exact ⟨neg_lt_zero.mp hneg, hdab⟩
    · exfalso
      have hbcd : orient2D b c d < 0 := neg_pos.mp hpos
      exact not_lt_of_gt hsum (add_neg hdab hbcd)
  · rintro ⟨hbcd, hdab⟩
    refine ⟨Or.inr ⟨hacb, h2⟩, Or.inl ⟨?_, ?_⟩⟩
    · rw [hbda]; exact hdab
    · rw [hbdc]; exact neg_lt_zero.mpr hbcd

/-! ### Section 4: Integer-Coordinate Polygon Lifting Bridge for Part 3 -/

private def zDet2 (a b : ℤ × ℤ) : ℤ :=
  a.1 * b.2 - a.2 * b.1

private def zOrient2D (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def zOnSeg (p a b : ℤ × ℤ) : Bool :=
  decide (zOrient2D a b p = 0 ∧
    min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2)

private def zSegProperIntersect (a b c d : ℤ × ℤ) : Bool :=
  decide (((0 < zOrient2D a b c ∧ zOrient2D a b d < 0) ∨
    (zOrient2D a b c < 0 ∧ 0 < zOrient2D a b d)) ∧
    ((0 < zOrient2D c d a ∧ zOrient2D c d b < 0) ∨
    (zOrient2D c d a < 0 ∧ 0 < zOrient2D c d b)))

private def zSegIntersect (a b c d : ℤ × ℤ) : Bool :=
  zSegProperIntersect a b c d ||
  zOnSeg c a b || zOnSeg d a b || zOnSeg a c d || zOnSeg b c d

private def zInCCWCone (prev v nxt q : ℤ × ℤ) : Bool :=
  decide ((0 < zOrient2D prev v nxt ∧ 0 < zOrient2D prev v q ∧ 0 < zOrient2D v nxt q) ∨
    (zOrient2D prev v nxt < 0 ∧ (0 < zOrient2D prev v q ∨ 0 < zOrient2D v nxt q)))

private def zPolyArea2 (Q : Fin 5 → ℤ × ℤ) : ℤ :=
  zDet2 (Q ⟨0, by decide⟩) (Q ⟨1, by decide⟩) +
  zDet2 (Q ⟨1, by decide⟩) (Q ⟨2, by decide⟩) +
  zDet2 (Q ⟨2, by decide⟩) (Q ⟨3, by decide⟩) +
  zDet2 (Q ⟨3, by decide⟩) (Q ⟨4, by decide⟩) +
  zDet2 (Q ⟨4, by decide⟩) (Q ⟨0, by decide⟩)

private def zIsSimpleCCW5 (Q : Fin 5 → ℤ × ℤ) : Bool :=
  decide ((∀ i j : Fin 5, Q i = Q j → i = j) ∧
    (∀ i : Fin 5, zOrient2D (Q (finPrev i)) (Q i) (Q (finNext i)) ≠ 0) ∧
    (∀ i j : Fin 5, i ≠ j → j ≠ finNext i → i ≠ finNext j →
      zSegIntersect (Q i) (Q (finNext i)) (Q j) (Q (finNext j)) = false) ∧
    0 < zPolyArea2 Q)

private def zHasReflex5 (Q : Fin 5 → ℤ × ℤ) : Bool :=
  decide (∃ i : Fin 5, zOrient2D (Q (finPrev i)) (Q i) (Q (finNext i)) < 0)

private def zIsInternalDiag5 (Q : Fin 5 → ℤ × ℤ) (i j : Fin 5) : Bool :=
  decide (i ≠ j ∧ j ≠ finNext i ∧ i ≠ finNext j ∧
    zInCCWCone (Q (finPrev i)) (Q i) (Q (finNext i)) (Q j) = true ∧
    zInCCWCone (Q (finPrev j)) (Q j) (Q (finNext j)) (Q i) = true ∧
    (∀ k : Fin 5, k ≠ i → k ≠ j → zOnSeg (Q k) (Q i) (Q j) = false) ∧
    (∀ k : Fin 5, k ≠ i → k ≠ j → finNext k ≠ i → finNext k ≠ j →
      zSegProperIntersect (Q i) (Q j) (Q k) (Q (finNext k)) = false))

private def liftPt (p : ℤ × ℤ) : K × K := ((p.1 : K), (p.2 : K))

private def liftPoly5 (Q : Fin 5 → ℤ × ℤ) : Fin 5 → K × K := fun i => liftPt (Q i)

private lemma int_cast_min (a b : ℤ) : min (a : K) (b : K) = ((min a b : ℤ) : K) := by
  by_cases h : a ≤ b
  · rw [min_eq_left (Int.cast_le.mpr h), min_eq_left h]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right (Int.cast_le.mpr h'), min_eq_right h']

private lemma int_cast_max (a b : ℤ) : max (a : K) (b : K) = ((max a b : ℤ) : K) := by
  by_cases h : a ≤ b
  · rw [max_eq_right (Int.cast_le.mpr h), max_eq_right h]
  · have h' : b ≤ a := le_of_not_ge h
    rw [max_eq_left (Int.cast_le.mpr h'), max_eq_left h']

omit [LinearOrder K] [IsOrderedRing K] in
private lemma det2_lift (a b : ℤ × ℤ) :
    det2 (liftPt (K := K) a) (liftPt b) = ((zDet2 a b : ℤ) : K) := by
  simp only [det2, liftPt, zDet2, Int.cast_sub, Int.cast_mul]

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_lift (a b c : ℤ × ℤ) :
    orient2D (liftPt (K := K) a) (liftPt b) (liftPt c) = ((zOrient2D a b c : ℤ) : K) := by
  simp only [orient2D, liftPt, zOrient2D, Int.cast_sub, Int.cast_mul]

private lemma onSeg_lift (p a b : ℤ × ℤ) :
    onSeg (liftPt (K := K) p) (liftPt a) (liftPt b) ↔ zOnSeg p a b = true := by
  simp only [onSeg, zOnSeg, orient2D_lift, decide_eq_true_eq,
    int_cast_eq_zero_iff]
  simp only [liftPt, int_cast_min, int_cast_max, Int.cast_le]

private lemma segProperIntersect_lift (a b c d : ℤ × ℤ) :
    segProperIntersect (liftPt (K := K) a) (liftPt b) (liftPt c) (liftPt d) ↔
      zSegProperIntersect a b c d = true := by
  simp only [segProperIntersect, zSegProperIntersect, orient2D_lift, decide_eq_true_eq,
    Int.cast_pos, Int.cast_lt_zero]

private lemma segIntersect_lift (a b c d : ℤ × ℤ) :
    segIntersect (liftPt (K := K) a) (liftPt b) (liftPt c) (liftPt d) ↔
      zSegIntersect a b c d = true := by
  simp only [segIntersect, zSegIntersect, Bool.or_eq_true,
    segProperIntersect_lift, onSeg_lift]
  tauto

private lemma inCCWCone_lift (prev v nxt q : ℤ × ℤ) :
    inCCWCone (liftPt (K := K) prev) (liftPt v) (liftPt nxt) (liftPt q) ↔
      zInCCWCone prev v nxt q = true := by
  simp only [inCCWCone, zInCCWCone, orient2D_lift, decide_eq_true_eq,
    Int.cast_pos, Int.cast_lt_zero]

omit [LinearOrder K] [IsOrderedRing K] in
private lemma polyArea2_lift5 (Q : Fin 5 → ℤ × ℤ) :
    polyArea2 (liftPoly5 (K := K) Q) = ((zPolyArea2 Q : ℤ) : K) := by
  simp only [polyArea2, sumFin, liftPoly5, det2_lift, zPolyArea2, Int.cast_add, zero_add]
  rfl

private lemma isSimpleCCW5_of_z (Q : Fin 5 → ℤ × ℤ) (h : zIsSimpleCCW5 Q = true) :
    IsSimpleCCWPolygon (liftPoly5 (K := K) Q) := by
  simp only [zIsSimpleCCW5, decide_eq_true_eq] at h
  rcases h with ⟨hinj, hne, hseg, harea⟩
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply hinj i j
    have h1 : (Q i).1 = (Q j).1 := int_cast_inj (congrArg Prod.fst hij)
    have h2 : (Q i).2 = (Q j).2 := int_cast_inj (congrArg Prod.snd hij)
    exact Prod.ext h1 h2
  · intro i
    simp only [liftPoly5, orient2D_lift]
    intro hz
    exact hne i ((int_cast_eq_zero_iff (K := K) _).mp hz)
  · intro i j h1 h2 h3
    simp only [liftPoly5, segIntersect_lift]
    intro ht
    have hf := hseg i j h1 h2 h3
    rw [ht] at hf
    exact Bool.noConfusion hf
  · rw [polyArea2_lift5]
    exact Int.cast_pos.mpr harea

private lemma hasReflex5_iff_z (Q : Fin 5 → ℤ × ℤ) :
    HasReflexVertex (liftPoly5 (K := K) Q) ↔ zHasReflex5 Q = true := by
  simp only [HasReflexVertex, zHasReflex5, liftPoly5, orient2D_lift,
    decide_eq_true_eq, Int.cast_lt_zero]

private lemma isInternalDiag5_iff_z (Q : Fin 5 → ℤ × ℤ) (i j : Fin 5) :
    IsInternalDiag (liftPoly5 (K := K) Q) i j ↔ zIsInternalDiag5 Q i j = true := by
  simp only [IsInternalDiag, zIsInternalDiag5, liftPoly5, decide_eq_true_eq,
    inCCWCone_lift, onSeg_lift, segProperIntersect_lift, Bool.eq_false_iff]

/-! ### Concrete Integer Pentagons P₅, P₃, P₂, P₁ -/

private def Q5 : Fin 5 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩ => (5, 3)
  | ⟨3, _⟩ => (2, 5)
  | ⟨4, _⟩ => (-1, 3)

private def Q3 : Fin 5 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩ => (3, 2)
  | ⟨3, _⟩ => (4, 4)
  | ⟨4, _⟩ => (0, 4)

private def Q2 : Fin 5 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩ => (2, 1)
  | ⟨3, _⟩ => (4, 4)
  | ⟨4, _⟩ => (0, 4)

private def Q1 : Fin 5 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (4, 4)
  | ⟨4, _⟩ => (0, 4)

private lemma Q5_simple : zIsSimpleCCW5 Q5 = true := by decide
private lemma Q5_noreflex : zHasReflex5 Q5 = false := by decide
private lemma Q5_d02 : zIsInternalDiag5 Q5 ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide
private lemma Q5_d03 : zIsInternalDiag5 Q5 ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide
private lemma Q5_d13 : zIsInternalDiag5 Q5 ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide
private lemma Q5_d14 : zIsInternalDiag5 Q5 ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide
private lemma Q5_d24 : zIsInternalDiag5 Q5 ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide

private lemma Q3_simple : zIsSimpleCCW5 Q3 = true := by decide
private lemma Q3_reflex : zHasReflex5 Q3 = true := by decide
private lemma Q3_d02 : zIsInternalDiag5 Q3 ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide
private lemma Q3_d03 : zIsInternalDiag5 Q3 ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide
private lemma Q3_d13 : zIsInternalDiag5 Q3 ⟨1, by decide⟩ ⟨3, by decide⟩ = false := by decide
private lemma Q3_d14 : zIsInternalDiag5 Q3 ⟨1, by decide⟩ ⟨4, by decide⟩ = true := by decide
private lemma Q3_d24 : zIsInternalDiag5 Q3 ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide

private lemma Q2_simple : zIsSimpleCCW5 Q2 = true := by decide
private lemma Q2_reflex : zHasReflex5 Q2 = true := by decide
private lemma Q2_d02 : zIsInternalDiag5 Q2 ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide
private lemma Q2_d03 : zIsInternalDiag5 Q2 ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide
private lemma Q2_d13 : zIsInternalDiag5 Q2 ⟨1, by decide⟩ ⟨3, by decide⟩ = false := by decide
private lemma Q2_d14 : zIsInternalDiag5 Q2 ⟨1, by decide⟩ ⟨4, by decide⟩ = false := by decide
private lemma Q2_d24 : zIsInternalDiag5 Q2 ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide

private lemma Q1_simple : zIsSimpleCCW5 Q1 = true := by decide
private lemma Q1_reflex : zHasReflex5 Q1 = true := by decide
private lemma Q1_d02 : zIsInternalDiag5 Q1 ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide
private lemma Q1_d03 : zIsInternalDiag5 Q1 ⟨0, by decide⟩ ⟨3, by decide⟩ = false := by decide
private lemma Q1_d13 : zIsInternalDiag5 Q1 ⟨1, by decide⟩ ⟨3, by decide⟩ = false := by decide
private lemma Q1_d14 : zIsInternalDiag5 Q1 ⟨1, by decide⟩ ⟨4, by decide⟩ = false := by decide
private lemma Q1_d24 : zIsInternalDiag5 Q1 ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide

private lemma part3_pentagons :
    ∃ P₅ P₃ P₂ P₁ : Fin 5 → K × K,
      (IsSimpleCCWPolygon P₅ ∧ ¬ HasReflexVertex P₅ ∧
        pentInternalDiagCount P₅ = 5 ∧ pentTriangCount P₅ = 5 ∧
        (∀ T : PentTriang, IsValidPentTriang P₅ T ∧ pentFlipDegree P₅ T = 2)) ∧
      (IsSimpleCCWPolygon P₃ ∧ HasReflexVertex P₃ ∧
        pentInternalDiagCount P₃ = 4 ∧ pentTriangCount P₃ = 3 ∧
        IsValidPentTriang P₃ .t02_03 ∧ pentFlipDegree P₃ .t02_03 = 1 ∧
        IsValidPentTriang P₃ .t02_24 ∧ pentFlipDegree P₃ .t02_24 = 2 ∧
        IsValidPentTriang P₃ .t14_24 ∧ pentFlipDegree P₃ .t14_24 = 1) ∧
      (IsSimpleCCWPolygon P₂ ∧ HasReflexVertex P₂ ∧
        pentInternalDiagCount P₂ = 3 ∧ pentTriangCount P₂ = 2 ∧
        IsValidPentTriang P₂ .t02_03 ∧ IsValidPentTriang P₂ .t02_24 ∧
        pentFlipAdj P₂ .t02_03 .t02_24 ∧
        (∀ T : PentTriang, IsValidPentTriang P₂ T →
          (pentTriangDiags T).1 = (⟨0, by decide⟩, ⟨2, by decide⟩) ∨
          (pentTriangDiags T).2 = (⟨0, by decide⟩, ⟨2, by decide⟩))) ∧
      (IsSimpleCCWPolygon P₁ ∧ HasReflexVertex P₁ ∧
        pentInternalDiagCount P₁ = 2 ∧ pentTriangCount P₁ = 1 ∧
        IsValidPentTriang P₁ .t02_24 ∧ pentFlipDegree P₁ .t02_24 = 0) := by
  refine ⟨liftPoly5 Q5, liftPoly5 Q3, liftPoly5 Q2, liftPoly5 Q1, ?_, ?_, ?_, ?_⟩
  -- P5
  · have hd02 : IsInternalDiag (liftPoly5 (K := K) Q5) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      (isInternalDiag5_iff_z Q5 _ _).mpr Q5_d02
    have hd03 : IsInternalDiag (liftPoly5 (K := K) Q5) ⟨0, by decide⟩ ⟨3, by decide⟩ :=
      (isInternalDiag5_iff_z Q5 _ _).mpr Q5_d03
    have hd13 : IsInternalDiag (liftPoly5 (K := K) Q5) ⟨1, by decide⟩ ⟨3, by decide⟩ :=
      (isInternalDiag5_iff_z Q5 _ _).mpr Q5_d13
    have hd14 : IsInternalDiag (liftPoly5 (K := K) Q5) ⟨1, by decide⟩ ⟨4, by decide⟩ :=
      (isInternalDiag5_iff_z Q5 _ _).mpr Q5_d14
    have hd24 : IsInternalDiag (liftPoly5 (K := K) Q5) ⟨2, by decide⟩ ⟨4, by decide⟩ :=
      (isInternalDiag5_iff_z Q5 _ _).mpr Q5_d24
    have hv : ∀ T : PentTriang, IsValidPentTriang (liftPoly5 (K := K) Q5) T := by
      intro T; cases T <;> exact ⟨by assumption, by assumption⟩
    refine ⟨isSimpleCCW5_of_z Q5 Q5_simple, ?_, ?_, ?_, ?_⟩
    · rw [hasReflex5_iff_z, Q5_noreflex]; exact Bool.noConfusion
    · simp only [pentInternalDiagCount, hd02, hd03, hd13, hd14, hd24, ite_true]
    · simp only [pentTriangCount, hv, ite_true]
    · intro T
      refine ⟨hv T, ?_⟩
      cases T <;>
        simp only [pentFlipDegree, pentFlipAdj, pentTriangDiags, hv, ne_eq,
          reduceCtorEq, not_true_eq_false, false_and, not_false_eq_true, Prod.mk.injEq,
          Fin.mk.injEq, OfNat.ofNat_ne_zero, zero_ne_one, Nat.reduceEqDiff, and_false,
          and_self, or_self, or_true, or_false, ite_true, ite_false]
  -- P3
  · have hd02 : IsInternalDiag (liftPoly5 (K := K) Q3) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      (isInternalDiag5_iff_z Q3 _ _).mpr Q3_d02
    have hd03 : IsInternalDiag (liftPoly5 (K := K) Q3) ⟨0, by decide⟩ ⟨3, by decide⟩ :=
      (isInternalDiag5_iff_z Q3 _ _).mpr Q3_d03
    have hd13 : ¬ IsInternalDiag (liftPoly5 (K := K) Q3) ⟨1, by decide⟩ ⟨3, by decide⟩ := by
      rw [isInternalDiag5_iff_z, Q3_d13]; exact Bool.noConfusion
    have hd14 : IsInternalDiag (liftPoly5 (K := K) Q3) ⟨1, by decide⟩ ⟨4, by decide⟩ :=
      (isInternalDiag5_iff_z Q3 _ _).mpr Q3_d14
    have hd24 : IsInternalDiag (liftPoly5 (K := K) Q3) ⟨2, by decide⟩ ⟨4, by decide⟩ :=
      (isInternalDiag5_iff_z Q3 _ _).mpr Q3_d24
    have hv1 : IsValidPentTriang (liftPoly5 (K := K) Q3) .t02_03 := ⟨hd02, hd03⟩
    have hv2 : IsValidPentTriang (liftPoly5 (K := K) Q3) .t02_24 := ⟨hd02, hd24⟩
    have hv3 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q3) .t03_13 := fun h => hd13 h.2
    have hv4 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q3) .t13_14 := fun h => hd13 h.1
    have hv5 : IsValidPentTriang (liftPoly5 (K := K) Q3) .t14_24 := ⟨hd14, hd24⟩
    refine ⟨isSimpleCCW5_of_z Q3 Q3_simple, (hasReflex5_iff_z Q3).mpr Q3_reflex, ?_, ?_,
      hv1, ?_, hv2, ?_, hv5, ?_⟩
    · simp only [pentInternalDiagCount, hd02, hd03, hd13, hd14, hd24, ite_true, ite_false]
    · simp only [pentTriangCount, hv1, hv2, hv3, hv4, hv5, ite_true, ite_false]
    · simp only [pentFlipDegree, pentFlipAdj, pentTriangDiags, hv1, hv2, hv3, hv4, hv5,
        false_and, and_false, ne_eq, reduceCtorEq, not_true_eq_false,
        not_false_eq_true, Prod.mk.injEq, Fin.mk.injEq, Nat.reduceEqDiff, and_self,
        or_self, or_true, or_false, ite_true, ite_false]
    · simp only [pentFlipDegree, pentFlipAdj, pentTriangDiags, hv1, hv2, hv3, hv4, hv5,
        false_and, and_false, ne_eq, reduceCtorEq, not_true_eq_false,
        not_false_eq_true, Prod.mk.injEq, Fin.mk.injEq, Nat.reduceEqDiff, and_self,
        or_self, or_true, or_false, ite_true, ite_false]
    · simp only [pentFlipDegree, pentFlipAdj, pentTriangDiags, hv1, hv2, hv3, hv4, hv5,
        false_and, and_false, ne_eq, reduceCtorEq, not_true_eq_false,
        not_false_eq_true, Prod.mk.injEq, Fin.mk.injEq, Nat.reduceEqDiff, and_self,
        or_self, or_true, or_false, ite_true, ite_false]
  -- P2
  · have hd02 : IsInternalDiag (liftPoly5 (K := K) Q2) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      (isInternalDiag5_iff_z Q2 _ _).mpr Q2_d02
    have hd03 : IsInternalDiag (liftPoly5 (K := K) Q2) ⟨0, by decide⟩ ⟨3, by decide⟩ :=
      (isInternalDiag5_iff_z Q2 _ _).mpr Q2_d03
    have hd13 : ¬ IsInternalDiag (liftPoly5 (K := K) Q2) ⟨1, by decide⟩ ⟨3, by decide⟩ := by
      rw [isInternalDiag5_iff_z, Q2_d13]; exact Bool.noConfusion
    have hd14 : ¬ IsInternalDiag (liftPoly5 (K := K) Q2) ⟨1, by decide⟩ ⟨4, by decide⟩ := by
      rw [isInternalDiag5_iff_z, Q2_d14]; exact Bool.noConfusion
    have hd24 : IsInternalDiag (liftPoly5 (K := K) Q2) ⟨2, by decide⟩ ⟨4, by decide⟩ :=
      (isInternalDiag5_iff_z Q2 _ _).mpr Q2_d24
    have hv1 : IsValidPentTriang (liftPoly5 (K := K) Q2) .t02_03 := ⟨hd02, hd03⟩
    have hv2 : IsValidPentTriang (liftPoly5 (K := K) Q2) .t02_24 := ⟨hd02, hd24⟩
    have hv3 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q2) .t03_13 := fun h => hd13 h.2
    have hv4 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q2) .t13_14 := fun h => hd13 h.1
    have hv5 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q2) .t14_24 := fun h => hd14 h.1
    refine ⟨isSimpleCCW5_of_z Q2 Q2_simple, (hasReflex5_iff_z Q2).mpr Q2_reflex, ?_, ?_,
      hv1, hv2, ?_, ?_⟩
    · simp only [pentInternalDiagCount, hd02, hd03, hd13, hd14, hd24, ite_true, ite_false]
    · simp only [pentTriangCount, hv1, hv2, hv3, hv4, hv5, ite_true, ite_false]
    · exact ⟨hv1, hv2, by decide, Or.inl rfl⟩
    · intro T hT
      cases T
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact False.elim (hv3 hT)
      · exact False.elim (hv4 hT)
      · exact False.elim (hv5 hT)
  -- P1
  · have hd02 : IsInternalDiag (liftPoly5 (K := K) Q1) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      (isInternalDiag5_iff_z Q1 _ _).mpr Q1_d02
    have hd03 : ¬ IsInternalDiag (liftPoly5 (K := K) Q1) ⟨0, by decide⟩ ⟨3, by decide⟩ := by
      rw [isInternalDiag5_iff_z, Q1_d03]; exact Bool.noConfusion
    have hd13 : ¬ IsInternalDiag (liftPoly5 (K := K) Q1) ⟨1, by decide⟩ ⟨3, by decide⟩ := by
      rw [isInternalDiag5_iff_z, Q1_d13]; exact Bool.noConfusion
    have hd14 : ¬ IsInternalDiag (liftPoly5 (K := K) Q1) ⟨1, by decide⟩ ⟨4, by decide⟩ := by
      rw [isInternalDiag5_iff_z, Q1_d14]; exact Bool.noConfusion
    have hd24 : IsInternalDiag (liftPoly5 (K := K) Q1) ⟨2, by decide⟩ ⟨4, by decide⟩ :=
      (isInternalDiag5_iff_z Q1 _ _).mpr Q1_d24
    have hv1 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q1) .t02_03 := fun h => hd03 h.2
    have hv2 : IsValidPentTriang (liftPoly5 (K := K) Q1) .t02_24 := ⟨hd02, hd24⟩
    have hv3 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q1) .t03_13 := fun h => hd03 h.1
    have hv4 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q1) .t13_14 := fun h => hd13 h.1
    have hv5 : ¬ IsValidPentTriang (liftPoly5 (K := K) Q1) .t14_24 := fun h => hd14 h.1
    refine ⟨isSimpleCCW5_of_z Q1 Q1_simple, (hasReflex5_iff_z Q1).mpr Q1_reflex, ?_, ?_,
      hv2, ?_⟩
    · simp only [pentInternalDiagCount, hd02, hd03, hd13, hd14, hd24, ite_true, ite_false]
    · simp only [pentTriangCount, hv1, hv2, hv3, hv4, hv5, ite_true, ite_false]
    · simp only [pentFlipDegree, pentFlipAdj, hv1, hv2, hv3, hv4, hv5,
        false_and, and_false, ne_eq, not_true_eq_false, ite_false]

/-! ### Section 5: Part 4A — Sharp Combinatorial Gap (No 4-Triangulation Pentagon) -/

omit [IsOrderedRing K] in
private lemma part4_no_four (P : Fin 5 → K × K) :
    pentTriangCount P ≠ 4 ∧ (pentInternalDiagCount P ≤ 4 → pentTriangCount P ≤ 3) := by
  by_cases h02 : IsInternalDiag P ⟨0, by decide⟩ ⟨2, by decide⟩ <;>
  by_cases h03 : IsInternalDiag P ⟨0, by decide⟩ ⟨3, by decide⟩ <;>
  by_cases h13 : IsInternalDiag P ⟨1, by decide⟩ ⟨3, by decide⟩ <;>
  by_cases h14 : IsInternalDiag P ⟨1, by decide⟩ ⟨4, by decide⟩ <;>
  by_cases h24 : IsInternalDiag P ⟨2, by decide⟩ ⟨4, by decide⟩ <;>
  simp only [pentTriangCount, pentInternalDiagCount, IsValidPentTriang, pentTriangDiags,
    h02, h03, h13, h14, h24, and_true, and_false, ite_true, ite_false] <;>
  decide

/-! ### Section 6: Part 4B — General n-gon (n ≥ 5) Rigid Parabolic-Fan Deflation -/

private def rigidPoly (n : ℕ) (i : Fin n) : K × K :=
  if i.1 = 0 then (((n - 2 : ℕ) : K), (-1 : K))
  else
    let x : K := ((n - 1 - i.1 : ℕ) : K)
    (x, x * x)

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_parabola_three (a b c : K) :
    orient2D (a, a * a) (b, b * b) (c, c * c) = (b - a) * (c - a) * (c - b) := by
  simp only [orient2D]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma orient2D_parabola_apex (a b m : K) :
    orient2D (a, a * a) (b, b * b) (m, -1) =
      (a - b) * (1 + a * a + (a + b) * (m - a)) := by
  simp only [orient2D]; grind

private lemma rigidPoly_chain_neg {n : ℕ} (i j k : Fin n)
    (hi : 1 ≤ i.1) (hij : i.1 < j.1) (hjk : j.1 < k.1) :
    orient2D (rigidPoly (K := K) n i) (rigidPoly n j) (rigidPoly n k) < 0 := by
  have hi0 : i.1 ≠ 0 := by omega
  have hj0 : j.1 ≠ 0 := by omega
  have hk0 : k.1 ≠ 0 := by omega
  simp only [rigidPoly, hi0, hj0, hk0, ite_false]
  rw [orient2D_parabola_three]
  have h1 : (n - 1 - j.1 : ℕ) < n - 1 - i.1 := by omega
  have h2 : (n - 1 - k.1 : ℕ) < n - 1 - i.1 := by omega
  have h3 : (n - 1 - k.1 : ℕ) < n - 1 - j.1 := by omega
  have hd1 : ((n - 1 - j.1 : ℕ) : K) - ((n - 1 - i.1 : ℕ) : K) < 0 :=
    sub_neg.mpr (Nat.cast_lt.mpr h1)
  have hd2 : ((n - 1 - k.1 : ℕ) : K) - ((n - 1 - i.1 : ℕ) : K) < 0 :=
    sub_neg.mpr (Nat.cast_lt.mpr h2)
  have hd3 : ((n - 1 - k.1 : ℕ) : K) - ((n - 1 - j.1 : ℕ) : K) < 0 :=
    sub_neg.mpr (Nat.cast_lt.mpr h3)
  have h12 : 0 < (((n - 1 - j.1 : ℕ) : K) - ((n - 1 - i.1 : ℕ) : K)) *
      (((n - 1 - k.1 : ℕ) : K) - ((n - 1 - i.1 : ℕ) : K)) := by
    have := mul_pos' (neg_pos.mpr hd1) (neg_pos.mpr hd2)
    rwa [neg_mul_neg] at this
  have h123 := mul_pos' h12 (neg_pos.mpr hd3)
  rw [mul_neg] at h123
  exact neg_pos.mp h123

private lemma rigidPoly_apex_pos {n : ℕ} (hn : 5 ≤ n) (i j : Fin n)
    (hi : 1 ≤ i.1) (hij : i.1 < j.1) :
    0 < orient2D (rigidPoly (K := K) n i) (rigidPoly n j) (rigidPoly n ⟨0, by omega⟩) := by
  have hi0 : i.1 ≠ 0 := by omega
  have hj0 : j.1 ≠ 0 := by omega
  simp only [rigidPoly, hi0, hj0, ite_false, ite_true]
  rw [orient2D_parabola_apex]
  have h1 : (n - 1 - j.1 : ℕ) < n - 1 - i.1 := by omega
  have h2 : n - 1 - i.1 ≤ n - 2 := by omega
  have ha_sub_b : 0 < ((n - 1 - i.1 : ℕ) : K) - ((n - 1 - j.1 : ℕ) : K) :=
    sub_pos.mpr (Nat.cast_lt.mpr h1)
  have ha0 : (0 : K) ≤ ((n - 1 - i.1 : ℕ) : K) := Nat.cast_nonneg _
  have hb0 : (0 : K) ≤ ((n - 1 - j.1 : ℕ) : K) := Nat.cast_nonneg _
  have hm_sub_a : (0 : K) ≤ ((n - 2 : ℕ) : K) - ((n - 1 - i.1 : ℕ) : K) :=
    sub_nonneg.mpr (Nat.cast_le.mpr h2)
  have hfac : 0 < (1 : K) + ((n - 1 - i.1 : ℕ) : K) * ((n - 1 - i.1 : ℕ) : K) +
      (((n - 1 - i.1 : ℕ) : K) + ((n - 1 - j.1 : ℕ) : K)) *
        (((n - 2 : ℕ) : K) - ((n - 1 - i.1 : ℕ) : K)) :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha0 ha0))
      (mul_nonneg (add_nonneg ha0 hb0) hm_sub_a)
  exact mul_pos' ha_sub_b hfac

private lemma finNext_val {n : ℕ} (i : Fin n) :
    (finNext i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  simp only [finNext]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self]

private lemma finPrev_val {n : ℕ} (i : Fin n) :
    (finPrev i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  simp only [finPrev]
  split_ifs with h
  · rw [h, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have : i.1 + n - 1 = (i.1 - 1) + n := by omega
    rw [this, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

omit [LinearOrder K] [IsOrderedRing K] in
private lemma det2_orient2D_rel (a b c : K × K) :
    orient2D a b c = det2 a b + det2 b c + det2 c a := by
  simp only [orient2D, det2]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma det2_anti (a b : K × K) : det2 b a = -det2 a b := by
  simp only [det2]; grind

omit [LinearOrder K] [IsOrderedRing K] in
private lemma sumFin_congr {m : ℕ} (f g : Fin m → K) (h : ∀ i, f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
      h ⟨m, Nat.lt_succ_self m⟩]

private lemma sumFin_pos {m : ℕ} (hm : 0 < m) (f : Fin m → K) (hf : ∀ i, 0 < f i) :
    0 < sumFin m f := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumFin]
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp only [sumFin, zero_add]; exact hf ⟨0, Nat.lt_succ_self 0⟩
    · exact add_pos (ih hm' (fun i => f i.castSucc) (fun i => hf i.castSucc))
        (hf ⟨m, Nat.lt_succ_self m⟩)

omit [LinearOrder K] [IsOrderedRing K] in
private lemma sumFin_shoelace {n : ℕ} (P : Fin n → K × K) (h0 : 0 < n) :
    ∀ m : ℕ, (hm : m + 1 < n) →
      sumFin (m + 1) (fun i => det2 (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩)) +
        det2 (P ⟨m + 1, hm⟩) (P ⟨0, h0⟩) =
      sumFin m (fun k => orient2D (P ⟨0, h0⟩) (P ⟨k.1 + 1, by omega⟩) (P ⟨k.1 + 2, by omega⟩)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [sumFin, zero_add]
    rw [det2_anti (P ⟨0, h0⟩) (P ⟨1, hm⟩), add_neg_cancel]
  | succ m ih =>
    intro hm
    have hm' : m + 1 < n := by omega
    change (sumFin (m + 1) (fun i : Fin (m + 1) =>
        det2 (P ⟨i.1, by omega⟩) (P ⟨i.1 + 1, by omega⟩)) +
        det2 (P ⟨m + 1, hm'⟩) (P ⟨m + 2, hm⟩)) +
        det2 (P ⟨m + 2, hm⟩) (P ⟨0, h0⟩) =
      sumFin m (fun k : Fin m =>
        orient2D (P ⟨0, h0⟩) (P ⟨k.1 + 1, by omega⟩) (P ⟨k.1 + 2, by omega⟩)) +
      orient2D (P ⟨0, h0⟩) (P ⟨m + 1, hm'⟩) (P ⟨m + 2, hm⟩)
    rw [← ih hm', det2_orient2D_rel, det2_anti (P ⟨m + 1, hm'⟩) (P ⟨0, h0⟩)]
    grind

private lemma rigidPoly_area_pos {n : ℕ} (hn : 5 ≤ n) :
    0 < polyArea2 (rigidPoly (K := K) n) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      have hshoelace := sumFin_shoelace (rigidPoly (K := K) (r + 2))
        (Nat.succ_pos (r + 1)) r (Nat.lt_succ_self (r + 1))
      have harea : polyArea2 (rigidPoly (K := K) (r + 2)) =
          sumFin (r + 1) (fun i => det2 (rigidPoly (K := K) (r + 2) ⟨i.1, by omega⟩)
            (rigidPoly (K := K) (r + 2) ⟨i.1 + 1, by omega⟩)) +
          det2 (rigidPoly (K := K) (r + 2) ⟨r + 1, Nat.lt_succ_self (r + 1)⟩)
            (rigidPoly (K := K) (r + 2) ⟨0, Nat.succ_pos (r + 1)⟩) := by
        change sumFin (r + 1) (fun i : Fin (r + 1) => det2 (rigidPoly (K := K) (r + 2) i.castSucc) (rigidPoly (K := K) (r + 2) (finNext i.castSucc))) + det2 (rigidPoly (K := K) (r + 2) ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) (rigidPoly (K := K) (r + 2) (finNext ⟨r + 1, Nat.lt_succ_self (r + 1)⟩)) = _
        congr 1
        · apply sumFin_congr
          intro i
          have hnxt : finNext (i.castSucc : Fin (r + 2)) = ⟨i.1 + 1, by omega⟩ := by
            ext; rw [finNext_val]; simp only [Fin.val_castSucc, if_pos (Nat.add_lt_add_right i.2 1)]
          rw [hnxt]; rfl
        · have hnxt : finNext (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) =
              ⟨0, Nat.succ_pos (r + 1)⟩ := by
            ext; rw [finNext_val]; simp only [lt_self_iff_false, ↓reduceIte]
          rw [hnxt]
      rw [harea, hshoelace]
      apply sumFin_pos (by omega)
      intro k
      rw [orient2D_cycle]
      exact rigidPoly_apex_pos hn ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩
        (by dsimp; omega) (by dsimp; omega)

private lemma not_segIntersect_of_x_sep {a b c d : K × K}
    (hac : a.1 < c.1) (had : a.1 < d.1) (hbc : b.1 < c.1) (hbd : b.1 < d.1) :
    ¬ segIntersect a b c d := by
  have hmax_lt_min : max a.1 b.1 < min c.1 d.1 :=
    lt_min (max_lt hac hbc) (max_lt had hbd)
  have hnot_on : ∀ p q r : K × K, max q.1 r.1 < p.1 → ¬ onSeg p q r := by
    intro p q r hlt hon; exact not_le_of_gt hlt hon.2.2.1
  have hnot_on' : ∀ p q r : K × K, p.1 < min q.1 r.1 → ¬ onSeg p q r := by
    intro p q r hlt hon; exact not_le_of_gt hlt hon.2.1
  rintro (hprop | hc | hd | ha | hb)
  · have hbound : ∀ (o1 o2 : K), (0 < o1 ∧ o2 < 0) ∨ (o1 < 0 ∧ 0 < o2) →
        ∀ (u v : K × K), min u.1 v.1 ≤ (o1 * v.1 - o2 * u.1) / (o1 - o2) ∧
          (o1 * v.1 - o2 * u.1) / (o1 - o2) ≤ max u.1 v.1 := by
      intro o1 o2 hsign u v
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : 0 < o1 - o2 := sub_pos.mpr (lt_trans h2 h1)
        have hlo : min u.1 v.1 * (o1 - o2) ≤ o1 * v.1 - o2 * u.1 := by
          have e1 : min u.1 v.1 * o1 ≤ v.1 * o1 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le
          have e2 : min u.1 v.1 * (-o2) ≤ u.1 * (-o2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (neg_pos.mpr h2).le
          calc min u.1 v.1 * (o1 - o2)
              = min u.1 v.1 * o1 + min u.1 v.1 * (-o2) := by rw [sub_eq_add_neg, mul_add]
            _ ≤ v.1 * o1 + u.1 * (-o2) := add_le_add e1 e2
            _ = o1 * v.1 - o2 * u.1 := by grind
        have hhi : o1 * v.1 - o2 * u.1 ≤ max u.1 v.1 * (o1 - o2) := by
          have e1 : v.1 * o1 ≤ max u.1 v.1 * o1 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) h1.le
          have e2 : u.1 * (-o2) ≤ max u.1 v.1 * (-o2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (neg_pos.mpr h2).le
          calc o1 * v.1 - o2 * u.1
              = v.1 * o1 + u.1 * (-o2) := by grind
            _ ≤ max u.1 v.1 * o1 + max u.1 v.1 * (-o2) := add_le_add e1 e2
            _ = max u.1 v.1 * (o1 - o2) := by rw [sub_eq_add_neg, mul_add]
        exact ⟨(le_div_iff₀ hd).mpr hlo, (div_le_iff₀ hd).mpr hhi⟩
      · have hd : 0 < o2 - o1 := sub_pos.mpr (lt_trans h1 h2)
        have hrewrite : (o1 * v.1 - o2 * u.1) / (o1 - o2) =
            (o2 * u.1 - o1 * v.1) / (o2 - o1) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        rw [hrewrite]
        have hlo : min u.1 v.1 * (o2 - o1) ≤ o2 * u.1 - o1 * v.1 := by
          have e1 : min u.1 v.1 * o2 ≤ u.1 * o2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le
          have e2 : min u.1 v.1 * (-o1) ≤ v.1 * (-o1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (neg_pos.mpr h1).le
          calc min u.1 v.1 * (o2 - o1)
              = min u.1 v.1 * o2 + min u.1 v.1 * (-o1) := by rw [sub_eq_add_neg, mul_add]
            _ ≤ u.1 * o2 + v.1 * (-o1) := add_le_add e1 e2
            _ = o2 * u.1 - o1 * v.1 := by grind
        have hhi : o2 * u.1 - o1 * v.1 ≤ max u.1 v.1 * (o2 - o1) := by
          have e1 : u.1 * o2 ≤ max u.1 v.1 * o2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le
          have e2 : v.1 * (-o1) ≤ max u.1 v.1 * (-o1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (neg_pos.mpr h1).le
          calc o2 * u.1 - o1 * v.1
              = u.1 * o2 + v.1 * (-o1) := by grind
            _ ≤ max u.1 v.1 * o2 + max u.1 v.1 * (-o1) := add_le_add e1 e2
            _ = max u.1 v.1 * (o2 - o1) := by rw [sub_eq_add_neg, mul_add]
        exact ⟨(le_div_iff₀ hd).mpr hlo, (div_le_iff₀ hd).mpr hhi⟩
    rcases hprop with ⟨hab, hcd⟩
    have hx_cd := (hbound (orient2D a b c) (orient2D a b d) hab c d).1
    have hcd_swap : (0 < orient2D c d b ∧ orient2D c d a < 0) ∨
        (orient2D c d b < 0 ∧ 0 < orient2D c d a) := by
      rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    have hx_ab := (hbound (orient2D c d b) (orient2D c d a) hcd_swap b a).2
    rw [max_comm] at hx_ab
    have heq : (orient2D a b c * d.1 - orient2D a b d * c.1) / (orient2D a b c - orient2D a b d) =
        (orient2D c d b * a.1 - orient2D c d a * b.1) / (orient2D c d b - orient2D c d a) := by
      rw [orient2D_x_cross_eq, orient2D_diff_eq]
    rw [heq] at hx_cd
    exact not_le_of_gt hmax_lt_min (le_trans hx_cd hx_ab)
  · exact hnot_on c a b (lt_of_lt_of_le hmax_lt_min (min_le_left _ _)) hc
  · exact hnot_on d a b (lt_of_lt_of_le hmax_lt_min (min_le_right _ _)) hd
  · exact hnot_on' a c d (lt_of_le_of_lt (le_max_left _ _) hmax_lt_min) ha
  · exact hnot_on' b c d (lt_of_le_of_lt (le_max_right _ _) hmax_lt_min) hb

omit [IsOrderedRing K] in
private lemma segIntersect_symm {a b c d : K × K} (h : segIntersect a b c d) :
    segIntersect c d a b := by
  rcases h with ⟨h1, h2⟩ | hc | hd | ha | hb
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hd)))
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr (Or.inl hb))

private lemma part4_rigid_ngon (n : ℕ) (hn : 5 ≤ n) :
    ∃ P : Fin n → K × K,
      IsSimpleCCWPolygon P ∧ HasReflexVertex P ∧
      (∀ i j : Fin n, i.1 < j.1 →
        (IsInternalDiag P i j ↔ (i.1 = 0 ∧ 2 ≤ j.1 ∧ j.1 ≤ n - 2))) ∧
      (∀ k : Fin n, 2 ≤ k.1 → k.1 ≤ n - 2 →
        orient2D (P (finPrev k)) (P k) (P (finNext k)) < 0) := by
  let P : Fin n → K × K := rigidPoly (K := K) n
  have hturn_chain : ∀ k : Fin n, 2 ≤ k.1 → k.1 ≤ n - 2 →
      orient2D (P (finPrev k)) (P k) (P (finNext k)) < 0 := by
    intro k hk1 hk2
    have hp : (finPrev k).1 = k.1 - 1 := by rw [finPrev_val]; simp only [show k.1 ≠ 0 by omega, ↓reduceIte]
    have hnx : (finNext k).1 = k.1 + 1 := by rw [finNext_val]; simp only [show k.1 + 1 < n by omega, ↓reduceIte]
    exact rigidPoly_chain_neg (finPrev k) k (finNext k) (by omega) (by omega) (by omega)
  have hturn_0 : 0 < orient2D (P (finPrev ⟨0, by omega⟩)) (P ⟨0, by omega⟩) (P (finNext ⟨0, by omega⟩)) := by
    have hp : finPrev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; rw [finPrev_val]; simp
    have hnx : finNext (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
      ext; rw [finNext_val]; simp only [Nat.zero_add, show 1 < n by omega, ↓reduceIte]
    rw [hp, hnx, orient2D_cycle, orient2D_cycle]
    exact rigidPoly_apex_pos hn ⟨1, by omega⟩ ⟨n - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hturn_1 : 0 < orient2D (P (finPrev ⟨1, by omega⟩)) (P ⟨1, by omega⟩) (P (finNext ⟨1, by omega⟩)) := by
    have hp : finPrev (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
      ext; rw [finPrev_val]; simp
    have hnx : finNext (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
      ext; rw [finNext_val]; simp only [show 1 + 1 < n by omega, ↓reduceIte]
    rw [hp, hnx, orient2D_cycle]
    exact rigidPoly_apex_pos hn ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hturn_last : 0 < orient2D (P (finPrev ⟨n - 1, by omega⟩)) (P ⟨n - 1, by omega⟩)
      (P (finNext ⟨n - 1, by omega⟩)) := by
    have hp : finPrev (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
      ext; rw [finPrev_val]; simp only [show n - 1 ≠ 0 by omega, ↓reduceIte]; omega
    have hnx : finNext (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
      ext; rw [finNext_val]; simp only [show ¬(n - 1 + 1 < n) by omega, ↓reduceIte]
    rw [hp, hnx]
    exact rigidPoly_apex_pos hn ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  refine ⟨P, ?_, ?_, ?_, hturn_chain⟩
  -- 1. IsSimpleCCWPolygon P
  · refine ⟨by omega, ?_, ?_, ?_, rigidPoly_area_pos hn⟩
    -- Injective
    · intro i j hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · exfalso
        have hy := congrArg Prod.snd hij
        simp only [P, rigidPoly, hi, hj, ite_true, ite_false] at hy
        have hsq : (0 : K) ≤ ((n - 1 - j.1 : ℕ) : K) * ((n - 1 - j.1 : ℕ) : K) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [← hy] at hsq
        exact not_lt_of_ge hsq (neg_lt_zero.mpr zero_lt_one)
      · exfalso
        have hy := congrArg Prod.snd hij
        simp only [P, rigidPoly, hi, hj, ite_true, ite_false] at hy
        have hsq : (0 : K) ≤ ((n - 1 - i.1 : ℕ) : K) * ((n - 1 - i.1 : ℕ) : K) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [hy] at hsq
        exact not_lt_of_ge hsq (neg_lt_zero.mpr zero_lt_one)
      · have hx := congrArg Prod.fst hij
        simp only [P, rigidPoly, hi, hj, ite_false] at hx
        have hnat := nat_cast_inj hx
        exact Fin.ext (by omega)
    -- Non-zero turns
    · intro i
      by_cases h0 : i.1 = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [this]; exact hturn_0.ne'
      · by_cases h1 : i.1 = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [this]; exact hturn_1.ne'
        · by_cases hl : i.1 = n - 1
          · have : i = ⟨n - 1, by omega⟩ := Fin.ext hl
            rw [this]; exact hturn_last.ne'
          · exact (hturn_chain i (by omega) (by omega)).ne
    -- Non-adjacent edges don't intersect
    · have hedge_lt : ∀ i j : Fin n, i.1 < j.1 → j ≠ finNext i → i ≠ finNext j →
          ¬ segIntersect (P i) (P (finNext i)) (P j) (P (finNext j)) := by
        intro i j hij hji hnj
        have hni : (finNext i).1 = i.1 + 1 := by
          rw [finNext_val]; simp only [show i.1 + 1 < n by omega, ↓reduceIte]
        by_cases hi0 : i.1 = 0
        · -- Edge (0, 1) vs (j, j+1) with 2 ≤ j ≤ n - 2
          have hj2 : 2 ≤ j.1 := by
            have : j.1 ≠ (finNext i).1 := fun h => hji (Fin.ext h)
            omega
          have hj_last : j.1 ≤ n - 2 := by
            by_contra h
            have hjeq : j.1 = n - 1 := by omega
            have hfj : (finNext j).1 = 0 := by
              rw [finNext_val]; simp only [show ¬(j.1 + 1 < n) by omega, ↓reduceIte]
            exact hnj (Fin.ext (by omega))
          have hnj_val : (finNext j).1 = j.1 + 1 := by
            rw [finNext_val]; simp only [show j.1 + 1 < n by omega, ↓reduceIte]
          intro hseg
          apply not_segIntersect_of_x_sep (a := P j) (b := P (finNext j))
            (c := P i) (d := P (finNext i))
          · simp only [P, rigidPoly, show j.1 ≠ 0 by omega, hi0, ite_false, ite_true]
            exact Nat.cast_lt.mpr (by omega)
          · simp only [P, rigidPoly, show j.1 ≠ 0 by omega, show (finNext i).1 ≠ 0 by omega, ite_false]
            exact Nat.cast_lt.mpr (by omega)
          · simp only [P, rigidPoly, show (finNext j).1 ≠ 0 by omega, hi0, ite_false, ite_true]
            exact Nat.cast_lt.mpr (by omega)
          · simp only [P, rigidPoly, show (finNext j).1 ≠ 0 by omega, show (finNext i).1 ≠ 0 by omega, ite_false]
            exact Nat.cast_lt.mpr (by omega)
          · exact segIntersect_symm hseg
        · by_cases hjl : j.1 = n - 1
          · -- Chain edge (i, i+1) (1 ≤ i ≤ n - 3) vs closing edge (n-1, 0)
            have hi_ub : i.1 + 1 < n - 1 := by
              have : j.1 ≠ (finNext i).1 := fun h => hji (Fin.ext h)
              omega
            have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hjl
            have hfj_eq : finNext j = ⟨0, by omega⟩ := by
              ext; rw [finNext_val]; simp only [show ¬(j.1 + 1 < n) by omega, ↓reduceIte]
            have ho_i : 0 < orient2D (P j) (P (finNext j)) (P i) := by
              rw [hfj_eq, orient2D_cycle, orient2D_cycle]
              exact rigidPoly_apex_pos hn i j (by omega) (by omega)
            have ho_ni : 0 < orient2D (P j) (P (finNext j)) (P (finNext i)) := by
              rw [hfj_eq, orient2D_cycle, orient2D_cycle]
              exact rigidPoly_apex_pos hn (finNext i) j (by omega) (by omega)
            intro hseg
            have hseg' := segIntersect_symm hseg
            rcases hseg' with ⟨h1, _⟩ | hi_on | hni_on | hj_on | hfj_on
            · rcases h1 with ⟨_, hneg⟩ | ⟨hneg, _⟩
              · exact not_lt_of_gt ho_ni hneg
              · exact not_lt_of_gt ho_i hneg
            · exact ho_i.ne' hi_on.1
            · exact ho_ni.ne' hni_on.1
            · -- P (n-1) = (0, 0) cannot lie on [P i, P (i+1)] since both have x ≥ 1
              have hmin : (0 : K) < min (P i).1 (P (finNext i)).1 := by
                apply lt_min
                · simp only [P, rigidPoly, hi0, ite_false]
                  exact Nat.cast_pos.mpr (by omega)
                · simp only [P, rigidPoly, show (finNext i).1 ≠ 0 by omega, ite_false]
                  exact Nat.cast_pos.mpr (by omega)
              have hjx : (P j).1 = 0 := by
                simp only [P, rigidPoly, hjl, show n - 1 ≠ 0 by omega, ite_false, Nat.sub_self, Nat.cast_zero]
              rw [← hjx] at hmin
              exact not_le_of_gt hmin hj_on.2.1
            · -- P 0 = (n-2, -1) cannot lie on [P i, P (i+1)] since both have y ≥ 0
              have hmin : (-1 : K) < min (P i).2 (P (finNext i)).2 := by
                apply lt_min
                · simp only [P, rigidPoly, hi0, ite_false]
                  exact lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_one)
                    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                · simp only [P, rigidPoly, show (finNext i).1 ≠ 0 by omega, ite_false]
                  exact lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_one)
                    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              have hfjy : (P (finNext j)).2 = -1 := by
                simp only [P, rigidPoly, hfj_eq, ite_true]
              rw [← hfjy] at hmin
              exact not_le_of_gt hmin hfj_on.2.2.2.1
          · -- Two chain edges (i, i+1) and (j, j+1) with 1 ≤ i, i + 2 ≤ j ≤ n - 2
            have hij2 : i.1 + 2 ≤ j.1 := by
              have : j.1 ≠ (finNext i).1 := fun h => hji (Fin.ext h)
              omega
            have hnj_val : (finNext j).1 = j.1 + 1 := by
              rw [finNext_val]; simp only [show j.1 + 1 < n by omega, ↓reduceIte]
            intro hseg
            apply not_segIntersect_of_x_sep (a := P j) (b := P (finNext j))
              (c := P i) (d := P (finNext i))
            · simp only [P, rigidPoly, show j.1 ≠ 0 by omega, hi0, ite_false]
              exact Nat.cast_lt.mpr (by omega)
            · simp only [P, rigidPoly, show j.1 ≠ 0 by omega, show (finNext i).1 ≠ 0 by omega, ite_false]
              exact Nat.cast_lt.mpr (by omega)
            · simp only [P, rigidPoly, show (finNext j).1 ≠ 0 by omega, hi0, ite_false]
              exact Nat.cast_lt.mpr (by omega)
            · simp only [P, rigidPoly, show (finNext j).1 ≠ 0 by omega, show (finNext i).1 ≠ 0 by omega, ite_false]
              exact Nat.cast_lt.mpr (by omega)
            · exact segIntersect_symm hseg
      intro i j hij hji hnj
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact hedge_lt i j hlt hji hnj
      · intro hseg; exact hedge_lt j i hgt hnj hji (segIntersect_symm hseg)
  -- 2. HasReflexVertex P
  · exact ⟨⟨2, by omega⟩, hturn_chain ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
  -- 3. Exact characterization of internal diagonals
  · intro i j hij
    constructor
    · rintro ⟨_, hji, hnj, hcone_i, _, _, _⟩
      by_cases hi0 : i.1 = 0
      · refine ⟨hi0, ?_, ?_⟩
        · have h1 : (finNext i).1 = 1 := by
            rw [finNext_val]; simp only [hi0, Nat.zero_add, show 1 < n by omega, ↓reduceIte]
          have : j.1 ≠ (finNext i).1 := fun h => hji (Fin.ext h)
          omega
        · by_contra h
          have hjeq : j.1 = n - 1 := by omega
          have hfj : (finNext j).1 = 0 := by
            rw [finNext_val]; simp only [show ¬(j.1 + 1 < n) by omega, ↓reduceIte]
          exact hnj (Fin.ext (by omega))
      · exfalso
        have hni : (finNext i).1 = i.1 + 1 := by
          rw [finNext_val]; simp only [show i.1 + 1 < n by omega, ↓reduceIte]
        have hij2 : i.1 + 2 ≤ j.1 := by
          have : j.1 ≠ (finNext i).1 := fun h => hji (Fin.ext h)
          omega
        have ho_nxt : orient2D (P i) (P (finNext i)) (P j) < 0 :=
          rigidPoly_chain_neg i (finNext i) j (by omega) (by omega) (by omega)
        by_cases hi1 : i.1 = 1
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi_eq] at hcone_i ho_nxt
          rcases hcone_i with ⟨_, _, hpos⟩ | ⟨hneg, _⟩
          · exact not_lt_of_gt hpos ho_nxt
          · exact not_lt_of_gt hturn_1 hneg
        · have hpi : (finPrev i).1 = i.1 - 1 := by
            rw [finPrev_val]; simp only [hi0, ↓reduceIte]
          have hturn_i : orient2D (P (finPrev i)) (P i) (P (finNext i)) < 0 :=
            hturn_chain i (by omega) (by omega)
          have ho_prev : orient2D (P (finPrev i)) (P i) (P j) < 0 :=
            rigidPoly_chain_neg (finPrev i) i j (by omega) (by omega) (by omega)
          rcases hcone_i with ⟨hpos, _, _⟩ | ⟨_, hpos | hpos⟩
          · exact not_lt_of_gt hpos hturn_i
          · exact not_lt_of_gt hpos ho_prev
          · exact not_lt_of_gt hpos ho_nxt
    · rintro ⟨hi0, hj2, hjn⟩
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      have hfn0 : finNext (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; rw [finNext_val]; simp only [Nat.zero_add, show 1 < n by omega, ↓reduceIte]
      have hfp0 : finPrev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; rw [finPrev_val]; simp
      have hfnj : (finNext j).1 = j.1 + 1 := by
        rw [finNext_val]; simp only [show j.1 + 1 < n by omega, ↓reduceIte]
      have hfpj : (finPrev j).1 = j.1 - 1 := by
        rw [finPrev_val]; simp only [show j.1 ≠ 0 by omega, ↓reduceIte]
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun h => by have := congrArg Fin.val h; rw [hfn0] at this; dsimp at this; omega,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_, ?_, ?_⟩
      -- inCCWCone at 0
      · left
        refine ⟨hturn_0, ?_, ?_⟩
        · rw [hfp0, orient2D_cycle, orient2D_cycle]
          exact rigidPoly_apex_pos hn j ⟨n - 1, by omega⟩ (by omega) (by dsimp; omega)
        · rw [hfn0, orient2D_cycle]
          exact rigidPoly_apex_pos hn ⟨1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
      -- inCCWCone at j
      · right
        refine ⟨hturn_chain j hj2 hjn, Or.inl ?_⟩
        exact rigidPoly_apex_pos hn (finPrev j) j (by omega) (by omega)
      -- No other vertex on segment (0, j)
      · intro k hk0 hkj hon
        have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        have hkj' : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
        rcases lt_or_gt_of_ne hkj' with hlt | hgt
        · have hneg : orient2D (P ⟨0, by omega⟩) (P j) (P k) < 0 := by
            rw [orient2D_swap23, orient2D_cycle]
            exact neg_lt_zero.mpr (rigidPoly_apex_pos hn k j (by omega) hlt)
          exact hneg.ne hon.1
        · have hpos : 0 < orient2D (P ⟨0, by omega⟩) (P j) (P k) := by
            rw [orient2D_cycle]
            exact rigidPoly_apex_pos hn j k (by omega) hgt
          exact hpos.ne' hon.1
      -- No non-incident edge properly crosses (0, j)
      · intro k hk0 hkj hnk0 hnkj hprop
        have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        have hkj' : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
        have hnk0' : (finNext k).1 ≠ 0 := fun h => hnk0 (Fin.ext h)
        have hnkj' : (finNext k).1 ≠ j.1 := fun h => hnkj (Fin.ext h)
        have hnk_val : (finNext k).1 = k.1 + 1 := by
          rw [finNext_val]
          split_ifs with hlt
          · rfl
          · exfalso; exact hnk0' (by rw [finNext_val, if_neg hlt])
        rcases lt_or_gt_of_ne hkj' with hlt | hgt
        · have h1 : orient2D (P ⟨0, by omega⟩) (P j) (P k) < 0 := by
            rw [orient2D_swap23, orient2D_cycle]
            exact neg_lt_zero.mpr (rigidPoly_apex_pos hn k j (by omega) hlt)
          have h2 : orient2D (P ⟨0, by omega⟩) (P j) (P (finNext k)) < 0 := by
            rw [orient2D_swap23, orient2D_cycle]
            exact neg_lt_zero.mpr (rigidPoly_apex_pos hn (finNext k) j (by omega) (by omega))
          rcases hprop.1 with ⟨hp, _⟩ | ⟨_, hp⟩
          · exact not_lt_of_gt hp h1
          · exact not_lt_of_gt hp h2
        · have h1 : 0 < orient2D (P ⟨0, by omega⟩) (P j) (P k) := by
            rw [orient2D_cycle]
            exact rigidPoly_apex_pos hn j k (by omega) hgt
          have h2 : 0 < orient2D (P ⟨0, by omega⟩) (P j) (P (finNext k)) := by
            rw [orient2D_cycle]
            exact rigidPoly_apex_pos hn j (finNext k) (by omega) (by omega)
          rcases hprop.1 with ⟨_, hneg⟩ | ⟨hneg, _⟩
          · exact not_lt_of_gt h2 hneg
          · exact not_lt_of_gt h1 hneg

end BasicAlgebra

end Mo228281Proof

open OMA.S_mo_228281 in
theorem OMA.solution : type_of% @OMA.S_mo_228281.main := by
  intro K _ _ _
  exact ⟨Mo228281Proof.part1_plucker,
    Mo228281Proof.part1_a2,
    Mo228281Proof.part2_flip_criterion,
    Mo228281Proof.part3_pentagons,
    Mo228281Proof.part4_no_four,
    Mo228281Proof.part4_rigid_ngon⟩
