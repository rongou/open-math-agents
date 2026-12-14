import OMAStatements.S_mo_353486

namespace OMA.P_mo_353486

open OMA.S_mo_353486

/-! ### Section 1: Basic algebra of `QSqrt2`, `Quat`, `QN`, and `octInner` -/

private lemma qsqrt2_ext {x y : QSqrt2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha hb; rfl

private lemma quat_ext {x y : Quat}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) :
    x = y := by
  cases x; cases y; simp only at h0 h1 h2 h3; subst h0 h1 h2 h3; rfl

private lemma qa_zero : (0 : QSqrt2).a = 0 := rfl
private lemma qb_zero : (0 : QSqrt2).b = 0 := rfl
private lemma qa_one : (1 : QSqrt2).a = 1 := rfl
private lemma qb_one : (1 : QSqrt2).b = 0 := rfl
private lemma qa_two : (2 : QSqrt2).a = 2 := rfl
private lemma qb_two : (2 : QSqrt2).b = 0 := rfl
private lemma qa_add (x y : QSqrt2) : (x + y).a = x.a + y.a := rfl
private lemma qb_add (x y : QSqrt2) : (x + y).b = x.b + y.b := rfl
private lemma qa_sub (x y : QSqrt2) : (x - y).a = x.a - y.a := rfl
private lemma qb_sub (x y : QSqrt2) : (x - y).b = x.b - y.b := rfl
private lemma qa_neg (x : QSqrt2) : (-x).a = -x.a := rfl
private lemma qb_neg (x : QSqrt2) : (-x).b = -x.b := rfl
private lemma qa_mul (x y : QSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
private lemma qb_mul (x y : QSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl

private lemma qc0_zero : (0 : Quat).c0 = 0 := rfl
private lemma qc1_zero : (0 : Quat).c1 = 0 := rfl
private lemma qc2_zero : (0 : Quat).c2 = 0 := rfl
private lemma qc3_zero : (0 : Quat).c3 = 0 := rfl
private lemma qc0_one : (1 : Quat).c0 = 1 := rfl
private lemma qc1_one : (1 : Quat).c1 = 0 := rfl
private lemma qc2_one : (1 : Quat).c2 = 0 := rfl
private lemma qc3_one : (1 : Quat).c3 = 0 := rfl
private lemma qc0_two : (2 : Quat).c0 = 2 := rfl
private lemma qc1_two : (2 : Quat).c1 = 0 := rfl
private lemma qc2_two : (2 : Quat).c2 = 0 := rfl
private lemma qc3_two : (2 : Quat).c3 = 0 := rfl
private lemma qc0_add (x y : Quat) : (x + y).c0 = x.c0 + y.c0 := rfl
private lemma qc1_add (x y : Quat) : (x + y).c1 = x.c1 + y.c1 := rfl
private lemma qc2_add (x y : Quat) : (x + y).c2 = x.c2 + y.c2 := rfl
private lemma qc3_add (x y : Quat) : (x + y).c3 = x.c3 + y.c3 := rfl
private lemma qc0_sub (x y : Quat) : (x - y).c0 = x.c0 - y.c0 := rfl
private lemma qc1_sub (x y : Quat) : (x - y).c1 = x.c1 - y.c1 := rfl
private lemma qc2_sub (x y : Quat) : (x - y).c2 = x.c2 - y.c2 := rfl
private lemma qc3_sub (x y : Quat) : (x - y).c3 = x.c3 - y.c3 := rfl
private lemma qc0_neg (x : Quat) : (-x).c0 = -x.c0 := rfl
private lemma qc1_neg (x : Quat) : (-x).c1 = -x.c1 := rfl
private lemma qc2_neg (x : Quat) : (-x).c2 = -x.c2 := rfl
private lemma qc3_neg (x : Quat) : (-x).c3 = -x.c3 := rfl
private lemma qc0_mul (p q : Quat) :
    (p * q).c0 = p.c0 * q.c0 - p.c1 * q.c1 - p.c2 * q.c2 - p.c3 * q.c3 := rfl
private lemma qc1_mul (p q : Quat) :
    (p * q).c1 = p.c0 * q.c1 + p.c1 * q.c0 + p.c2 * q.c3 - p.c3 * q.c2 := rfl
private lemma qc2_mul (p q : Quat) :
    (p * q).c2 = p.c0 * q.c2 - p.c1 * q.c3 + p.c2 * q.c0 + p.c3 * q.c1 := rfl
private lemma qc3_mul (p q : Quat) :
    (p * q).c3 = p.c0 * q.c3 + p.c1 * q.c2 - p.c2 * q.c1 + p.c3 * q.c0 := rfl

private lemma EN_add (x y : QSqrt2) : EN (x + y) = EN x + EN y := by
  simp only [EN, qa_add, qb_add]; ring

private lemma EN_two_mul (x : QSqrt2) : EN ((2 : QSqrt2) * x) = 2 * EN x := by
  simp only [EN, qa_mul, qb_mul, qa_two, qb_two]; ring

private lemma QN_mul (p q : Quat) : QN (p * q) = QN p * QN q := by
  apply qsqrt2_ext <;>
    (simp only [QN, qa_add, qb_add, qa_sub, qb_sub, qa_mul, qb_mul,
       qc0_mul, qc1_mul, qc2_mul, qc3_mul]; ring)

private lemma QN_neg (q : Quat) : QN (-q) = QN q := by
  apply qsqrt2_ext <;>
    (simp only [QN, qa_add, qb_add, qa_mul, qb_mul, qa_neg, qb_neg,
       qc0_neg, qc1_neg, qc2_neg, qc3_neg]; ring)

private lemma QN_zero : QN 0 = 0 := by
  apply qsqrt2_ext <;>
    (simp only [QN, qa_add, qb_add, qa_mul, qb_mul, qa_zero, qb_zero,
       qc0_zero, qc1_zero, qc2_zero, qc3_zero]; norm_num)

private lemma EN_zero : EN 0 = 0 := by
  simp only [EN, qa_zero, qb_zero]; norm_num

private lemma octInner_formula (x y : Quat) :
    octInner x y =
      2 * ((x.c0.a * y.c0.a + x.c0.a * y.c0.b + x.c0.b * y.c0.a + 2 * x.c0.b * y.c0.b) +
           (x.c1.a * y.c1.a + x.c1.a * y.c1.b + x.c1.b * y.c1.a + 2 * x.c1.b * y.c1.b) +
           (x.c2.a * y.c2.a + x.c2.a * y.c2.b + x.c2.b * y.c2.a + 2 * x.c2.b * y.c2.b) +
           (x.c3.a * y.c3.a + x.c3.a * y.c3.b + x.c3.b * y.c3.a + 2 * x.c3.b * y.c3.b)) := by
  simp only [octInner, EN, QN, qa_add, qb_add, qa_mul, qb_mul,
    qc0_add, qc1_add, qc2_add, qc3_add]
  ring

private lemma octInner_self (x : Quat) : octInner x x = 2 * EN (QN x) := by
  rw [octInner_formula]
  simp only [EN, QN, qa_add, qb_add, qa_mul, qb_mul]
  ring

private lemma octInner_zero_right (x : Quat) : octInner x 0 = 0 := by
  rw [octInner_formula]
  simp only [qc0_zero, qc1_zero, qc2_zero, qc3_zero, qa_zero, qb_zero]
  ring

private lemma octInner_add_left (x y z : Quat) :
    octInner (x + y) z = octInner x z + octInner y z := by
  rw [octInner_formula, octInner_formula, octInner_formula]
  simp only [qc0_add, qc1_add, qc2_add, qc3_add, qa_add, qb_add]
  ring

private lemma octInner_add_right (x y z : Quat) :
    octInner x (y + z) = octInner x y + octInner x z := by
  rw [octInner_formula, octInner_formula, octInner_formula]
  simp only [qc0_add, qc1_add, qc2_add, qc3_add, qa_add, qb_add]
  ring

private lemma octInner_comm (x y : Quat) : octInner x y = octInner y x := by
  rw [octInner_formula, octInner_formula]
  ring

private lemma octInner_neg_left (x y : Quat) : octInner (-x) y = -octInner x y := by
  rw [octInner_formula, octInner_formula]
  simp only [qc0_neg, qc1_neg, qc2_neg, qc3_neg, qa_neg, qb_neg]
  ring

private lemma octInner_neg_right (x y : Quat) : octInner x (-y) = -octInner x y := by
  rw [octInner_comm, octInner_neg_left, octInner_comm]

private lemma octInner_mul_left_adj (q u v : Quat) :
    octInner u (q * v) = octInner (qConj q * u) v := by
  rw [octInner_formula, octInner_formula]
  simp only [qConj, qc0_mul, qc1_mul, qc2_mul, qc3_mul,
    qa_add, qb_add, qa_sub, qb_sub, qa_neg, qb_neg, qa_mul, qb_mul]
  ring

private lemma octInner_two_left (x y : Quat) : octInner (2 * x) y = 2 * octInner x y := by
  rw [two_mul, octInner_add_left]
  ring

private lemma octInner_two_right (x y : Quat) : octInner x (2 * y) = 2 * octInner x y := by
  rw [octInner_comm, octInner_two_left, octInner_comm]

private lemma rat_mul_self_pos {a : ℚ} (ha : a ≠ 0) : 0 < a * a := by
  rcases lt_or_gt_of_ne ha with h | h
  · have hneg : 0 < -a := neg_pos.mpr h
    have hmul : 0 < (-a) * (-a) := Rat.mul_pos hneg hneg
    rwa [neg_mul_neg] at hmul
  · exact Rat.mul_pos h h

private lemma rat_pos_of_two_mul_pos {x : ℚ} (h : 0 < 2 * x) : 0 < x := by
  by_contra hx
  have hle : x ≤ 0 := not_lt.mp hx
  have h0 : 0 ≤ -x := neg_nonneg.mpr hle
  have h2 : (0 : ℚ) ≤ 2 := by norm_num
  have hmul : 0 ≤ 2 * (-x) := Rat.mul_nonneg h2 h0
  have hle2 : 2 * x ≤ 0 := by
    have : 2 * (-x) = -(2 * x) := by ring
    rw [this] at hmul
    exact neg_nonneg.mp hmul
  exact not_lt_of_ge hle2 h

private lemma qsqrt2_sq_EN_nonneg (x : QSqrt2) : 0 ≤ EN (x * x) := by
  have h : EN (x * x) = (x.a + x.b) * (x.a + x.b) + x.b * x.b := by
    simp only [EN, qa_mul, qb_mul]; ring
  rw [h]
  exact Rat.add_nonneg (mul_self_nonneg (x.a + x.b)) (mul_self_nonneg x.b)

private lemma qsqrt2_sq_EN_pos (x : QSqrt2) (hx : x ≠ 0) : 0 < EN (x * x) := by
  cases x with | mk a b =>
  have h : EN (⟨a, b⟩ * ⟨a, b⟩) = (a + b) * (a + b) + b * b := by
    simp only [EN, qa_mul, qb_mul]; ring
  rw [h]
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by
      intro ha0
      apply hx
      subst ha0
      rfl
    have hpos : 0 < (a + 0) * (a + 0) := by
      rw [add_zero]
      exact rat_mul_self_pos ha
    exact add_pos_of_pos_of_nonneg hpos (mul_self_nonneg 0)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (a + b)) (rat_mul_self_pos hb)

private lemma EN_QN_nonneg (x : Quat) : 0 ≤ EN (QN x) := by
  cases x with | mk c0 c1 c2 c3 =>
  simp only [QN, EN_add]
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (qsqrt2_sq_EN_nonneg c0)
    (qsqrt2_sq_EN_nonneg c1)) (qsqrt2_sq_EN_nonneg c2)) (qsqrt2_sq_EN_nonneg c3)

private lemma EN_QN_pos (x : Quat) (hx : x ≠ 0) : 0 < EN (QN x) := by
  cases x with | mk c0 c1 c2 c3 =>
  simp only [QN, EN_add]
  have h0 := qsqrt2_sq_EN_nonneg c0
  have h1 := qsqrt2_sq_EN_nonneg c1
  have h2 := qsqrt2_sq_EN_nonneg c2
  have h3 := qsqrt2_sq_EN_nonneg c3
  by_cases hc0 : c0 ≠ 0
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (qsqrt2_sq_EN_pos c0 hc0) h1) h2) h3
  · by_cases hc1 : c1 ≠ 0
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h0 (qsqrt2_sq_EN_pos c1 hc1)) h2) h3
    · by_cases hc2 : c2 ≠ 0
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (Rat.add_nonneg h0 h1) (qsqrt2_sq_EN_pos c2 hc2)) h3
      · have hc3 : c3 ≠ 0 := by
          intro hc3
          apply hx
          have e0 : c0 = 0 := Classical.not_not.mp hc0
          have e1 : c1 = 0 := Classical.not_not.mp hc1
          have e2 : c2 = 0 := Classical.not_not.mp hc2
          subst e0 e1 e2 hc3
          rfl
        exact add_pos_of_nonneg_of_pos (Rat.add_nonneg (Rat.add_nonneg h0 h1) h2)
          (qsqrt2_sq_EN_pos c3 hc3)

private lemma EN_QN_eq_zero_iff (x : Quat) : EN (QN x) = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hpos := EN_QN_pos x hx
    rw [h] at hpos
    exact lt_irrefl 0 hpos
  · intro hx
    subst hx
    rw [QN_zero, EN_zero]

private lemma octInner_pos_def (x : Quat) (hx : x ≠ 0) : 0 < octInner x x := by
  rw [octInner_self]
  have h := EN_QN_pos x hx
  have h2 : (0 : ℚ) < 2 := by norm_num
  exact Rat.mul_pos h2 h

/-! ### Section 2: Coordinate characterization of the octian ring `𝕆` -/

private lemma zsmul_qsqrt2 (n : ℤ) (x : QSqrt2) :
    n • x = ⟨(n : ℚ) * x.a, (n : ℚ) * x.b⟩ := by
  cases x with | mk a b =>
  apply qsqrt2_ext
  · change n • a = (n : ℚ) * a
    rw [zsmul_eq_mul]
  · change n • b = (n : ℚ) * b
    rw [zsmul_eq_mul]

private lemma zsmul_quat (n : ℤ) (x : Quat) :
    n • x = ⟨n • x.c0, n • x.c1, n • x.c2, n • x.c3⟩ := rfl

private lemma sum_octBasis_coords (c : Fin 8 → ℤ) :
    ∑ i : Fin 8, c i • octBasis i =
      ⟨⟨(c 0 : ℚ) / 2, (c 1 : ℚ) / 2⟩,
       ⟨(c 0 : ℚ) / 2 + c 2, ((c 1 : ℚ) + c 3) / 2⟩,
       ⟨(c 0 : ℚ) / 2 + c 4, ((c 3 : ℚ) + c 5) / 2⟩,
       ⟨(c 0 : ℚ) / 2 + c 6, (c 5 : ℚ) / 2 + c 7⟩⟩ := by
  rw [Fin.sum_univ_eight]
  simp only [octBasis, zsmul_quat, zsmul_qsqrt2]
  apply quat_ext <;> apply qsqrt2_ext <;>
    (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qa_add, qb_add, qa_zero, qb_zero,
       qa_one, qb_one]; ring)

private def fin8Vec (v0 v1 v2 v3 v4 v5 v6 v7 : ℤ) : Fin 8 → ℤ
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5
  | ⟨6, _⟩ => v6
  | ⟨7, _⟩ => v7

private lemma fin8_forall (P : Fin 8 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | n + 8, hn => omega

/-- Exact integer-coordinate characterization of `inOctian x`:
`2 x.c_r.a = A_r` all have the same parity, and `2 x.c_r.b = B_r` have even sum. -/
private lemma inOctian_iff (x : Quat) :
    inOctian x ↔
      ∃ A0 A1 A2 A3 B0 B1 B2 B3 : ℤ,
        x = ⟨⟨(A0 : ℚ) / 2, (B0 : ℚ) / 2⟩,
             ⟨(A1 : ℚ) / 2, (B1 : ℚ) / 2⟩,
             ⟨(A2 : ℚ) / 2, (B2 : ℚ) / 2⟩,
             ⟨(A3 : ℚ) / 2, (B3 : ℚ) / 2⟩⟩ ∧
        (2 ∣ A1 - A0) ∧ (2 ∣ A2 - A0) ∧ (2 ∣ A3 - A0) ∧
        (2 ∣ B0 + B1 + B2 + B3) := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [sum_octBasis_coords]
    refine ⟨c 0, c 0 + 2 * c 2, c 0 + 2 * c 4, c 0 + 2 * c 6,
            c 1, c 1 + c 3, c 3 + c 5, c 5 + 2 * c 7, ?_, ?_, ?_, ?_, ?_⟩
    · apply quat_ext <;> apply qsqrt2_ext <;> (push_cast; ring)
    · exact ⟨c 2, by omega⟩
    · exact ⟨c 4, by omega⟩
    · exact ⟨c 6, by omega⟩
    · exact ⟨c 1 + c 3 + c 5 + c 7, by omega⟩
  · rintro ⟨A0, A1, A2, A3, B0, B1, B2, B3, rfl, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, ⟨m, hm⟩⟩
    refine ⟨fin8Vec A0 B0 k1 (B1 - B0) k2 (B2 - B1 + B0) k3 (m - B0 - B2), ?_⟩
    rw [sum_octBasis_coords]
    have hA1 : A1 = A0 + 2 * k1 := by omega
    have hA2 : A2 = A0 + 2 * k2 := by omega
    have hA3 : A3 = A0 + 2 * k3 := by omega
    have hB3 : B3 = 2 * m - B0 - B1 - B2 := by omega
    subst hA1 hA2 hA3 hB3
    apply quat_ext <;> apply qsqrt2_ext
    · rfl
    · rfl
    · simp only [fin8Vec]; push_cast; ring
    · simp only [fin8Vec]; push_cast; ring
    · simp only [fin8Vec]; push_cast; ring
    · simp only [fin8Vec]; push_cast; ring
    · simp only [fin8Vec]; push_cast; ring
    · simp only [fin8Vec]; push_cast; ring

private lemma inOctian_zero : inOctian 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simp

private lemma inOctian_one : inOctian 1 := by
  rw [inOctian_iff]
  refine ⟨2, 0, 0, 0, 0, 0, 0, 0, ?_, ⟨-1, by omega⟩, ⟨-1, by omega⟩, ⟨-1, by omega⟩, ⟨0, by omega⟩⟩
  apply quat_ext <;> apply qsqrt2_ext <;>
    (simp only [qc0_one, qc1_one, qc2_one, qc3_one, qa_one, qb_one, qa_zero, qb_zero]; norm_num)

private lemma inOctian_add {x y : Quat} (hx : inOctian x) (hy : inOctian y) :
    inOctian (x + y) := by
  obtain ⟨cx, rfl⟩ := hx
  obtain ⟨cy, rfl⟩ := hy
  refine ⟨fun i => cx i + cy i, ?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_zsmul]

private lemma inOctian_neg {x : Quat} (hx : inOctian x) : inOctian (-x) := by
  obtain ⟨cx, rfl⟩ := hx
  refine ⟨fun i => -cx i, ?_⟩
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_zsmul]

private lemma inOctian_sub {x y : Quat} (hx : inOctian x) (hy : inOctian y) :
    inOctian (x - y) := by
  rw [sub_eq_add_neg]
  exact inOctian_add hx (inOctian_neg hy)

private lemma inOctian_mul {x y : Quat} (hx : inOctian x) (hy : inOctian y) :
    inOctian (x * y) := by
  rw [inOctian_iff] at hx hy ⊢
  obtain ⟨A0, A1, A2, A3, B0, B1, B2, B3, rfl, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨mb, hmb⟩⟩ := hx
  obtain ⟨C0, C1, C2, C3, D0, D1, D2, D3, rfl, ⟨c1, hc1⟩, ⟨c2, hc2⟩, ⟨c3, hc3⟩, ⟨md, hmd⟩⟩ := hy
  have hA1 : A1 = A0 + 2 * a1 := by omega
  have hA2 : A2 = A0 + 2 * a2 := by omega
  have hA3 : A3 = A0 + 2 * a3 := by omega
  have hC1 : C1 = C0 + 2 * c1 := by omega
  have hC2 : C2 = C0 + 2 * c2 := by omega
  have hC3 : C3 = C0 + 2 * c3 := by omega
  have hB3 : B3 = 2 * mb - B0 - B1 - B2 := by omega
  have hD3 : D3 = 2 * md - D0 - D1 - D2 := by omega
  subst hA1 hA2 hA3 hC1 hC2 hC3 hB3 hD3
  set P0 : ℤ :=
    -A0 * C0 - A0 * c1 - a1 * C0 - 2 * a1 * c1 - A0 * c2 - a2 * C0 - 2 * a2 * c2 -
    A0 * c3 - a3 * C0 - 2 * a3 * c3 +
    (B0 * D0 - B1 * D1 - B2 * D2 - (2 * mb - B0 - B1 - B2) * (2 * md - D0 - D1 - D2))
  set P1 : ℤ :=
    A0 * C0 + A0 * c1 + a1 * C0 + A0 * c3 + a2 * C0 + 2 * a2 * c3 - A0 * c2 - a3 * C0 - 2 * a3 * c2 +
    (B0 * D1 + B1 * D0 + B2 * (2 * md - D0 - D1 - D2) - (2 * mb - B0 - B1 - B2) * D2)
  set P2 : ℤ :=
    A0 * C0 + A0 * c2 + a2 * C0 + A0 * c1 + a3 * C0 + 2 * a3 * c1 - A0 * c3 - a1 * C0 - 2 * a1 * c3 +
    (B0 * D2 - B1 * (2 * md - D0 - D1 - D2) + B2 * D0 + (2 * mb - B0 - B1 - B2) * D1)
  set P3 : ℤ :=
    A0 * C0 + A0 * c3 + a3 * C0 + A0 * c2 + a1 * C0 + 2 * a1 * c2 - A0 * c1 - a2 * C0 - 2 * a2 * c1 +
    (B0 * (2 * md - D0 - D1 - D2) + B1 * D2 - B2 * D1 + (2 * mb - B0 - B1 - B2) * D0)
  set Q0 : ℤ :=
    A0 * (D0 - md) - a1 * D1 - a2 * D2 - a3 * (2 * md - D0 - D1 - D2) +
    C0 * (B0 - mb) - c1 * B1 - c2 * B2 - c3 * (2 * mb - B0 - B1 - B2)
  set Q1 : ℤ :=
    A0 * (md - D2) + a1 * D0 + a2 * (2 * md - D0 - D1 - D2) - a3 * D2 +
    C0 * (B0 + B1 + B2 - mb) + c1 * B0 + c3 * B2 - c2 * (2 * mb - B0 - B1 - B2)
  set Q2 : ℤ :=
    A0 * (D0 + D1 + D2 - md) - a1 * (2 * md - D0 - D1 - D2) + a2 * D0 + a3 * D1 +
    C0 * (mb - B1) - c3 * B1 + c2 * B0 + c1 * (2 * mb - B0 - B1 - B2)
  set Q3 : ℤ :=
    A0 * (md - D1) + a1 * D2 - a2 * D1 + a3 * D0 +
    C0 * (mb - B2) + c2 * B1 - c1 * B2 + c3 * B0
  refine ⟨P0, P1, P2, P3, Q0, Q1, Q2, Q3, ?_, ?_, ?_, ?_, ?_⟩
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (dsimp only [P0, P1, P2, P3, Q0, Q1, Q2, Q3];
       simp only [qc0_mul, qc1_mul, qc2_mul, qc3_mul,
         qa_add, qb_add, qa_sub, qb_sub, qa_mul, qb_mul];
       push_cast; ring)
  · refine ⟨A0 * C0 + A0 * c1 + A0 * c3 + B0 * D1 + B0 * D2 - B0 * md +
      B1 * D0 + B1 * D1 + B1 * D2 - B1 * md + B2 * D2 + C0 * a1 + C0 * a2 -
      D0 * mb - D1 * mb - 2 * D2 * mb + a1 * c1 + a2 * c2 + a2 * c3 -
      a3 * c2 + a3 * c3 + 2 * mb * md, ?_⟩
    dsimp only [P0, P1]
    ring
  · refine ⟨A0 * C0 + A0 * c1 + A0 * c2 + B0 * D2 - B0 * md +
      B1 * D0 + B1 * D1 + B1 * D2 - 2 * B1 * md + B2 * D0 + B2 * D2 - B2 * md +
      C0 * a2 + C0 * a3 - D0 * mb - D2 * mb + a1 * c1 - a1 * c3 + a2 * c2 +
      a3 * c1 + a3 * c3 + 2 * mb * md, ?_⟩
    dsimp only [P0, P2]
    ring
  · refine ⟨A0 * C0 + A0 * c2 + A0 * c3 - B0 * D0 + B1 * D1 + B1 * D2 - B1 * md +
      B2 * D2 - B2 * md + C0 * a1 + C0 * a3 - D1 * mb - D2 * mb +
      a1 * c1 + a1 * c2 - a2 * c1 + a2 * c2 + a3 * c3 + 2 * mb * md, ?_⟩
    dsimp only [P0, P3]
    ring
  · refine ⟨A0 * D0 + A0 * md - A0 * D1 - A0 * D2 +
      a1 * D0 + a1 * D2 - a1 * md + a2 * md - a2 * D1 - a2 * D2 + a3 * D0 + a3 * D1 - a3 * md +
      C0 * B0 + C0 * mb - C0 * B1 - C0 * B2 +
      c1 * mb - c1 * B1 - c1 * B2 + c2 * B0 + c2 * B1 - c2 * mb + c3 * B0 + c3 * B2 - c3 * mb +
      A0 * D1 + A0 * D2 - A0 * md + C0 * B1 + C0 * B2 - C0 * mb, ?_⟩
    dsimp only [Q0, Q1, Q2, Q3]
    ring

private lemma inOctian_noncomm : ∃ x y : Quat, inOctian x ∧ inOctian y ∧ x * y ≠ y * x := by
  refine ⟨octBasis 2, octBasis 4, ?_, ?_, ?_⟩
  · refine ⟨fun i => if i = 2 then 1 else 0, ?_⟩
    simp
  · refine ⟨fun i => if i = 4 then 1 else 0, ?_⟩
    simp
  · intro h
    have hc3 := congrArg (fun q => q.c3.a) h
    simp only [octBasis, qc3_mul, qa_add, qa_sub, qa_mul, qa_zero, qb_zero, qa_one, qb_one] at hc3
    norm_num at hc3
    revert hc3
    decide

private lemma QN_inOctian_int (x : Quat) (hx : inOctian x) : isIntQSqrt2 (QN x) := by
  rw [inOctian_iff] at hx
  obtain ⟨A0, A1, A2, A3, B0, B1, B2, B3, rfl, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨mb, hmb⟩⟩ := hx
  have hA1 : A1 = A0 + 2 * a1 := by omega
  have hA2 : A2 = A0 + 2 * a2 := by omega
  have hA3 : A3 = A0 + 2 * a3 := by omega
  have hB3 : B3 = 2 * mb - B0 - B1 - B2 := by omega
  subst hA1 hA2 hA3 hB3
  constructor
  · refine ⟨A0 * A0 + A0 * (a1 + a2 + a3) + (a1 * a1 + a2 * a2 + a3 * a3) +
      (B0 * B0 + B1 * B1 + B2 * B2 + 2 * mb * mb - 2 * mb * (B0 + B1 + B2) +
       B0 * B1 + B0 * B2 + B1 * B2), ?_⟩
    simp only [QN, qa_add, qa_mul]
    push_cast
    ring
  · refine ⟨A0 * mb + a1 * B1 + a2 * B2 + a3 * (2 * mb - B0 - B1 - B2), ?_⟩
    simp only [QN, qb_add, qb_mul]
    push_cast
    ring

private lemma EN_QN_inOctian_int (x : Quat) (hx : inOctian x) :
    ∃ k : ℤ, EN (QN x) = k := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := QN_inOctian_int x hx
  refine ⟨u + v, ?_⟩
  rw [EN, hu, hv]
  push_cast
  rfl

/-! ### Section 3: Part 2 — `E_8` Gram matrix, unimodularity, self-duality & minimal norms -/

private lemma octInner_basis_row0 (j : Fin 8) :
    octInner (octBasis 0) (octBasis j) = (octGram 0 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_row1 (j : Fin 8) :
    octInner (octBasis 1) (octBasis j) = (octGram 1 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_row2 (j : Fin 8) :
    octInner (octBasis 2) (octBasis j) = (octGram 2 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_row3 (j : Fin 8) :
    octInner (octBasis 3) (octBasis j) = (octGram 3 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_row4 (j : Fin 8) :
    octInner (octBasis 4) (octBasis j) = (octGram 4 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_row5 (j : Fin 8) :
    octInner (octBasis 5) (octBasis j) = (octGram 5 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_row6 (j : Fin 8) :
    octInner (octBasis 6) (octBasis j) = (octGram 6 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_row7 (j : Fin 8) :
    octInner (octBasis 7) (octBasis j) = (octGram 7 j : ℚ) := by
  revert j
  refine fin8_forall _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [octInner_formula, octBasis, qa_zero, qb_zero, qa_one, qb_one]; norm_num; rfl)

private lemma octInner_basis_eq_gram (i j : Fin 8) :
    octInner (octBasis i) (octBasis j) = (octGram i j : ℚ) :=
  fin8_forall (fun i => octInner (octBasis i) (octBasis j) = (octGram i j : ℚ))
    (octInner_basis_row0 j) (octInner_basis_row1 j) (octInner_basis_row2 j) (octInner_basis_row3 j)
    (octInner_basis_row4 j) (octInner_basis_row5 j) (octInner_basis_row6 j) (octInner_basis_row7 j) i

private lemma octInner_inOctian_even (x : Quat) (hx : inOctian x) :
    ∃ k : ℤ, octInner x x = 2 * k := by
  obtain ⟨k, hk⟩ := EN_QN_inOctian_int x hx
  refine ⟨k, ?_⟩
  rw [octInner_self, hk]

private lemma octInner_inOctian_int (x y : Quat) (hx : inOctian x) (hy : inOctian y) :
    ∃ k : ℤ, octInner x y = k := by
  obtain ⟨k1, hk1⟩ := EN_QN_inOctian_int (x + y) (inOctian_add hx hy)
  obtain ⟨k2, hk2⟩ := EN_QN_inOctian_int x hx
  obtain ⟨k3, hk3⟩ := EN_QN_inOctian_int y hy
  refine ⟨k1 - k2 - k3, ?_⟩
  simp only [octInner, hk1, hk2, hk3]
  push_cast
  ring

private def octGramInv : Fin 8 → Fin 8 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 4  | ⟨0, _⟩, ⟨1, _⟩ => -2 | ⟨0, _⟩, ⟨2, _⟩ => -2 | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨0, _⟩, ⟨4, _⟩ => -2 | ⟨0, _⟩, ⟨5, _⟩ => -2 | ⟨0, _⟩, ⟨6, _⟩ => -2 | ⟨0, _⟩, ⟨7, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -2 | ⟨1, _⟩, ⟨1, _⟩ => 2  | ⟨1, _⟩, ⟨2, _⟩ => 1  | ⟨1, _⟩, ⟨3, _⟩ => -2
  | ⟨1, _⟩, ⟨4, _⟩ => 1  | ⟨1, _⟩, ⟨5, _⟩ => 2  | ⟨1, _⟩, ⟨6, _⟩ => 1  | ⟨1, _⟩, ⟨7, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => -2 | ⟨2, _⟩, ⟨1, _⟩ => 1  | ⟨2, _⟩, ⟨2, _⟩ => 2  | ⟨2, _⟩, ⟨3, _⟩ => -2
  | ⟨2, _⟩, ⟨4, _⟩ => 1  | ⟨2, _⟩, ⟨5, _⟩ => 2  | ⟨2, _⟩, ⟨6, _⟩ => 1  | ⟨2, _⟩, ⟨7, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => 2  | ⟨3, _⟩, ⟨1, _⟩ => -2 | ⟨3, _⟩, ⟨2, _⟩ => -2 | ⟨3, _⟩, ⟨3, _⟩ => 4
  | ⟨3, _⟩, ⟨4, _⟩ => -1 | ⟨3, _⟩, ⟨5, _⟩ => -4 | ⟨3, _⟩, ⟨6, _⟩ => -1 | ⟨3, _⟩, ⟨7, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => -2 | ⟨4, _⟩, ⟨1, _⟩ => 1  | ⟨4, _⟩, ⟨2, _⟩ => 1  | ⟨4, _⟩, ⟨3, _⟩ => -1
  | ⟨4, _⟩, ⟨4, _⟩ => 2  | ⟨4, _⟩, ⟨5, _⟩ => 0  | ⟨4, _⟩, ⟨6, _⟩ => 1  | ⟨4, _⟩, ⟨7, _⟩ => 0
  | ⟨5, _⟩, ⟨0, _⟩ => -2 | ⟨5, _⟩, ⟨1, _⟩ => 2  | ⟨5, _⟩, ⟨2, _⟩ => 2  | ⟨5, _⟩, ⟨3, _⟩ => -4
  | ⟨5, _⟩, ⟨4, _⟩ => 0  | ⟨5, _⟩, ⟨5, _⟩ => 6  | ⟨5, _⟩, ⟨6, _⟩ => 1  | ⟨5, _⟩, ⟨7, _⟩ => -3
  | ⟨6, _⟩, ⟨0, _⟩ => -2 | ⟨6, _⟩, ⟨1, _⟩ => 1  | ⟨6, _⟩, ⟨2, _⟩ => 1  | ⟨6, _⟩, ⟨3, _⟩ => -1
  | ⟨6, _⟩, ⟨4, _⟩ => 1  | ⟨6, _⟩, ⟨5, _⟩ => 1  | ⟨6, _⟩, ⟨6, _⟩ => 2  | ⟨6, _⟩, ⟨7, _⟩ => -1
  | ⟨7, _⟩, ⟨0, _⟩ => 1  | ⟨7, _⟩, ⟨1, _⟩ => -1 | ⟨7, _⟩, ⟨2, _⟩ => -1 | ⟨7, _⟩, ⟨3, _⟩ => 2
  | ⟨7, _⟩, ⟨4, _⟩ => 0  | ⟨7, _⟩, ⟨5, _⟩ => -3 | ⟨7, _⟩, ⟨6, _⟩ => -1 | ⟨7, _⟩, ⟨7, _⟩ => 2

private lemma octGram_mul_inv (i j : Fin 8) :
    ∑ k : Fin 8, octGram i k * octGramInv k j = if i = j then 1 else 0 := by
  revert i j
  decide

private lemma octBasis_mem (i : Fin 8) : inOctian (octBasis i) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp

private lemma octian_self_dual (w : Quat) :
    (∀ u : Quat, inOctian u → ∃ k : ℤ, octInner w u = k) ↔ inOctian w := by
  constructor
  · intro hw
    have h1 : inOctian ⟨1, 0, 0, 0⟩ := inOctian_one
    have hi : inOctian ⟨0, 1, 0, 0⟩ := octBasis_mem 2
    have hj : inOctian ⟨0, 0, 1, 0⟩ := octBasis_mem 4
    have hk : inOctian ⟨0, 0, 0, 1⟩ := octBasis_mem 6
    have hs0 : inOctian ⟨⟨0, 1⟩, 0, 0, 0⟩ := by
      rw [inOctian_iff]
      refine ⟨0, 0, 0, 0, 2, 0, 0, 0, ?_, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
      apply quat_ext <;> apply qsqrt2_ext <;> (simp only [qa_zero, qb_zero]; norm_num)
    have hs1 : inOctian ⟨0, ⟨0, 1⟩, 0, 0⟩ := by
      rw [inOctian_iff]
      refine ⟨0, 0, 0, 0, 0, 2, 0, 0, ?_, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
      apply quat_ext <;> apply qsqrt2_ext <;> (simp only [qa_zero, qb_zero]; norm_num)
    have hs2 : inOctian ⟨0, 0, ⟨0, 1⟩, 0⟩ := by
      rw [inOctian_iff]
      refine ⟨0, 0, 0, 0, 0, 0, 2, 0, ?_, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
      apply quat_ext <;> apply qsqrt2_ext <;> (simp only [qa_zero, qb_zero]; norm_num)
    have hs3 : inOctian ⟨0, 0, 0, ⟨0, 1⟩⟩ := octBasis_mem 7
    obtain ⟨m0, hm0⟩ := hw _ h1
    obtain ⟨m1, hm1⟩ := hw _ hi
    obtain ⟨m2, hm2⟩ := hw _ hj
    obtain ⟨m3, hm3⟩ := hw _ hk
    obtain ⟨n0, hn0⟩ := hw _ hs0
    obtain ⟨n1, hn1⟩ := hw _ hs1
    obtain ⟨n2, hn2⟩ := hw _ hs2
    obtain ⟨n3, hn3⟩ := hw _ hs3
    obtain ⟨p0, hp0⟩ := hw _ (octBasis_mem 0)
    obtain ⟨p1, hp1⟩ := hw _ (octBasis_mem 1)
    obtain ⟨p3, hp3⟩ := hw _ (octBasis_mem 3)
    obtain ⟨p5, hp5⟩ := hw _ (octBasis_mem 5)
    rw [octInner_formula] at hm0 hm1 hm2 hm3 hn0 hn1 hn2 hn3 hp0 hp1 hp3 hp5
    cases w with | mk c0 c1 c2 c3 =>
    cases c0 with | mk a0 b0 =>
    cases c1 with | mk a1 b1 =>
    cases c2 with | mk a2 b2 =>
    cases c3 with | mk a3 b3 =>
    have e_m0 : 2 * (a0 + b0) = (m0 : ℚ) := by
      rw [← hm0]; simp only [qa_zero, qb_zero, qa_one, qb_one]; ring
    have e_n0 : 2 * (a0 + 2 * b0) = (n0 : ℚ) := by
      rw [← hn0]; simp only [qa_zero, qb_zero]; ring
    have e_m1 : 2 * (a1 + b1) = (m1 : ℚ) := by
      rw [← hm1]; simp only [qa_zero, qb_zero, qa_one, qb_one]; ring
    have e_n1 : 2 * (a1 + 2 * b1) = (n1 : ℚ) := by
      rw [← hn1]; simp only [qa_zero, qb_zero]; ring
    have e_m2 : 2 * (a2 + b2) = (m2 : ℚ) := by
      rw [← hm2]; simp only [qa_zero, qb_zero, qa_one, qb_one]; ring
    have e_n2 : 2 * (a2 + 2 * b2) = (n2 : ℚ) := by
      rw [← hn2]; simp only [qa_zero, qb_zero]; ring
    have e_m3 : 2 * (a3 + b3) = (m3 : ℚ) := by
      rw [← hm3]; simp only [qa_zero, qb_zero, qa_one, qb_one]; ring
    have e_n3 : 2 * (a3 + 2 * b3) = (n3 : ℚ) := by
      rw [← hn3]; simp only [qa_zero, qb_zero]; ring
    set A0 : ℤ := 2 * m0 - n0
    set B0 : ℤ := n0 - m0
    set A1 : ℤ := 2 * m1 - n1
    set B1 : ℤ := n1 - m1
    set A2 : ℤ := 2 * m2 - n2
    set B2 : ℤ := n2 - m2
    set A3 : ℤ := 2 * m3 - n3
    set B3 : ℤ := n3 - m3
    have ha0 : a0 = (A0 : ℚ) / 2 := by dsimp only [A0]; push_cast; rw [← e_m0, ← e_n0]; ring
    have hb0 : b0 = (B0 : ℚ) / 2 := by dsimp only [B0]; push_cast; rw [← e_m0, ← e_n0]; ring
    have ha1 : a1 = (A1 : ℚ) / 2 := by dsimp only [A1]; push_cast; rw [← e_m1, ← e_n1]; ring
    have hb1 : b1 = (B1 : ℚ) / 2 := by dsimp only [B1]; push_cast; rw [← e_m1, ← e_n1]; ring
    have ha2 : a2 = (A2 : ℚ) / 2 := by dsimp only [A2]; push_cast; rw [← e_m2, ← e_n2]; ring
    have hb2 : b2 = (B2 : ℚ) / 2 := by dsimp only [B2]; push_cast; rw [← e_m2, ← e_n2]; ring
    have ha3 : a3 = (A3 : ℚ) / 2 := by dsimp only [A3]; push_cast; rw [← e_m3, ← e_n3]; ring
    have hb3 : b3 = (B3 : ℚ) / 2 := by dsimp only [B3]; push_cast; rw [← e_m3, ← e_n3]; ring
    have eq_p1 : A0 + A1 + 2 * B0 + 2 * B1 = 2 * p1 := by
      have hq : ((A0 + A1 + 2 * B0 + 2 * B1 : ℤ) : ℚ) = ((2 * p1 : ℤ) : ℚ) := by
        push_cast; rw [← hp1]; simp only [octBasis, qa_zero, qb_zero]
        rw [ha0, hb0, ha1, hb1]; ring
      exact Int.cast_injective hq
    have eq_p3 : A1 + A2 + 2 * B1 + 2 * B2 = 2 * p3 := by
      have hq : ((A1 + A2 + 2 * B1 + 2 * B2 : ℤ) : ℚ) = ((2 * p3 : ℤ) : ℚ) := by
        push_cast; rw [← hp3]; simp only [octBasis, qa_zero, qb_zero]
        rw [ha1, hb1, ha2, hb2]; ring
      exact Int.cast_injective hq
    have eq_p5 : A2 + A3 + 2 * B2 + 2 * B3 = 2 * p5 := by
      have hq : ((A2 + A3 + 2 * B2 + 2 * B3 : ℤ) : ℚ) = ((2 * p5 : ℤ) : ℚ) := by
        push_cast; rw [← hp5]; simp only [octBasis, qa_zero, qb_zero]
        rw [ha2, hb2, ha3, hb3]; ring
      exact Int.cast_injective hq
    have eq_p0 : A0 + A1 + A2 + A3 + B0 + B1 + B2 + B3 = 2 * p0 := by
      have hq : ((A0 + A1 + A2 + A3 + B0 + B1 + B2 + B3 : ℤ) : ℚ) = ((2 * p0 : ℤ) : ℚ) := by
        push_cast; rw [← hp0]; simp only [octBasis]
        rw [ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3]; ring
      exact Int.cast_injective hq
    rw [inOctian_iff]
    refine ⟨A0, A1, A2, A3, B0, B1, B2, B3, ?_, ?_, ?_, ?_, ?_⟩
    · apply quat_ext <;> apply qsqrt2_ext <;> assumption
    · exact ⟨p1 - A0 - B0 - B1, by omega⟩
    · exact ⟨p3 - p1 + B0 - B2, by omega⟩
    · exact ⟨p5 - p3 + p1 - A0 - B0 - B3, by omega⟩
    · exact ⟨p0 - p1 - p5 + B0 + B1 + B2 + B3, by omega⟩
  · intro hw u hu
    exact octInner_inOctian_int w u hw hu

private lemma qsqrt2_sq_bound_lower (x : QSqrt2) :
    0 ≤ 25 * (x * x).a + 35 * (x * x).b := by
  have h : 25 * (x * x).a + 35 * (x * x).b =
      (5 * x.a + 7 * x.b) * (5 * x.a + 7 * x.b) + x.b * x.b := by
    simp only [qa_mul, qb_mul]; ring
  rw [h]
  exact Rat.add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma qsqrt2_sq_bound_upper (x : QSqrt2) :
    0 ≤ (x * x).a - (x * x).b := by
  have h : (x * x).a - (x * x).b =
      (x.a - x.b) * (x.a - x.b) + x.b * x.b := by
    simp only [qa_mul, qb_mul]; ring
  rw [h]
  exact Rat.add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma minimal_QN_cases (x : Quat) (hx : inOctian x) (hnorm : octInner x x = 2) :
    QN x = ⟨1, 0⟩ ∨ QN x = ⟨2, -1⟩ ∨ QN x = ⟨3, -2⟩ := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := QN_inOctian_int x hx
  have huv : u + v = 1 := by
    rw [octInner_self, EN, hu, hv] at hnorm
    have hq : ((u + v : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast
      have h3 : (2 * ((u : ℚ) + (v : ℚ))) / 2 = 2 / 2 := congrArg (· / 2) hnorm
      have h4 : (2 * ((u : ℚ) + (v : ℚ))) / 2 = (u : ℚ) + (v : ℚ) := by ring
      rw [h4] at h3
      norm_num at h3
      exact h3
    exact Int.cast_injective hq
  have hlow_q : (0 : ℚ) ≤ 25 * (QN x).a + 35 * (QN x).b := by
    cases x with | mk c0 c1 c2 c3 =>
    have hsum : 25 * (QN ⟨c0, c1, c2, c3⟩).a + 35 * (QN ⟨c0, c1, c2, c3⟩).b =
        (25 * (c0 * c0).a + 35 * (c0 * c0).b) +
        (25 * (c1 * c1).a + 35 * (c1 * c1).b) +
        (25 * (c2 * c2).a + 35 * (c2 * c2).b) +
        (25 * (c3 * c3).a + 35 * (c3 * c3).b) := by
      simp only [QN, qa_add, qb_add]; ring
    rw [hsum]
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (qsqrt2_sq_bound_lower c0)
      (qsqrt2_sq_bound_lower c1)) (qsqrt2_sq_bound_lower c2)) (qsqrt2_sq_bound_lower c3)
  have hup_q : (0 : ℚ) ≤ (QN x).a - (QN x).b := by
    cases x with | mk c0 c1 c2 c3 =>
    have hsum : (QN ⟨c0, c1, c2, c3⟩).a - (QN ⟨c0, c1, c2, c3⟩).b =
        ((c0 * c0).a - (c0 * c0).b) +
        ((c1 * c1).a - (c1 * c1).b) +
        ((c2 * c2).a - (c2 * c2).b) +
        ((c3 * c3).a - (c3 * c3).b) := by
      simp only [QN, qa_add, qb_add]; ring
    rw [hsum]
    exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (qsqrt2_sq_bound_upper c0)
      (qsqrt2_sq_bound_upper c1)) (qsqrt2_sq_bound_upper c2)) (qsqrt2_sq_bound_upper c3)
  rw [hu, hv] at hlow_q hup_q
  have hlow : 0 ≤ 25 * u + 35 * v := by
    have hq : ((0 : ℤ) : ℚ) ≤ ((25 * u + 35 * v : ℤ) : ℚ) := by
      push_cast; exact hlow_q
    exact Rat.intCast_le_intCast.mp hq
  have hup : 0 ≤ u - v := by
    have hq : ((0 : ℤ) : ℚ) ≤ ((u - v : ℤ) : ℚ) := by
      push_cast; exact hup_q
    exact Rat.intCast_le_intCast.mp hq
  have hv_cases : v = 0 ∨ v = -1 ∨ v = -2 := by omega
  rcases hv_cases with rfl | rfl | rfl
  · left
    have hu1 : u = 1 := by omega
    subst hu1
    exact qsqrt2_ext (by simpa using hu) (by simpa using hv)
  · right; left
    have hu2 : u = 2 := by omega
    subst hu2
    exact qsqrt2_ext (by simpa using hu) (by simpa using hv)
  · right; right
    have hu3 : u = 3 := by omega
    subst hu3
    exact qsqrt2_ext (by simpa using hu) (by simpa using hv)

private lemma minimal_scaling_bij (x : Quat) :
    (inOctian x ∧ QN x = ⟨1, 0⟩) ↔
      (inOctian (⟨⟨-1, 1⟩, 0, 0, 0⟩ * x) ∧ QN (⟨⟨-1, 1⟩, 0, 0, 0⟩ * x) = ⟨3, -2⟩) := by
  let s : Quat := ⟨⟨-1, 1⟩, 0, 0, 0⟩
  let t : Quat := ⟨⟨1, 1⟩, 0, 0, 0⟩
  have hs_oct : inOctian s := by
    rw [inOctian_iff]
    refine ⟨-2, 0, 0, 0, 2, 0, 0, 0, ?_, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩⟩
    apply quat_ext <;> apply qsqrt2_ext <;> (simp only [s, qa_zero, qb_zero]; norm_num)
  have ht_oct : inOctian t := by
    rw [inOctian_iff]
    refine ⟨2, 0, 0, 0, 2, 0, 0, 0, ?_, ⟨-1, by omega⟩, ⟨-1, by omega⟩, ⟨-1, by omega⟩, ⟨1, by omega⟩⟩
    apply quat_ext <;> apply qsqrt2_ext <;> (simp only [t, qa_zero, qb_zero]; norm_num)
  have hts : t * s = 1 := by
    apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [s, t, qc0_mul, qc1_mul, qc2_mul, qc3_mul, qc0_one, qc1_one, qc2_one, qc3_one,
         qa_add, qb_add, qa_sub, qb_sub, qa_mul, qb_mul, qa_zero, qb_zero, qa_one, qb_one];
       norm_num)
  have hQNs : QN s = ⟨3, -2⟩ := by
    apply qsqrt2_ext <;>
      (simp only [s, QN, qa_add, qb_add, qa_mul, qb_mul, qa_zero, qb_zero]; norm_num)
  have hQNt : QN t = ⟨3, 2⟩ := by
    apply qsqrt2_ext <;>
      (simp only [t, QN, qa_add, qb_add, qa_mul, qb_mul, qa_zero, qb_zero]; norm_num)
  constructor
  · rintro ⟨hx, hQN⟩
    refine ⟨inOctian_mul hs_oct hx, ?_⟩
    rw [QN_mul, hQNs, hQN]
    apply qsqrt2_ext <;> (simp only [qa_mul, qb_mul]; norm_num)
  · rintro ⟨hsx, hQN⟩
    have hx_eq : x = t * (s * x) := by
      rw [← mul_assoc, hts, one_mul]
    refine ⟨?_, ?_⟩
    · rw [hx_eq]
      exact inOctian_mul ht_oct hsx
    · rw [hx_eq, QN_mul, hQNt, hQN]
      apply qsqrt2_ext <;> (simp only [qa_mul, qb_mul]; norm_num)

/-! ### Section 4: Part 3 — Unit-quaternion isometries & Baez–Egan rotation `β` -/

private lemma unit_quat_isometry (q : Quat) (hq : QN q = 1) (u v : Quat) :
    octInner (q * u) (q * v) = octInner u v ∧ octInner (u * q) (v * q) = octInner u v := by
  constructor
  · simp only [octInner, ← mul_add, QN_mul, hq, one_mul]
  · simp only [octInner, ← add_mul, QN_mul, hq, mul_one]

private lemma QN_beta : QN beta = 1 := by
  apply qsqrt2_ext <;>
    (simp only [beta, QN, qa_add, qb_add, qa_mul, qb_mul, qa_one, qb_one]; norm_num)

private lemma bOct_explicit :
    bOct = ⟨⟨1 / 2, 0⟩, ⟨1 / 2, 1 / 2⟩, ⟨-1 / 2, 1 / 2⟩, ⟨1 / 2, 0⟩⟩ := by
  apply quat_ext <;> apply qsqrt2_ext <;>
    (simp only [bOct, beta, qc0_mul, qc1_mul, qc2_mul, qc3_mul,
       qa_add, qb_add, qa_sub, qb_sub, qa_mul, qb_mul, qa_zero, qb_zero]; norm_num)

private lemma bOct_inOctian : inOctian bOct := by
  rw [bOct_explicit, inOctian_iff]
  refine ⟨1, 1, -1, 1, 0, 1, 1, 0, ?_, ⟨0, by omega⟩, ⟨-1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩
  apply quat_ext <;> apply qsqrt2_ext <;> norm_num

private lemma qConj_bOct_inOctian : inOctian (qConj bOct) := by
  rw [bOct_explicit, inOctian_iff]
  refine ⟨1, -1, 1, -1, 0, -1, -1, 0, ?_, ⟨-1, by omega⟩, ⟨0, by omega⟩, ⟨-1, by omega⟩, ⟨-1, by omega⟩⟩
  apply quat_ext <;> apply qsqrt2_ext <;> (simp only [qConj, qa_neg, qb_neg]; norm_num)

private lemma bOct_identities :
    bOct + qConj bOct = 1 ∧
    bOct * qConj bOct = 2 ∧
    qConj bOct * bOct = 2 ∧
    bOct * bOct = bOct - 2 ∧
    qConj bOct * qConj bOct + qConj bOct = -(2 * bOct) ∧
    QN bOct = 2 ∧
    QN (bOct - 1) = 2 ∧
    QN (qConj bOct) = 2 ∧
    QN (qConj bOct - 1) = 2 := by
  rw [bOct_explicit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qConj, qc0_add, qc1_add, qc2_add, qc3_add, qc0_one, qc1_one, qc2_one, qc3_one,
         qa_add, qb_add, qa_neg, qb_neg, qa_one, qb_one, qa_zero, qb_zero]; norm_num)
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qConj, qc0_mul, qc1_mul, qc2_mul, qc3_mul, qc0_two, qc1_two, qc2_two, qc3_two,
         qa_add, qb_add, qa_sub, qb_sub, qa_neg, qb_neg, qa_mul, qb_mul,
         qa_two, qb_two, qa_zero, qb_zero]; norm_num)
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qConj, qc0_mul, qc1_mul, qc2_mul, qc3_mul, qc0_two, qc1_two, qc2_two, qc3_two,
         qa_add, qb_add, qa_sub, qb_sub, qa_neg, qb_neg, qa_mul, qb_mul,
         qa_two, qb_two, qa_zero, qb_zero]; norm_num)
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qc0_mul, qc1_mul, qc2_mul, qc3_mul, qc0_sub, qc1_sub, qc2_sub, qc3_sub,
         qc0_two, qc1_two, qc2_two, qc3_two, qa_add, qb_add, qa_sub, qb_sub, qa_mul, qb_mul,
         qa_two, qb_two, qa_zero, qb_zero]; norm_num)
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qConj, qc0_add, qc1_add, qc2_add, qc3_add, qc0_mul, qc1_mul, qc2_mul, qc3_mul,
         qc0_neg, qc1_neg, qc2_neg, qc3_neg, qc0_two, qc1_two, qc2_two, qc3_two,
         qa_add, qb_add, qa_sub, qb_sub, qa_neg, qb_neg, qa_mul, qb_mul,
         qa_two, qb_two, qa_zero, qb_zero]; norm_num)
  · apply qsqrt2_ext <;>
      (simp only [QN, qa_add, qb_add, qa_mul, qb_mul, qa_two, qb_two]; norm_num)
  · apply qsqrt2_ext <;>
      (simp only [QN, qc0_sub, qc1_sub, qc2_sub, qc3_sub, qc0_one, qc1_one, qc2_one, qc3_one,
         qa_add, qb_add, qa_sub, qb_sub, qa_mul, qb_mul, qa_one, qb_one,
         qa_two, qb_two, qa_zero, qb_zero]; norm_num)
  · apply qsqrt2_ext <;>
      (simp only [QN, qConj, qa_add, qb_add, qa_neg, qb_neg, qa_mul, qb_mul,
         qa_two, qb_two]; norm_num)
  · apply qsqrt2_ext <;>
      (simp only [QN, qConj, qc0_sub, qc1_sub, qc2_sub, qc3_sub, qc0_one, qc1_one, qc2_one, qc3_one,
         qa_add, qb_add, qa_sub, qb_sub, qa_neg, qb_neg, qa_mul, qb_mul,
         qa_one, qb_one, qa_two, qb_two, qa_zero, qb_zero]; norm_num)

private lemma baez_egan_inner_one (u : Quat) (hu : octInner u u = 2) :
    octInner (bOct * u) u = 1 ∧ octInner (qConj bOct * u) u = 1 := by
  have hENu : EN (QN u) = 1 := by
    rw [octInner_self] at hu
    have h3 : (2 * EN (QN u)) / 2 = 2 / 2 := congrArg (· / 2) hu
    have h4 : (2 * EN (QN u)) / 2 = EN (QN u) := by ring
    rw [h4] at h3
    norm_num at h3
    exact h3
  have hb := bOct_identities
  constructor
  · have h1 : octInner (bOct * u) u = -octInner (bOct * u) (-u) := by
      rw [octInner_neg_right, neg_neg]
    rw [h1, octInner]
    have hsub : bOct * u + -u = (bOct - 1) * u := by
      rw [sub_mul, one_mul, sub_eq_add_neg]
    rw [hsub, QN_neg, QN_mul, QN_mul, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1]
    ring_nf
    exact hENu
  · have h1 : octInner (qConj bOct * u) u = -octInner (qConj bOct * u) (-u) := by
      rw [octInner_neg_right, neg_neg]
    rw [h1, octInner]
    have hsub : qConj bOct * u + -u = (qConj bOct - 1) * u := by
      rw [sub_mul, one_mul, sub_eq_add_neg]
    rw [hsub, QN_neg, QN_mul, QN_mul, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2]
    ring_nf
    exact hENu

/-! ### Section 5: Part 4 — The Leech lattice `Λ_24` as a free rank-3 right `𝕆`-module -/

private lemma mul_two_inj_quat (a b : Quat) (hab : (2 : Quat) * a = 2 * b) : a = b := by
  have hq : ∀ r s : QSqrt2, (2 : QSqrt2) * r = 2 * s → r = s := by
    intro r s hrs
    have ha : 2 * r.a = 2 * s.a := by
      have := congrArg QSqrt2.a hrs
      simp only [qa_mul, qa_two, qb_two] at this
      have h1 : 2 * r.a + 2 * 0 * r.b = 2 * r.a := by ring
      have h2 : 2 * s.a + 2 * 0 * s.b = 2 * s.a := by ring
      rwa [h1, h2] at this
    have hb' : 2 * r.b = 2 * s.b := by
      have := congrArg QSqrt2.b hrs
      simp only [qb_mul, qa_two, qb_two] at this
      have h1 : 2 * r.b + 0 * r.a = 2 * r.b := by ring
      have h2 : 2 * s.b + 0 * s.a = 2 * s.b := by ring
      rwa [h1, h2] at this
    apply qsqrt2_ext
    · exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) ha
    · exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hb'
  apply quat_ext
  · apply hq
    have := congrArg Quat.c0 hab
    simp only [qc0_mul, qc0_two, qc1_two, qc2_two, qc3_two, zero_mul, sub_zero] at this
    exact this
  · apply hq
    have := congrArg Quat.c1 hab
    simp only [qc1_mul, qc0_two, qc1_two, qc2_two, qc3_two, zero_mul, add_zero, sub_zero] at this
    exact this
  · apply hq
    have := congrArg Quat.c2 hab
    simp only [qc2_mul, qc0_two, qc1_two, qc2_two, qc3_two, zero_mul, add_zero, sub_zero] at this
    exact this
  · apply hq
    have := congrArg Quat.c3 hab
    simp only [qc3_mul, qc0_two, qc1_two, qc2_two, qc3_two, zero_mul, add_zero, sub_zero] at this
    exact this

private def halfQuat (q : Quat) : Quat :=
  ⟨⟨q.c0.a / 2, q.c0.b / 2⟩, ⟨q.c1.a / 2, q.c1.b / 2⟩,
   ⟨q.c2.a / 2, q.c2.b / 2⟩, ⟨q.c3.a / 2, q.c3.b / 2⟩⟩

private lemma two_mul_halfQuat (q : Quat) : (2 : Quat) * halfQuat q = q := by
  apply quat_ext <;> apply qsqrt2_ext <;>
    (simp only [halfQuat, qc0_mul, qc1_mul, qc2_mul, qc3_mul, qc0_two, qc1_two, qc2_two, qc3_two,
       qa_add, qb_add, qa_sub, qb_sub, qa_mul, qb_mul, qa_two, qb_two, qa_zero, qb_zero]; ring)

private lemma octInner_halfQuat_left (x y : Quat) :
    octInner (halfQuat x) y = octInner x y / 2 := by
  have h : 2 * octInner (halfQuat x) y = octInner x y := by
    rw [← octInner_two_left, two_mul_halfQuat]
  rw [← h]
  ring

private lemma inLeech_add (u v : Quat × Quat × Quat) (hu : inLeech u) (hv : inLeech v) :
    inLeech (u + v) := by
  obtain ⟨x1, y1, z1, hx1, hy1, hz1, rfl⟩ := hu
  obtain ⟨x2, y2, z2, hx2, hy2, hz2, rfl⟩ := hv
  refine ⟨x1 + x2, y1 + y2, z1 + z2, inOctian_add hx1 hx2, inOctian_add hy1 hy2,
    inOctian_add hz1 hz2, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add]
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qa_add, qb_add]; ring)
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qa_add, qb_add]; ring)

private lemma inLeech_neg (u : Quat × Quat × Quat) (hu : inLeech u) : inLeech (-u) := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hu
  refine ⟨-x, -y, -z, inOctian_neg hx, inOctian_neg hy, inOctian_neg hz, ?_⟩
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg, mul_neg]
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qc0_neg, qc1_neg, qc2_neg, qc3_neg,
         qa_add, qb_add, qa_neg, qb_neg]; ring)
  · apply quat_ext <;> apply qsqrt2_ext <;>
      (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qc0_neg, qc1_neg, qc2_neg, qc3_neg,
         qa_add, qb_add, qa_neg, qb_neg]; ring)

private lemma inLeech_right_mul (u : Quat × Quat × Quat) (a : Quat)
    (hu : inLeech u) (ha : inOctian a) :
    inLeech (u.1 * a, u.2.1 * a, u.2.2 * a) := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hu
  refine ⟨x * a, y * a, z * a, inOctian_mul hx ha, inOctian_mul hy ha, inOctian_mul hz ha, ?_⟩
  simp only [add_mul, mul_assoc]

private lemma inLeech_free (x1 y1 z1 x2 y2 z2 : Quat)
    (h : (2 * x1 + bOct * y1 + qConj bOct * z1, bOct * y1 + z1, z1) =
         (2 * x2 + bOct * y2 + qConj bOct * z2, bOct * y2 + z2, z2)) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  have hz : z1 = z2 := congrArg (fun p => p.2.2) h
  subst hz
  have h2 : bOct * y1 + z1 = bOct * y2 + z1 := congrArg (fun p => p.2.1) h
  have hby : bOct * y1 = bOct * y2 := add_right_cancel h2
  have hb := bOct_identities
  have h2y : (2 : Quat) * y1 = 2 * y2 := by
    calc (2 : Quat) * y1 = (qConj bOct * bOct) * y1 := by rw [hb.2.2.1]
      _ = qConj bOct * (bOct * y1) := by rw [mul_assoc]
      _ = qConj bOct * (bOct * y2) := by rw [hby]
      _ = (qConj bOct * bOct) * y2 := by rw [← mul_assoc]
      _ = 2 * y2 := by rw [hb.2.2.1]
  have hy : y1 = y2 := mul_two_inj_quat y1 y2 h2y
  subst hy
  have h1 : 2 * x1 + bOct * y1 + qConj bOct * z1 = 2 * x2 + bOct * y1 + qConj bOct * z1 :=
    congrArg Prod.fst h
  have h2x : (2 : Quat) * x1 = 2 * x2 := add_right_cancel (add_right_cancel h1)
  exact ⟨mul_two_inj_quat x1 x2 h2x, rfl, rfl⟩

private lemma leechInner_pos_def (w : Quat × Quat × Quat) (hw : w ≠ 0) :
    0 < leechInner w w := by
  rcases w with ⟨w1, w2, w3⟩
  simp only [leechInner, octInner_self]
  have h1 := EN_QN_nonneg w1
  have h2 := EN_QN_nonneg w2
  have h3 := EN_QN_nonneg w3
  have hsum_pos : 0 < EN (QN w1) + EN (QN w2) + EN (QN w3) := by
    by_cases hw1 : w1 ≠ 0
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (EN_QN_pos w1 hw1) h2) h3
    · by_cases hw2 : w2 ≠ 0
      · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h1 (EN_QN_pos w2 hw2)) h3
      · have hw3 : w3 ≠ 0 := by
          intro hw3
          apply hw
          have e1 : w1 = 0 := Classical.not_not.mp hw1
          have e2 : w2 = 0 := Classical.not_not.mp hw2
          subst e1 e2 hw3
          rfl
        exact add_pos_of_nonneg_of_pos (Rat.add_nonneg h1 h2) (EN_QN_pos w3 hw3)
  have heq : (2 * EN (QN w1) + 2 * EN (QN w2) + 2 * EN (QN w3)) / 2 =
      EN (QN w1) + EN (QN w2) + EN (QN w3) := by ring
  rw [heq]
  exact hsum_pos

private lemma qConj_qConj (q : Quat) : qConj (qConj q) = q := by
  cases q
  apply quat_ext <;> simp [qConj]

private lemma leechInner_expand (w1 w2 w3 x y z : Quat) :
    leechInner (w1, w2, w3) (2 * x + bOct * y + qConj bOct * z, bOct * y + z, z) =
      octInner w1 x +
      octInner (qConj bOct * (w1 + w2)) y / 2 +
      octInner (bOct * w1 + w2 + w3) z / 2 := by
  simp only [leechInner, octInner_add_right, octInner_two_right]
  rw [octInner_mul_left_adj bOct w1 y, octInner_mul_left_adj bOct w2 y,
      octInner_mul_left_adj (qConj bOct) w1 z, qConj_qConj]
  rw [mul_add, octInner_add_left, octInner_add_left, octInner_add_left]
  ring

private lemma leechInner_inLeech_int (u v : Quat × Quat × Quat)
    (hu : inLeech u) (hv : inLeech v) : ∃ k : ℤ, leechInner u v = k := by
  obtain ⟨x1, y1, z1, hx1, hy1, hz1, rfl⟩ := hu
  obtain ⟨x2, y2, z2, hx2, hy2, hz2, rfl⟩ := hv
  have hb := bOct_identities
  have hbo := bOct_inOctian
  have hbc := qConj_bOct_inOctian
  set w1 : Quat := 2 * x1 + bOct * y1 + qConj bOct * z1
  set w2 : Quat := bOct * y1 + z1
  set w3 : Quat := z1
  have hw1 : inOctian w1 := by
    dsimp only [w1]
    rw [two_mul]
    exact inOctian_add (inOctian_add (inOctian_add hx1 hx1) (inOctian_mul hbo hy1))
      (inOctian_mul hbc hz1)
  have hmul2 : ∀ p q : Quat, p * (2 * q) = 2 * (p * q) := by
    intro p q; rw [two_mul, mul_add, two_mul]
  have hw12 : qConj bOct * (w1 + w2) = 2 * (qConj bOct * x1 + 2 * y1 - bOct * z1) := by
    dsimp only [w1, w2]
    calc qConj bOct * (2 * x1 + bOct * y1 + qConj bOct * z1 + (bOct * y1 + z1))
        = qConj bOct * (2 * x1) + qConj bOct * (bOct * y1) + qConj bOct * (qConj bOct * z1) +
          (qConj bOct * (bOct * y1) + qConj bOct * z1) := by simp only [mul_add]
      _ = 2 * (qConj bOct * x1) + (qConj bOct * bOct) * y1 + (qConj bOct * qConj bOct) * z1 +
          ((qConj bOct * bOct) * y1 + qConj bOct * z1) := by rw [hmul2]; simp only [mul_assoc]
      _ = 2 * (qConj bOct * x1) + 2 * (2 * y1) + (qConj bOct * qConj bOct + qConj bOct) * z1 := by
          rw [hb.2.2.1, add_mul, two_mul (2 * y1)]
          apply quat_ext <;> apply qsqrt2_ext <;>
            (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qa_add, qb_add]; ring)
      _ = 2 * (qConj bOct * x1) + 2 * (2 * y1) + -(2 * bOct) * z1 := by rw [hb.2.2.2.2.1]
      _ = 2 * (qConj bOct * x1 + 2 * y1 - bOct * z1) := by
          rw [neg_mul, mul_assoc, mul_sub, mul_add, sub_eq_add_neg]
  have hw123 : bOct * w1 + w2 + w3 = 2 * (bOct * x1 + bOct * y1 - y1 + 2 * z1) := by
    dsimp only [w1, w2, w3]
    calc bOct * (2 * x1 + bOct * y1 + qConj bOct * z1) + (bOct * y1 + z1) + z1
        = bOct * (2 * x1) + bOct * (bOct * y1) + bOct * (qConj bOct * z1) +
          (bOct * y1 + z1) + z1 := by simp only [mul_add]
      _ = 2 * (bOct * x1) + (bOct * bOct) * y1 + (bOct * qConj bOct) * z1 +
          (bOct * y1 + z1) + z1 := by rw [hmul2]; simp only [mul_assoc]
      _ = 2 * (bOct * x1) + (bOct - 2) * y1 + 2 * z1 + (bOct * y1 + z1) + z1 := by
          rw [hb.2.2.2.1, hb.2.1]
      _ = 2 * (bOct * x1 + bOct * y1 - y1 + 2 * z1) := by
          rw [sub_mul, mul_add, mul_sub, mul_add, two_mul (bOct * y1), two_mul (2 * z1),
              two_mul z1]
          apply quat_ext <;> apply qsqrt2_ext <;>
            (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qc0_sub, qc1_sub, qc2_sub, qc3_sub,
               qa_add, qb_add, qa_sub, qb_sub]; ring)
  rw [leechInner_expand, hw12, hw123, octInner_two_left, octInner_two_left]
  have h1 : inOctian (qConj bOct * x1 + 2 * y1 - bOct * z1) := by
    rw [two_mul]
    exact inOctian_sub (inOctian_add (inOctian_mul hbc hx1) (inOctian_add hy1 hy1))
      (inOctian_mul hbo hz1)
  have h2 : inOctian (bOct * x1 + bOct * y1 - y1 + 2 * z1) := by
    rw [two_mul]
    exact inOctian_add (inOctian_sub (inOctian_add (inOctian_mul hbo hx1) (inOctian_mul hbo hy1)) hy1)
      (inOctian_add hz1 hz1)
  obtain ⟨k1, hk1⟩ := octInner_inOctian_int w1 x2 hw1 hx2
  obtain ⟨k2, hk2⟩ := octInner_inOctian_int _ y2 h1 hy2
  obtain ⟨k3, hk3⟩ := octInner_inOctian_int _ z2 h2 hz2
  refine ⟨k1 + k2 + k3, ?_⟩
  rw [hk1, hk2, hk3]
  push_cast
  ring

private lemma leechInner_add_left (a b c : Quat × Quat × Quat) :
    leechInner (a + b) c = leechInner a c + leechInner b c := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  rcases c with ⟨c1, c2, c3⟩
  simp only [leechInner, Prod.fst_add, Prod.snd_add, octInner_add_left]
  ring

private lemma leechInner_comm (a b : Quat × Quat × Quat) :
    leechInner a b = leechInner b a := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b with ⟨b1, b2, b3⟩
  simp only [leechInner, octInner_comm]

private lemma leechInner_self_add (a b : Quat × Quat × Quat) :
    leechInner (a + b) (a + b) = leechInner a a + leechInner b b + 2 * leechInner a b := by
  rw [leechInner_add_left, leechInner_comm a (a + b), leechInner_add_left,
      leechInner_comm b (a + b), leechInner_add_left, leechInner_comm b a]
  ring

private lemma QN_two_quat : QN (2 : Quat) = 2 * 2 := by
  apply qsqrt2_ext <;>
    (simp only [QN, qc0_two, qc1_two, qc2_two, qc3_two,
       qa_add, qb_add, qa_mul, qb_mul, qa_two, qb_two, qa_zero, qb_zero]; norm_num)

private lemma EN_QN_two_mul (x : Quat) : EN (QN (2 * x)) = 4 * EN (QN x) := by
  rw [QN_mul, QN_two_quat, mul_assoc, EN_two_mul, EN_two_mul]
  ring

private lemma leechInner_inLeech_even (u : Quat × Quat × Quat) (hu : inLeech u) :
    ∃ k : ℤ, leechInner u u = 2 * k := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hu
  set u1 : Quat × Quat × Quat := (2 * x, 0, 0)
  set u2 : Quat × Quat × Quat := (bOct * y, bOct * y, 0)
  set u3 : Quat × Quat × Quat := (qConj bOct * z, z, z)
  have hu_eq : (2 * x + bOct * y + qConj bOct * z, bOct * y + z, z) = (u1 + u2) + u3 := by
    ext <;> simp [u1, u2, u3]
  have hu1 : inLeech u1 := ⟨x, 0, 0, hx, inOctian_zero, inOctian_zero, by simp [u1]⟩
  have hu2 : inLeech u2 := ⟨0, y, 0, inOctian_zero, hy, inOctian_zero, by simp [u2]⟩
  have hu3 : inLeech u3 := ⟨0, 0, z, inOctian_zero, inOctian_zero, hz, by simp [u3]⟩
  have hb := bOct_identities
  obtain ⟨kx, hkx⟩ := EN_QN_inOctian_int x hx
  obtain ⟨ky, hky⟩ := EN_QN_inOctian_int y hy
  obtain ⟨kz, hkz⟩ := EN_QN_inOctian_int z hz
  obtain ⟨k12, hk12⟩ := leechInner_inLeech_int u1 u2 hu1 hu2
  obtain ⟨k123, hk123⟩ := leechInner_inLeech_int (u1 + u2) u3 (inLeech_add u1 u2 hu1 hu2) hu3
  have he1 : leechInner u1 u1 = 2 * (2 * (kx : ℚ)) := by
    simp only [leechInner, u1, octInner_self, EN_QN_two_mul, QN_zero, EN_zero, hkx]
    ring
  have he2 : leechInner u2 u2 = 2 * (2 * (ky : ℚ)) := by
    simp only [leechInner, u2, octInner_self, QN_mul, hb.2.2.2.2.2.1, EN_two_mul, QN_zero, EN_zero,
      hky]
    ring
  have he3 : leechInner u3 u3 = 2 * (2 * (kz : ℚ)) := by
    simp only [leechInner, u3, octInner_self, QN_mul, hb.2.2.2.2.2.2.2.1, EN_two_mul, hkz]
    ring
  refine ⟨2 * kx + 2 * ky + 2 * kz + k12 + k123, ?_⟩
  rw [hu_eq, leechInner_self_add, leechInner_self_add, he1, he2, he3, hk12, hk123]
  push_cast
  ring

private lemma leech_self_dual (w : Quat × Quat × Quat) :
    (∀ u : Quat × Quat × Quat, inLeech u → ∃ k : ℤ, leechInner w u = k) ↔ inLeech w := by
  constructor
  · intro hw
    rcases w with ⟨w1, w2, w3⟩
    have hb := bOct_identities
    have hbo := bOct_inOctian
    have hbc := qConj_bOct_inOctian
    have hw1 : inOctian w1 := by
      rw [← octian_self_dual]
      intro x hx
      have hu : inLeech (2 * x, 0, 0) :=
        ⟨x, 0, 0, hx, inOctian_zero, inOctian_zero, by simp⟩
      obtain ⟨k, hk⟩ := hw _ hu
      refine ⟨k, ?_⟩
      simp only [leechInner, octInner_two_right, octInner_zero_right] at hk
      have hsimp : (2 * octInner w1 x + 0 + 0) / 2 = octInner w1 x := by ring
      rwa [hsimp] at hk
    set t : Quat := halfQuat (qConj bOct * (w1 + w2))
    have ht : inOctian t := by
      rw [← octian_self_dual]
      intro y hy
      have hu : inLeech (bOct * y, bOct * y, 0) :=
        ⟨0, y, 0, inOctian_zero, hy, inOctian_zero, by simp⟩
      obtain ⟨k, hk⟩ := hw _ hu
      refine ⟨k, ?_⟩
      dsimp only [t]
      rw [octInner_halfQuat_left, ← hk]
      simp only [leechInner, octInner_zero_right, add_zero, octInner_mul_left_adj,
        mul_add, octInner_add_left]
    set s : Quat := halfQuat (bOct * w1 + w2 + w3)
    have hs : inOctian s := by
      rw [← octian_self_dual]
      intro z hz
      have hu : inLeech (qConj bOct * z, z, z) :=
        ⟨0, 0, z, inOctian_zero, inOctian_zero, hz, by simp⟩
      obtain ⟨k, hk⟩ := hw _ hu
      refine ⟨k, ?_⟩
      dsimp only [s]
      rw [octInner_halfQuat_left, ← hk]
      simp only [leechInner, octInner_mul_left_adj, qConj_qConj, octInner_add_left]
    have h12 : w1 + w2 = bOct * t := by
      have h2t : (2 : Quat) * t = qConj bOct * (w1 + w2) := two_mul_halfQuat _
      have hmul : bOct * (2 * t) = bOct * (qConj bOct * (w1 + w2)) := congrArg (bOct * ·) h2t
      have hL : bOct * (2 * t) = 2 * (bOct * t) := by rw [two_mul, mul_add, two_mul]
      have hR : bOct * (qConj bOct * (w1 + w2)) = 2 * (w1 + w2) := by
        rw [← mul_assoc, hb.2.1]
      rw [hL, hR] at hmul
      exact mul_two_inj_quat _ _ hmul.symm
    have h123 : bOct * w1 + w2 + w3 = 2 * s := (two_mul_halfQuat _).symm
    have hw2 : inOctian w2 := by
      have eq2 : w2 = bOct * t - w1 := eq_sub_of_add_eq' h12
      rw [eq2]
      exact inOctian_sub (inOctian_mul hbo ht) hw1
    have hw3 : inOctian w3 := by
      have eq3 : w3 = 2 * s - (bOct * w1 + w2) := eq_sub_of_add_eq' h123
      rw [eq3, two_mul]
      exact inOctian_sub (inOctian_add hs hs) (inOctian_add (inOctian_mul hbo hw1) hw2)
    set z : Quat := w3
    set y : Quat := qConj bOct * s - w1 - qConj bOct * w3
    set x : Quat := 2 * w1 + bOct * s + t - bOct * t
    have hy : inOctian y :=
      inOctian_sub (inOctian_sub (inOctian_mul hbc hs) hw1) (inOctian_mul hbc hw3)
    have hx : inOctian x := by
      dsimp only [x]
      rw [two_mul]
      exact inOctian_sub (inOctian_add (inOctian_add (inOctian_add hw1 hw1)
        (inOctian_mul hbo hs)) ht) (inOctian_mul hbo ht)
    have hby_z : bOct * y + z = w2 := by
      dsimp only [y, z]
      rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hb.2.1]
      have eq3 : w2 + w3 = 2 * s - bOct * w1 :=
        eq_sub_of_add_eq' (add_assoc (bOct * w1) w2 w3 ▸ h123)
      have hstep : 2 * s - bOct * w1 - 2 * w3 + w3 = (w2 + w3) - w3 := by
        rw [eq3, two_mul w3]
        apply quat_ext <;> apply qsqrt2_ext <;>
          (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qc0_sub, qc1_sub, qc2_sub, qc3_sub,
             qa_add, qb_add, qa_sub, qb_sub]; ring)
      rw [hstep, add_sub_cancel_right]
    have htop : 2 * x + bOct * y + qConj bOct * z = w1 := by
      have hby : bOct * y = w2 - w3 := eq_sub_of_add_eq hby_z
      have hbc_z : qConj bOct * z = w3 - bOct * w3 := by
        have h1 : qConj bOct = 1 - bOct := eq_sub_of_add_eq' hb.1
        dsimp only [z]
        rw [h1, sub_mul, one_mul]
      have hbw3 : bOct * w3 = 2 * (bOct * s) - (bOct - 2) * w1 - bOct * w2 := by
        have eq3 : w3 = 2 * s - bOct * w1 - w2 := by
          have := eq_sub_of_add_eq' h123
          rw [sub_add_eq_sub_sub] at this
          exact this
        rw [eq3, mul_sub, mul_sub]
        have h2s : bOct * (2 * s) = 2 * (bOct * s) := by rw [two_mul, mul_add, two_mul]
        rw [h2s, ← mul_assoc bOct bOct w1, hb.2.2.2.1]
      have hbw12 : bOct * w1 + bOct * w2 = bOct * t - 2 * t := by
        rw [← mul_add, h12, ← mul_assoc, hb.2.2.2.1, sub_mul]
      rw [hby, hbc_z]
      dsimp only [x]
      have hmid : 2 * (2 * w1 + bOct * s + t - bOct * t) + (w2 - w3) + (w3 - bOct * w3) =
          4 * w1 + 2 * (bOct * s) + 2 * t - 2 * (bOct * t) + w2 - bOct * w3 := by
        have h4 : (2 : Quat) * (2 * w1) = 4 * w1 := by
          rw [← mul_assoc]; norm_num
        rw [mul_sub, mul_add, mul_add, h4]
        apply quat_ext <;> apply qsqrt2_ext <;>
          (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qc0_sub, qc1_sub, qc2_sub, qc3_sub,
             qa_add, qb_add, qa_sub, qb_sub]; ring)
      rw [hmid, hbw3]
      have hsub1 : (bOct - 2) * w1 = bOct * w1 - 2 * w1 := by rw [sub_mul]
      rw [hsub1]
      have hrearr : 4 * w1 + 2 * (bOct * s) + 2 * t - 2 * (bOct * t) + w2 -
          (2 * (bOct * s) - (bOct * w1 - 2 * w1) - bOct * w2) =
          2 * w1 + 2 * t - 2 * (bOct * t) + w2 + (bOct * w1 + bOct * w2) := by
        have h42 : (4 : Quat) * w1 - 2 * w1 = 2 * w1 := by
          have : (4 : Quat) * w1 = 2 * w1 + 2 * w1 := by
            have h4 : (4 : Quat) = 2 + 2 := by norm_num
            rw [h4, add_mul]
          rw [this, add_sub_cancel_right]
        calc 4 * w1 + 2 * (bOct * s) + 2 * t - 2 * (bOct * t) + w2 -
              (2 * (bOct * s) - (bOct * w1 - 2 * w1) - bOct * w2)
            = (4 * w1 - 2 * w1) + 2 * t - 2 * (bOct * t) + w2 + (bOct * w1 + bOct * w2) := by
                apply quat_ext <;> apply qsqrt2_ext <;>
                  (simp only [qc0_add, qc1_add, qc2_add, qc3_add,
                     qc0_sub, qc1_sub, qc2_sub, qc3_sub,
                     qa_add, qb_add, qa_sub, qb_sub]; ring)
          _ = 2 * w1 + 2 * t - 2 * (bOct * t) + w2 + (bOct * w1 + bOct * w2) := by rw [h42]
      rw [hrearr, hbw12]
      have hfin : 2 * w1 + 2 * t - 2 * (bOct * t) + w2 + (bOct * t - 2 * t) =
          w1 + (w1 + w2) - bOct * t := by
        rw [two_mul w1, two_mul (bOct * t)]
        apply quat_ext <;> apply qsqrt2_ext <;>
          (simp only [qc0_add, qc1_add, qc2_add, qc3_add, qc0_sub, qc1_sub, qc2_sub, qc3_sub,
             qa_add, qb_add, qa_sub, qb_sub]; ring)
      rw [hfin, h12, add_sub_cancel_right]
    refine ⟨x, y, z, hx, hy, hw3, ?_⟩
    rw [htop, hby_z]
  · intro hw u hu
    exact leechInner_inLeech_int w u hw hu

private lemma leech_no_roots (w : Quat × Quat × Quat) (hw : inLeech w) (hne : w ≠ 0) :
    4 ≤ leechInner w w := by
  obtain ⟨k, hk⟩ := leechInner_inLeech_even w hw
  have hpos : 0 < leechInner w w := leechInner_pos_def w hne
  rw [hk] at hpos
  have hk_pos : 0 < k := by
    have hq : ((0 : ℤ) : ℚ) < ((k : ℤ) : ℚ) := by
      rw [Int.cast_zero]
      exact rat_pos_of_two_mul_pos hpos
    exact Rat.intCast_lt_intCast.mp hq
  by_contra hlt
  have hk1 : k = 1 := by
    have hle : ¬ (2 : ℤ) ≤ k := by
      intro hk2
      apply hlt
      rw [hk]
      have hq : ((2 : ℤ) : ℚ) ≤ (k : ℚ) := Rat.intCast_le_intCast.mpr hk2
      have hsub : 0 ≤ (k : ℚ) - 2 := (Rat.le_iff_sub_nonneg _ _).mp hq
      have hmul : 0 ≤ 2 * ((k : ℚ) - 2) := Rat.mul_nonneg (by norm_num) hsub
      have h4 : 2 * (k : ℚ) - 4 = 2 * ((k : ℚ) - 2) := by ring
      rw [← h4] at hmul
      exact (Rat.le_iff_sub_nonneg _ _).mpr hmul
    omega
  rw [hk1] at hk
  have hnorm2 : leechInner w w = 2 := by
    rw [hk]; norm_num
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hw
  have hb := bOct_identities
  have hbo := bOct_inOctian
  have hbc := qConj_bOct_inOctian
  set u1 : Quat := 2 * x + bOct * y + qConj bOct * z
  set u2 : Quat := bOct * y + z
  set u3 : Quat := z
  have hu1 : inOctian u1 := by
    dsimp only [u1]; rw [two_mul]
    exact inOctian_add (inOctian_add (inOctian_add hx hx) (inOctian_mul hbo hy))
      (inOctian_mul hbc hz)
  have hu2 : inOctian u2 := inOctian_add (inOctian_mul hbo hy) hz
  obtain ⟨n1, hn1⟩ := EN_QN_inOctian_int u1 hu1
  obtain ⟨n2, hn2⟩ := EN_QN_inOctian_int u2 hu2
  obtain ⟨n3, hn3⟩ := EN_QN_inOctian_int u3 hz
  have hn1_nn : 0 ≤ n1 := Rat.intCast_nonneg.mp (hn1 ▸ EN_QN_nonneg u1)
  have hn2_nn : 0 ≤ n2 := Rat.intCast_nonneg.mp (hn2 ▸ EN_QN_nonneg u2)
  have hn3_nn : 0 ≤ n3 := Rat.intCast_nonneg.mp (hn3 ▸ EN_QN_nonneg u3)
  have hsum2 : n1 + n2 + n3 = 2 := by
    simp only [leechInner, octInner_self] at hnorm2
    have heq : (2 * EN (QN u1) + 2 * EN (QN u2) + 2 * EN (QN u3)) / 2 =
        EN (QN u1) + EN (QN u2) + EN (QN u3) := by ring
    rw [heq, hn1, hn2, hn3] at hnorm2
    exact Int.cast_injective (by push_cast; exact hnorm2)
  have heven_of_b_mul : ∀ p q : Quat, inOctian q → p = bOct * q →
      ∀ n : ℤ, EN (QN p) = n → 2 ∣ n := by
    intro p q hq hp n hn
    obtain ⟨m, hm⟩ := EN_QN_inOctian_int q hq
    refine ⟨m, ?_⟩
    rw [hp, QN_mul, hb.2.2.2.2.2.1, EN_two_mul, hm] at hn
    exact @Int.cast_injective ℚ _ _ _ _ (by rw [Int.cast_mul, Int.cast_ofNat]; exact hn.symm)
  have heven_of_bc_mul : ∀ p q : Quat, inOctian q → p = qConj bOct * q →
      ∀ n : ℤ, EN (QN p) = n → 2 ∣ n := by
    intro p q hq hp n hn
    obtain ⟨m, hm⟩ := EN_QN_inOctian_int q hq
    refine ⟨m, ?_⟩
    rw [hp, QN_mul, hb.2.2.2.2.2.2.2.1, EN_two_mul, hm] at hn
    exact @Int.cast_injective ℚ _ _ _ _ (by rw [Int.cast_mul, Int.cast_ofNat]; exact hn.symm)
  have hzero_of_n0 : ∀ p : Quat, ∀ n : ℤ, EN (QN p) = n → n = 0 → p = 0 := by
    intro p n hn hn0
    rw [hn0, Int.cast_zero] at hn
    exact (EN_QN_eq_zero_iff p).mp hn
  by_cases hn3_0 : n3 = 0
  · have hz0 : z = 0 := hzero_of_n0 u3 n3 hn3 hn3_0
    have hu2_eq : u2 = bOct * y := by dsimp only [u2]; rw [hz0, add_zero]
    have h2_n2 : 2 ∣ n2 := heven_of_b_mul u2 y hy hu2_eq n2 hn2
    by_cases hn2_0 : n2 = 0
    · have hu2_0 : u2 = 0 := hzero_of_n0 u2 n2 hn2 hn2_0
      have hu1_eq : u1 = 2 * x := by
        dsimp only [u1]; rw [hz0, mul_zero, add_zero]
        have hby0 : bOct * y = 0 := by rw [← hu2_eq, hu2_0]
        rw [hby0, add_zero]
      obtain ⟨mx, hmx⟩ := EN_QN_inOctian_int x hx
      have hn1_4 : n1 = 4 * mx := by
        rw [hu1_eq, EN_QN_two_mul, hmx] at hn1
        exact @Int.cast_injective ℚ _ _ _ _ (by rw [Int.cast_mul, Int.cast_ofNat]; exact hn1.symm)
      omega
    · have hn1_0 : n1 = 0 := by omega
      have hu1_0 : u1 = 0 := hzero_of_n0 u1 n1 hn1 hn1_0
      have hby_eq : bOct * y = -(2 * x) := by
        dsimp only [u1] at hu1_0
        rw [hz0, mul_zero, add_zero] at hu1_0
        exact eq_neg_of_add_eq_zero_right hu1_0
      have hy_eq : y = qConj bOct * (-x) := by
        have hmul : bOct * y = bOct * (qConj bOct * (-x)) := by
          rw [← mul_assoc, hb.2.1, mul_neg, hby_eq]
        have h2y : (2 : Quat) * y = 2 * (qConj bOct * (-x)) := by
          calc (2 : Quat) * y = qConj bOct * (bOct * y) := by rw [← mul_assoc, hb.2.2.1]
            _ = qConj bOct * (bOct * (qConj bOct * (-x))) := by rw [hmul]
            _ = (qConj bOct * bOct) * (qConj bOct * (-x)) := by rw [← mul_assoc]
            _ = 2 * (qConj bOct * (-x)) := by rw [hb.2.2.1]
        exact mul_two_inj_quat _ _ h2y
      obtain ⟨my, hmy⟩ := EN_QN_inOctian_int y hy
      have h2_my : 2 ∣ my := heven_of_bc_mul y (-x) (inOctian_neg hx) hy_eq my hmy
      have hn2_eq : n2 = 2 * my := by
        rw [hu2_eq, QN_mul, hb.2.2.2.2.2.1, EN_two_mul, hmy] at hn2
        exact @Int.cast_injective ℚ _ _ _ _ (by rw [Int.cast_mul, Int.cast_ofNat]; exact hn2.symm)
      omega
  · by_cases hn3_2 : n3 = 2
    · have hn1_0 : n1 = 0 := by omega
      have hn2_0 : n2 = 0 := by omega
      have hu1_0 : u1 = 0 := hzero_of_n0 u1 n1 hn1 hn1_0
      have hu2_0 : u2 = 0 := hzero_of_n0 u2 n2 hn2 hn2_0
      have hz_eq : z = bOct * (-y) := by
        dsimp only [u2] at hu2_0
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_right hu2_0
      obtain ⟨my, hmy⟩ := EN_QN_inOctian_int y hy
      have hn3_2my : n3 = 2 * my := by
        have h1 : EN (QN z) = 2 * EN (QN y) := by
          rw [hz_eq, QN_mul, hb.2.2.2.2.2.1, QN_neg, EN_two_mul]
        dsimp only [u3] at hn3
        rw [h1, hmy] at hn3
        exact @Int.cast_injective ℚ _ _ _ _ (by rw [Int.cast_mul, Int.cast_ofNat]; exact hn3.symm)
      have hy_eq : y = qConj bOct * (y - x) := by
        dsimp only [u1] at hu1_0
        rw [hz_eq, mul_neg bOct y, mul_neg (qConj bOct) (bOct * y), ← mul_assoc, hb.2.2.1] at hu1_0
        have hby : bOct * y = 2 * (y - x) := by
          rw [mul_sub]
          have : 2 * x + bOct * y + -(2 * y) = 0 := hu1_0
          calc bOct * y = 2 * y - 2 * x + (2 * x + bOct * y + -(2 * y)) := by
                apply quat_ext <;> apply qsqrt2_ext <;>
                  (simp only [qc0_add, qc1_add, qc2_add, qc3_add,
                     qc0_sub, qc1_sub, qc2_sub, qc3_sub,
                     qc0_neg, qc1_neg, qc2_neg, qc3_neg,
                     qa_add, qb_add, qa_sub, qb_sub, qa_neg, qb_neg]; ring)
            _ = 2 * y - 2 * x := by rw [this, add_zero]
        have hmul : bOct * y = bOct * (qConj bOct * (y - x)) := by
          rw [← mul_assoc, hb.2.1, hby]
        have h2y : (2 : Quat) * y = 2 * (qConj bOct * (y - x)) := by
          calc (2 : Quat) * y = qConj bOct * (bOct * y) := by rw [← mul_assoc, hb.2.2.1]
            _ = qConj bOct * (bOct * (qConj bOct * (y - x))) := by rw [hmul]
            _ = (qConj bOct * bOct) * (qConj bOct * (y - x)) := by rw [← mul_assoc]
            _ = 2 * (qConj bOct * (y - x)) := by rw [hb.2.2.1]
        exact mul_two_inj_quat _ _ h2y
      have h2_my : 2 ∣ my := heven_of_bc_mul y (y - x) (inOctian_sub hy hx) hy_eq my hmy
      omega
    · have hn3_1 : n3 = 1 := by omega
      by_cases hn2_0 : n2 = 0
      · have hu2_0 : u2 = 0 := hzero_of_n0 u2 n2 hn2 hn2_0
        have hz_eq : z = bOct * (-y) := by
          dsimp only [u2] at hu2_0
          rw [mul_neg]
          exact eq_neg_of_add_eq_zero_right hu2_0
        have h2_n3 : 2 ∣ n3 := heven_of_b_mul u3 (-y) (inOctian_neg hy) hz_eq n3 hn3
        omega
      · have hn1_0 : n1 = 0 := by omega
        have hu1_0 : u1 = 0 := hzero_of_n0 u1 n1 hn1 hn1_0
        have hz_eq : z = bOct * (z - y - qConj bOct * x) := by
          have h1 : z = bOct * z + qConj bOct * z := by
            rw [← add_mul, hb.1, one_mul]
          have hbc_z : qConj bOct * z = -(2 * x + bOct * y) :=
            eq_neg_of_add_eq_zero_right hu1_0
          conv_lhs => rw [h1, hbc_z]
          rw [mul_sub, mul_sub, ← mul_assoc, hb.2.1]
          apply quat_ext <;> apply qsqrt2_ext <;>
            (simp only [qc0_add, qc1_add, qc2_add, qc3_add,
               qc0_sub, qc1_sub, qc2_sub, qc3_sub,
               qc0_neg, qc1_neg, qc2_neg, qc3_neg,
               qa_add, qb_add, qa_sub, qb_sub, qa_neg, qb_neg]; ring)
        have hmem : inOctian (z - y - qConj bOct * x) :=
          inOctian_sub (inOctian_sub hz hy) (inOctian_mul hbc hx)
        have h2_n3 : 2 ∣ n3 := heven_of_b_mul u3 _ hmem hz_eq n3 hn3
        omega

private lemma leech_exists_norm_four :
    ∃ w : Quat × Quat × Quat, inLeech w ∧ leechInner w w = 4 := by
  refine ⟨(2, 0, 0), ⟨1, 0, 0, inOctian_one, inOctian_zero, inOctian_zero, by simp⟩, ?_⟩
  simp only [leechInner, octInner_self, QN_zero, EN_zero]
  have h : EN (QN (2 : Quat)) = 4 := by
    rw [QN_two_quat]
    simp only [EN, qa_mul, qb_mul, qa_two, qb_two]
    norm_num
  rw [h]
  norm_num

end OMA.P_mo_353486

theorem OMA.solution : type_of% @OMA.S_mo_353486.main :=
  ⟨⟨OMA.P_mo_353486.inOctian_one,
    fun _ _ hx hy => OMA.P_mo_353486.inOctian_add hx hy,
    fun _ hx => OMA.P_mo_353486.inOctian_neg hx,
    fun _ _ hx hy => OMA.P_mo_353486.inOctian_mul hx hy,
    OMA.P_mo_353486.inOctian_noncomm,
    OMA.P_mo_353486.QN_inOctian_int⟩,
   ⟨OMA.P_mo_353486.octInner_basis_eq_gram,
    OMA.P_mo_353486.octInner_pos_def,
    OMA.P_mo_353486.octInner_inOctian_int,
    OMA.P_mo_353486.octInner_inOctian_even,
    ⟨OMA.P_mo_353486.octGramInv, OMA.P_mo_353486.octGram_mul_inv⟩,
    OMA.P_mo_353486.octian_self_dual,
    OMA.P_mo_353486.minimal_QN_cases,
    OMA.P_mo_353486.minimal_scaling_bij⟩,
   ⟨OMA.P_mo_353486.unit_quat_isometry,
    OMA.P_mo_353486.QN_beta,
    OMA.P_mo_353486.bOct_inOctian,
    OMA.P_mo_353486.qConj_bOct_inOctian,
    OMA.P_mo_353486.baez_egan_inner_one⟩,
   ⟨OMA.P_mo_353486.inLeech_add,
    OMA.P_mo_353486.inLeech_neg,
    OMA.P_mo_353486.inLeech_right_mul,
    OMA.P_mo_353486.inLeech_free,
    OMA.P_mo_353486.leechInner_pos_def,
    OMA.P_mo_353486.leechInner_inLeech_int,
    OMA.P_mo_353486.leechInner_inLeech_even,
    OMA.P_mo_353486.leech_self_dual,
    OMA.P_mo_353486.leech_no_roots,
    OMA.P_mo_353486.leech_exists_norm_four⟩⟩
