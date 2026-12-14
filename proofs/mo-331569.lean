import OMAStatements.S_mo_331569

namespace OMA.S_mo_331569

private lemma q_add_le_add_right {a b c : ℚ} (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

private lemma q_add_lt_add_right {a b c : ℚ} (h : a < b) : a + c < b + c := by
  refine lt_of_le_of_ne (q_add_le_add_right (le_of_lt h)) ?_
  intro heq
  exact ne_of_lt h (add_right_cancel heq)

private lemma q_add_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h1 : 0 + b ≤ a + b := q_add_le_add_right ha
  rw [zero_add] at h1
  exact le_trans hb h1

private lemma q_sub_nonneg_of_le {a b : ℚ} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 : a + (-a) ≤ b + (-a) := q_add_le_add_right h
  have h2 : a + (-a) = 0 := by ring
  have h3 : b + (-a) = b - a := by ring
  rw [h2, h3] at h1
  exact h1

private lemma q_le_of_sub_nonneg {a b : ℚ} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 : 0 + a ≤ (b - a) + a := q_add_le_add_right h
  have h2 : (0 : ℚ) + a = a := by ring
  have h3 : (b - a) + a = b := by ring
  rw [h2, h3] at h1
  exact h1

private lemma q_sub_pos_of_lt {a b : ℚ} (h : a < b) : 0 < b - a := by
  have h1 : a + (-a) < b + (-a) := q_add_lt_add_right h
  have h2 : a + (-a) = 0 := by ring
  have h3 : b + (-a) = b - a := by ring
  rw [h2, h3] at h1
  exact h1

private lemma q_neg_pos_of_neg {a : ℚ} (h : a < 0) : 0 < -a := by
  have h1 := q_sub_pos_of_lt h
  have h2 : (0 : ℚ) - a = -a := by ring
  rw [h2] at h1
  exact h1

private lemma q_nonneg_of_mul_nonneg_right {a b : ℚ} (hb : 0 < b) (h : 0 ≤ a * b) : 0 ≤ a := by
  rcases lt_or_ge a 0 with ha | ha
  · exfalso
    have hna : 0 < -a := q_neg_pos_of_neg ha
    have hp : 0 < (-a) * b := Rat.mul_pos hna hb
    have hneg : 0 < -(a * b) := by
      have heq : (-a) * b = -(a * b) := by ring
      rw [← heq]
      exact hp
    have hle : a * b < 0 := by
      have h1 := q_add_lt_add_right (c := a * b) hneg
      have h2 : (0 : ℚ) + a * b = a * b := by ring
      have h3 : -(a * b) + a * b = 0 := by ring
      rw [h2, h3] at h1
      exact h1
    exact not_lt_of_ge h hle
  · exact ha

private lemma q_nonpos_of_mul_nonneg_neg {a b : ℚ} (hb : b < 0) (h : 0 ≤ a * b) : a ≤ 0 := by
  have hnb : 0 < -b := q_neg_pos_of_neg hb
  have h' : 0 ≤ (-a) * (-b) := by
    have heq : (-a) * (-b) = a * b := by ring
    rw [heq]
    exact h
  have hna : 0 ≤ -a := q_nonneg_of_mul_nonneg_right hnb h'
  have h1 := q_add_le_add_right (c := a) hna
  have h2 : (0 : ℚ) + a = a := by ring
  have h3 : -a + a = 0 := by ring
  rw [h2, h3] at h1
  exact h1

private lemma q_nonpos_of_mul_nonpos_pos {a b : ℚ} (hb : 0 < b) (h : a * b ≤ 0) : a ≤ 0 := by
  have h' : 0 ≤ (-a) * b := by
    have h1 := q_sub_nonneg_of_le h
    have heq : 0 - a * b = (-a) * b := by ring
    rw [← heq]
    exact h1
  have hna : 0 ≤ -a := q_nonneg_of_mul_nonneg_right hb h'
  have h1 := q_add_le_add_right (c := a) hna
  have h2 : (0 : ℚ) + a = a := by ring
  have h3 : -a + a = 0 := by ring
  rw [h2, h3] at h1
  exact h1

private lemma q_nat_add_one_pos (k : ℕ) : (0 : ℚ) < (k : ℚ) + 1 := by
  have hk : (0 : ℚ) ≤ (k : ℚ) := Rat.natCast_nonneg
  have h1 : (0 : ℚ) + 1 ≤ (k : ℚ) + 1 := q_add_le_add_right hk
  rw [zero_add] at h1
  exact lt_of_lt_of_le (by decide : (0 : ℚ) < 1) h1

private lemma q_nat_cast_le {m n : ℕ} (h : m ≤ n) : (m : ℚ) ≤ (n : ℚ) := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih =>
      have hstep : (k : ℚ) ≤ (k : ℚ) + 1 := by
        have h1 : (0 : ℚ) + (k : ℚ) ≤ 1 + (k : ℚ) :=
          q_add_le_add_right (by decide : (0 : ℚ) ≤ 1)
        have h2 : (0 : ℚ) + (k : ℚ) = (k : ℚ) := by ring
        have h3 : (1 : ℚ) + (k : ℚ) = (k : ℚ) + 1 := by ring
        rw [h2, h3] at h1
        exact h1
      have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by simp [Nat.cast_add]
      rw [hcast]
      exact le_trans ih hstep

private lemma q_nat_quad_nonneg (k i : ℕ) :
    0 ≤ ((k : ℚ) - (i : ℚ)) * ((k : ℚ) - ((i : ℚ) + 1)) := by
  by_cases h : k ≤ i
  · have hki : (k : ℚ) ≤ (i : ℚ) := q_nat_cast_le h
    have h1 : 0 ≤ (i : ℚ) - (k : ℚ) := q_sub_nonneg_of_le hki
    have h2 : 0 ≤ ((i : ℚ) + 1) - (k : ℚ) := by
      have hle : (k : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := q_nat_cast_le (by omega)
      have hcast : ((i + 1 : ℕ) : ℚ) = (i : ℚ) + 1 := by simp [Nat.cast_add]
      rw [hcast] at hle
      exact q_sub_nonneg_of_le hle
    have hprod : 0 ≤ ((i : ℚ) - (k : ℚ)) * (((i : ℚ) + 1) - (k : ℚ)) := Rat.mul_nonneg h1 h2
    have heq : ((i : ℚ) - (k : ℚ)) * (((i : ℚ) + 1) - (k : ℚ)) =
        ((k : ℚ) - (i : ℚ)) * ((k : ℚ) - ((i : ℚ) + 1)) := by ring
    rw [← heq]
    exact hprod
  · have hik : i + 1 ≤ k := by omega
    have hle1 : (i : ℚ) ≤ (k : ℚ) := q_nat_cast_le (by omega)
    have hle2 : ((i : ℚ) + 1) ≤ (k : ℚ) := by
      have h0 : ((i + 1 : ℕ) : ℚ) ≤ (k : ℚ) := q_nat_cast_le hik
      have hcast : ((i + 1 : ℕ) : ℚ) = (i : ℚ) + 1 := by simp [Nat.cast_add]
      rw [← hcast]
      exact h0
    exact Rat.mul_nonneg (q_sub_nonneg_of_le hle1) (q_sub_nonneg_of_le hle2)

private lemma q_nat_quad_eq_zero_iff (k i : ℕ) :
    ((k : ℚ) - (i : ℚ)) * ((k : ℚ) - ((i : ℚ) + 1)) = 0 ↔ k = i ∨ k = i + 1 := by
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      have h1 : (k : ℚ) = (i : ℚ) := sub_eq_zero.mp h
      exact Nat.cast_inj.mp h1
    · right
      have h1 : (k : ℚ) = ((i + 1 : ℕ) : ℚ) := by
        have h2 := sub_eq_zero.mp h
        simpa [Nat.cast_add] using h2
      exact Nat.cast_inj.mp h1
  · rintro (rfl | rfl)
    · left; ring
    · right; simp [Nat.cast_add]

private lemma q_mul_eq_zero_iff_right {d a : ℚ} (hd : d ≠ 0) : d * a = 0 ↔ a = 0 := by
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hd
    · exact h
  · intro h
    exact Or.inr h

/-! ### Part (1a): Exact d = 2 upper bound (at most 4 distinct bitangent lines) -/

private lemma bitangent2_b_ne_zero {V₁ V₂ : ℚ × ℚ → Prop}
    (hV₁ : ∀ p, V₁ p → p.1 < 0) (hV₂ : ∀ q, V₂ q → 0 < q.1)
    {a b c : ℚ} {s₁ s₂ : Bool} (hB : IsBitangent2 V₁ V₂ a b c s₁ s₂) :
    b ≠ 0 := by
  intro hb
  rcases hB with ⟨⟨hne, ⟨p, hpV, hp0⟩, _⟩, ⟨_, ⟨q, hqV, hq0⟩, _⟩⟩
  have ha : a ≠ 0 := by
    rcases hne with ha | hbn
    · exact ha
    · exact absurd hb hbn
  simp only [eval2, hb, zero_mul, add_zero] at hp0 hq0
  have hdiff : a * (q.1 - p.1) = 0 := by
    have : a * (q.1 - p.1) = (a * q.1 - c) - (a * p.1 - c) := by ring
    rw [this, hq0, hp0]
    ring
  have hqp : q.1 - p.1 = 0 := (q_mul_eq_zero_iff_right ha).mp hdiff
  have hpos : 0 < q.1 - p.1 := q_sub_pos_of_lt (lt_trans (hV₁ p hpV) (hV₂ q hqV))
  rw [hqp] at hpos
  exact lt_irrefl 0 hpos

private def effSide (b : ℚ) (s : Bool) : Bool :=
  if 0 < b then s else !s

private lemma eval2_zero_iff_slope {a b c : ℚ} (hb : b ≠ 0) (p : ℚ × ℚ) :
    eval2 a b c p = 0 ↔ p.2 = (-a / b) * p.1 + c / b := by
  have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  unfold eval2
  constructor
  · intro h
    have h1 : b * p.2 = -a * p.1 + c := by
      have : b * p.2 - (-a * p.1 + c) = a * p.1 + b * p.2 - c := by ring
      exact sub_eq_zero.mp (by rw [this]; exact h)
    calc p.2 = (b * b⁻¹) * p.2 := by rw [hinv, one_mul]
      _ = b⁻¹ * (b * p.2) := by ring
      _ = b⁻¹ * (-a * p.1 + c) := by rw [h1]
      _ = (-a / b) * p.1 + c / b := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  · intro h
    rw [h, div_eq_mul_inv, div_eq_mul_inv]
    have heq : a * p.1 + b * (-a * b⁻¹ * p.1 + c * b⁻¹) - c =
        (1 - b * b⁻¹) * (a * p.1 - c) := by ring
    rw [heq, hinv]
    ring

private lemma tangent2_slope_bound {V : ℚ × ℚ → Prop} {a b c : ℚ} {s : Bool}
    (hb : b ≠ 0) (hT : IsTangent2 V a b c s) (p : ℚ × ℚ) (hp : V p) :
    if effSide b s then p.2 ≤ (-a / b) * p.1 + c / b
    else (-a / b) * p.1 + c / b ≤ p.2 := by
  have hside := hT.2.2 p hp
  have hident : eval2 a b c p = b * (p.2 - ((-a / b) * p.1 + c / b)) := by
    have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
    unfold eval2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have heq : b * (p.2 - (-a * b⁻¹ * p.1 + c * b⁻¹)) =
        (b * b⁻¹) * (a * p.1 - c) + b * p.2 := by ring
    rw [heq, hinv]
    ring
  unfold effSide
  by_cases hbp : 0 < b
  · rw [if_pos hbp]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
      rw [hident] at hside
      have hdiff : 0 ≤ p.2 - ((-a / b) * p.1 + c / b) :=
        q_nonneg_of_mul_nonneg_right hbp (by rw [mul_comm]; exact hside)
      exact q_le_of_sub_nonneg hdiff
    · simp only [↓reduceIte] at hside ⊢
      rw [hident] at hside
      have hdiff : p.2 - ((-a / b) * p.1 + c / b) ≤ 0 :=
        q_nonpos_of_mul_nonpos_pos hbp (by rw [mul_comm]; exact hside)
      have hneg : 0 ≤ ((-a / b) * p.1 + c / b) - p.2 := by
        have h1 := q_sub_nonneg_of_le hdiff
        have heq : 0 - (p.2 - ((-a / b) * p.1 + c / b)) = ((-a / b) * p.1 + c / b) - p.2 := by ring
        rw [← heq]
        exact h1
      exact q_le_of_sub_nonneg hneg
  · rw [if_neg hbp]
    have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb
    cases s
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hside ⊢
      rw [hident] at hside
      have hdiff : p.2 - ((-a / b) * p.1 + c / b) ≤ 0 :=
        q_nonpos_of_mul_nonneg_neg hbn (by rw [mul_comm]; exact hside)
      have hneg : 0 ≤ ((-a / b) * p.1 + c / b) - p.2 := by
        have h1 := q_sub_nonneg_of_le hdiff
        have heq : 0 - (p.2 - ((-a / b) * p.1 + c / b)) = ((-a / b) * p.1 + c / b) - p.2 := by ring
        rw [← heq]
        exact h1
      exact q_le_of_sub_nonneg hneg
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hside ⊢
      rw [hident] at hside
      have hnb : 0 < -b := q_neg_pos_of_neg hbn
      have hmul : 0 ≤ (p.2 - ((-a / b) * p.1 + c / b)) * (-b) := by
        have h1 := q_sub_nonneg_of_le hside
        have heq : 0 - b * (p.2 - ((-a / b) * p.1 + c / b)) =
            (p.2 - ((-a / b) * p.1 + c / b)) * (-b) := by ring
        rw [← heq]
        exact h1
      exact q_le_of_sub_nonneg (q_nonneg_of_mul_nonneg_right hnb hmul)

private lemma q_le_zero_of_neg_nonneg {x : ℚ} (h : 0 ≤ -x) : x ≤ 0 := by
  have h1 := q_add_le_add_right (c := x) h
  have h2 : (0 : ℚ) + x = x := by ring
  have h3 : -x + x = 0 := by ring
  rw [h2, h3] at h1
  exact h1

private lemma slope_unique_of_same_effSide {V₁ V₂ : ℚ × ℚ → Prop}
    (hV₁ : ∀ p, V₁ p → p.1 < 0) (hV₂ : ∀ q, V₂ q → 0 < q.1)
    {m k m' k' : ℚ} {e₁ e₂ : Bool}
    (hp1 : ∃ p, V₁ p ∧ p.2 = m * p.1 + k)
    (hq1 : ∃ q, V₂ q ∧ q.2 = m * q.1 + k)
    (hB1_1 : ∀ p, V₁ p → if e₁ then p.2 ≤ m * p.1 + k else m * p.1 + k ≤ p.2)
    (hB1_2 : ∀ q, V₂ q → if e₂ then q.2 ≤ m * q.1 + k else m * q.1 + k ≤ q.2)
    (hp2 : ∃ p, V₁ p ∧ p.2 = m' * p.1 + k')
    (hq2 : ∃ q, V₂ q ∧ q.2 = m' * q.1 + k')
    (hB2_1 : ∀ p, V₁ p → if e₁ then p.2 ≤ m' * p.1 + k' else m' * p.1 + k' ≤ p.2)
    (hB2_2 : ∀ q, V₂ q → if e₂ then q.2 ≤ m' * q.1 + k' else m' * q.1 + k' ≤ q.2) :
    m = m' ∧ k = k' := by
  rcases hp1 with ⟨p₁, hp₁V, hp₁eq⟩
  rcases hq1 with ⟨q₁, hq₁V, hq₁eq⟩
  rcases hp2 with ⟨p₂, hp₂V, hp₂eq⟩
  rcases hq2 with ⟨q₂, hq₂V, hq₂eq⟩
  have hx1 : p₁.1 < 0 := hV₁ p₁ hp₁V
  have hy1 : 0 < q₁.1 := hV₂ q₁ hq₁V
  have hx2 : p₂.1 < 0 := hV₁ p₂ hp₂V
  have hy2 : 0 < q₂.1 := hV₂ q₂ hq₂V
  cases e₁ <;> cases e₂
  · -- (false, false): both above
    have hL1p : 0 ≤ -((m' - m) * p₁.1 + (k' - k)) := by
      have h := hB2_1 p₁ hp₁V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hp₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * p₁.1 + k - (m' * p₁.1 + k') = -((m' - m) * p₁.1 + (k' - k)) := by ring
      rw [← heq]; exact h0
    have hL1q : 0 ≤ -((m' - m) * q₁.1 + (k' - k)) := by
      have h := hB2_2 q₁ hq₁V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hq₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * q₁.1 + k - (m' * q₁.1 + k') = -((m' - m) * q₁.1 + (k' - k)) := by ring
      rw [← heq]; exact h0
    have hL2p : 0 ≤ (m' - m) * p₂.1 + (k' - k) := by
      have h := hB1_1 p₂ hp₂V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hp₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * p₂.1 + k' - (m * p₂.1 + k) = (m' - m) * p₂.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hL2q : 0 ≤ (m' - m) * q₂.1 + (k' - k) := by
      have h := hB1_2 q₂ hq₂V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hq₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * q₂.1 + k' - (m * q₂.1 + k) = (m' - m) * q₂.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hk_le : k' - k ≤ 0 := by
      have hsum : 0 ≤ q₁.1 * (-((m' - m) * p₁.1 + (k' - k))) +
          (-p₁.1) * (-((m' - m) * q₁.1 + (k' - k))) :=
        q_add_nonneg (Rat.mul_nonneg (le_of_lt hy1) hL1p)
          (Rat.mul_nonneg (le_of_lt (q_neg_pos_of_neg hx1)) hL1q)
      have heq : q₁.1 * (-((m' - m) * p₁.1 + (k' - k))) +
          (-p₁.1) * (-((m' - m) * q₁.1 + (k' - k))) = (-(k' - k)) * (q₁.1 - p₁.1) := by ring
      rw [heq] at hsum
      exact q_le_zero_of_neg_nonneg (q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx1 hy1)) hsum)
    have hk_ge : 0 ≤ k' - k := by
      have hsum : 0 ≤ q₂.1 * ((m' - m) * p₂.1 + (k' - k)) +
          (-p₂.1) * ((m' - m) * q₂.1 + (k' - k)) :=
        q_add_nonneg (Rat.mul_nonneg (le_of_lt hy2) hL2p)
          (Rat.mul_nonneg (le_of_lt (q_neg_pos_of_neg hx2)) hL2q)
      have heq : q₂.1 * ((m' - m) * p₂.1 + (k' - k)) +
          (-p₂.1) * ((m' - m) * q₂.1 + (k' - k)) = (k' - k) * (q₂.1 - p₂.1) := by ring
      rw [heq] at hsum
      exact q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx2 hy2)) hsum
    have hk0 : k' - k = 0 := le_antisymm hk_le hk_ge
    have hk : k = k' := (sub_eq_zero.mp hk0).symm
    rw [hk0, add_zero] at hL2p hL2q
    have hm_le : m' - m ≤ 0 := q_nonpos_of_mul_nonneg_neg hx2 hL2p
    have hm_ge : 0 ≤ m' - m := q_nonneg_of_mul_nonneg_right hy2 hL2q
    exact ⟨(sub_eq_zero.mp (le_antisymm hm_le hm_ge)).symm, hk⟩
  · -- (false, true): V₁ above, V₂ below
    have hL1p : (m' - m) * p₁.1 + (k' - k) ≤ 0 := by
      have h := hB2_1 p₁ hp₁V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hp₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * p₁.1 + k - (m' * p₁.1 + k') = -((m' - m) * p₁.1 + (k' - k)) := by ring
      rw [heq] at h0
      exact q_le_zero_of_neg_nonneg h0
    have hL1q : 0 ≤ (m' - m) * q₁.1 + (k' - k) := by
      have h := hB2_2 q₁ hq₁V; simp only [↓reduceIte] at h
      rw [hq₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * q₁.1 + k' - (m * q₁.1 + k) = (m' - m) * q₁.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hL2p : 0 ≤ (m' - m) * p₂.1 + (k' - k) := by
      have h := hB1_1 p₂ hp₂V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hp₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * p₂.1 + k' - (m * p₂.1 + k) = (m' - m) * p₂.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hL2q : (m' - m) * q₂.1 + (k' - k) ≤ 0 := by
      have h := hB1_2 q₂ hq₂V; simp only [↓reduceIte] at h
      rw [hq₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * q₂.1 + k - (m' * q₂.1 + k') = -((m' - m) * q₂.1 + (k' - k)) := by ring
      rw [heq] at h0
      exact q_le_zero_of_neg_nonneg h0
    have hm_ge : 0 ≤ m' - m := by
      have hdiff := q_sub_nonneg_of_le (le_trans hL1p hL1q)
      have heq : ((m' - m) * q₁.1 + (k' - k)) - ((m' - m) * p₁.1 + (k' - k)) =
          (m' - m) * (q₁.1 - p₁.1) := by ring
      rw [heq] at hdiff
      exact q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx1 hy1)) hdiff
    have hm_le : m' - m ≤ 0 := by
      have hdiff := q_sub_nonneg_of_le (le_trans hL2q hL2p)
      have heq : ((m' - m) * p₂.1 + (k' - k)) - ((m' - m) * q₂.1 + (k' - k)) =
          (-(m' - m)) * (q₂.1 - p₂.1) := by ring
      rw [heq] at hdiff
      exact q_le_zero_of_neg_nonneg (q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx2 hy2)) hdiff)
    have hm0 : m' - m = 0 := le_antisymm hm_le hm_ge
    rw [hm0, zero_mul, zero_add] at hL1p hL1q
    exact ⟨(sub_eq_zero.mp hm0).symm, (sub_eq_zero.mp (le_antisymm hL1p hL1q)).symm⟩
  · -- (true, false): V₁ below, V₂ above
    have hL1p : 0 ≤ (m' - m) * p₁.1 + (k' - k) := by
      have h := hB2_1 p₁ hp₁V; simp only [↓reduceIte] at h
      rw [hp₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * p₁.1 + k' - (m * p₁.1 + k) = (m' - m) * p₁.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hL1q : (m' - m) * q₁.1 + (k' - k) ≤ 0 := by
      have h := hB2_2 q₁ hq₁V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hq₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * q₁.1 + k - (m' * q₁.1 + k') = -((m' - m) * q₁.1 + (k' - k)) := by ring
      rw [heq] at h0
      exact q_le_zero_of_neg_nonneg h0
    have hL2p : (m' - m) * p₂.1 + (k' - k) ≤ 0 := by
      have h := hB1_1 p₂ hp₂V; simp only [↓reduceIte] at h
      rw [hp₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * p₂.1 + k - (m' * p₂.1 + k') = -((m' - m) * p₂.1 + (k' - k)) := by ring
      rw [heq] at h0
      exact q_le_zero_of_neg_nonneg h0
    have hL2q : 0 ≤ (m' - m) * q₂.1 + (k' - k) := by
      have h := hB1_2 q₂ hq₂V; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hq₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * q₂.1 + k' - (m * q₂.1 + k) = (m' - m) * q₂.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hm_le : m' - m ≤ 0 := by
      have hdiff := q_sub_nonneg_of_le (le_trans hL1q hL1p)
      have heq : ((m' - m) * p₁.1 + (k' - k)) - ((m' - m) * q₁.1 + (k' - k)) =
          (-(m' - m)) * (q₁.1 - p₁.1) := by ring
      rw [heq] at hdiff
      exact q_le_zero_of_neg_nonneg (q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx1 hy1)) hdiff)
    have hm_ge : 0 ≤ m' - m := by
      have hdiff := q_sub_nonneg_of_le (le_trans hL2p hL2q)
      have heq : ((m' - m) * q₂.1 + (k' - k)) - ((m' - m) * p₂.1 + (k' - k)) =
          (m' - m) * (q₂.1 - p₂.1) := by ring
      rw [heq] at hdiff
      exact q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx2 hy2)) hdiff
    have hm0 : m' - m = 0 := le_antisymm hm_le hm_ge
    rw [hm0, zero_mul, zero_add] at hL1p hL1q
    exact ⟨(sub_eq_zero.mp hm0).symm, (sub_eq_zero.mp (le_antisymm hL1q hL1p)).symm⟩
  · -- (true, true): both below
    have hL1p : 0 ≤ (m' - m) * p₁.1 + (k' - k) := by
      have h := hB2_1 p₁ hp₁V; simp only [↓reduceIte] at h
      rw [hp₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * p₁.1 + k' - (m * p₁.1 + k) = (m' - m) * p₁.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hL1q : 0 ≤ (m' - m) * q₁.1 + (k' - k) := by
      have h := hB2_2 q₁ hq₁V; simp only [↓reduceIte] at h
      rw [hq₁eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m' * q₁.1 + k' - (m * q₁.1 + k) = (m' - m) * q₁.1 + (k' - k) := by ring
      rw [← heq]; exact h0
    have hL2p : 0 ≤ -((m' - m) * p₂.1 + (k' - k)) := by
      have h := hB1_1 p₂ hp₂V; simp only [↓reduceIte] at h
      rw [hp₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * p₂.1 + k - (m' * p₂.1 + k') = -((m' - m) * p₂.1 + (k' - k)) := by ring
      rw [← heq]; exact h0
    have hL2q : 0 ≤ -((m' - m) * q₂.1 + (k' - k)) := by
      have h := hB1_2 q₂ hq₂V; simp only [↓reduceIte] at h
      rw [hq₂eq] at h
      have h0 := q_sub_nonneg_of_le h
      have heq : m * q₂.1 + k - (m' * q₂.1 + k') = -((m' - m) * q₂.1 + (k' - k)) := by ring
      rw [← heq]; exact h0
    have hk_ge : 0 ≤ k' - k := by
      have hsum : 0 ≤ q₁.1 * ((m' - m) * p₁.1 + (k' - k)) +
          (-p₁.1) * ((m' - m) * q₁.1 + (k' - k)) :=
        q_add_nonneg (Rat.mul_nonneg (le_of_lt hy1) hL1p)
          (Rat.mul_nonneg (le_of_lt (q_neg_pos_of_neg hx1)) hL1q)
      have heq : q₁.1 * ((m' - m) * p₁.1 + (k' - k)) +
          (-p₁.1) * ((m' - m) * q₁.1 + (k' - k)) = (k' - k) * (q₁.1 - p₁.1) := by ring
      rw [heq] at hsum
      exact q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx1 hy1)) hsum
    have hk_le : k' - k ≤ 0 := by
      have hsum : 0 ≤ q₂.1 * (-((m' - m) * p₂.1 + (k' - k))) +
          (-p₂.1) * (-((m' - m) * q₂.1 + (k' - k))) :=
        q_add_nonneg (Rat.mul_nonneg (le_of_lt hy2) hL2p)
          (Rat.mul_nonneg (le_of_lt (q_neg_pos_of_neg hx2)) hL2q)
      have heq : q₂.1 * (-((m' - m) * p₂.1 + (k' - k))) +
          (-p₂.1) * (-((m' - m) * q₂.1 + (k' - k))) = (-(k' - k)) * (q₂.1 - p₂.1) := by ring
      rw [heq] at hsum
      exact q_le_zero_of_neg_nonneg (q_nonneg_of_mul_nonneg_right (q_sub_pos_of_lt (lt_trans hx2 hy2)) hsum)
    have hk0 : k' - k = 0 := le_antisymm hk_le hk_ge
    have hk : k = k' := (sub_eq_zero.mp hk0).symm
    rw [hk0, add_zero] at hL1p hL1q
    have hm_le : m' - m ≤ 0 := q_nonpos_of_mul_nonneg_neg hx1 hL1p
    have hm_ge : 0 ≤ m' - m := q_nonneg_of_mul_nonneg_right hy1 hL1q
    exact ⟨(sub_eq_zero.mp (le_antisymm hm_le hm_ge)).symm, hk⟩

private lemma pigeonhole_fin5_bool2 (f : Fin 5 → Bool × Bool) :
    ∃ i j : Fin 5, i ≠ j ∧ f i = f j := by
  by_cases h01 : f 0 = f 1; · exact ⟨0, 1, by decide, h01⟩
  by_cases h02 : f 0 = f 2; · exact ⟨0, 2, by decide, h02⟩
  by_cases h03 : f 0 = f 3; · exact ⟨0, 3, by decide, h03⟩
  by_cases h04 : f 0 = f 4; · exact ⟨0, 4, by decide, h04⟩
  by_cases h12 : f 1 = f 2; · exact ⟨1, 2, by decide, h12⟩
  by_cases h13 : f 1 = f 3; · exact ⟨1, 3, by decide, h13⟩
  by_cases h14 : f 1 = f 4; · exact ⟨1, 4, by decide, h14⟩
  by_cases h23 : f 2 = f 3; · exact ⟨2, 3, by decide, h23⟩
  by_cases h24 : f 2 = f 4; · exact ⟨2, 4, by decide, h24⟩
  by_cases h34 : f 3 = f 4; · exact ⟨3, 4, by decide, h34⟩
  exfalso
  revert h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  rcases f 0 with ⟨a0, b0⟩; rcases f 1 with ⟨a1, b1⟩; rcases f 2 with ⟨a2, b2⟩
  rcases f 3 with ⟨a3, b3⟩; rcases f 4 with ⟨a4, b4⟩
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;>
  cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;>
  cases a4 <;> cases b4 <;> decide

private lemma part1a :
    ∀ (V₁ V₂ : ℚ × ℚ → Prop),
      (∀ p, V₁ p → p.1 < 0) →
      (∀ q, V₂ q → 0 < q.1) →
      ∀ (L : Fin 5 → ℚ × ℚ × ℚ) (S : Fin 5 → Bool × Bool),
        (∀ idx, IsBitangent2 V₁ V₂ (L idx).1 (L idx).2.1 (L idx).2.2 (S idx).1 (S idx).2) →
        ∃ i j : Fin 5, i ≠ j ∧
          ∀ p : ℚ × ℚ,
            eval2 (L i).1 (L i).2.1 (L i).2.2 p = 0 ↔
            eval2 (L j).1 (L j).2.1 (L j).2.2 p = 0 := by
  intro V₁ V₂ hV₁ hV₂ L S hL
  let sig : Fin 5 → Bool × Bool :=
    fun idx => (effSide (L idx).2.1 (S idx).1, effSide (L idx).2.1 (S idx).2)
  rcases pigeonhole_fin5_bool2 sig with ⟨i, j, hij, hsig⟩
  refine ⟨i, j, hij, ?_⟩
  have hbi : (L i).2.1 ≠ 0 := bitangent2_b_ne_zero hV₁ hV₂ (hL i)
  have hbj : (L j).2.1 ≠ 0 := bitangent2_b_ne_zero hV₁ hV₂ (hL j)
  have hsig1 : effSide (L i).2.1 (S i).1 = effSide (L j).2.1 (S j).1 := congrArg Prod.fst hsig
  have hsig2 : effSide (L i).2.1 (S i).2 = effSide (L j).2.1 (S j).2 := congrArg Prod.snd hsig
  have hmk : -(L i).1 / (L i).2.1 = -(L j).1 / (L j).2.1 ∧
      (L i).2.2 / (L i).2.1 = (L j).2.2 / (L j).2.1 := by
    apply slope_unique_of_same_effSide hV₁ hV₂
      (e₁ := effSide (L i).2.1 (S i).1) (e₂ := effSide (L i).2.1 (S i).2)
    · rcases (hL i).1.2.1 with ⟨p, hpV, hp0⟩
      exact ⟨p, hpV, (eval2_zero_iff_slope hbi p).mp hp0⟩
    · rcases (hL i).2.2.1 with ⟨q, hqV, hq0⟩
      exact ⟨q, hqV, (eval2_zero_iff_slope hbi q).mp hq0⟩
    · exact fun p hp => tangent2_slope_bound hbi (hL i).1 p hp
    · exact fun q hq => tangent2_slope_bound hbi (hL i).2 q hq
    · rcases (hL j).1.2.1 with ⟨p, hpV, hp0⟩
      exact ⟨p, hpV, (eval2_zero_iff_slope hbj p).mp hp0⟩
    · rcases (hL j).2.2.1 with ⟨q, hqV, hq0⟩
      exact ⟨q, hqV, (eval2_zero_iff_slope hbj q).mp hq0⟩
    · intro p hp
      rw [hsig1]
      exact tangent2_slope_bound hbj (hL j).1 p hp
    · intro q hq
      rw [hsig2]
      exact tangent2_slope_bound hbj (hL j).2 q hq
  intro p
  rw [eval2_zero_iff_slope hbi p, eval2_zero_iff_slope hbj p, hmk.1, hmk.2]

/-! ### Part (1b): Tight d = 2 lower bound (two disjoint squares) -/

private lemma q_le_of_eq {a b : ℚ} (h : a = b) (hb : b ≤ 0) : a ≤ 0 := h ▸ hb
private lemma q_ge_of_eq {a b : ℚ} (h : a = b) (hb : 0 ≤ b) : 0 ≤ a := h ▸ hb
private lemma not_iff_of_zero_ne {a b : ℚ} (ha : a = 0) (hb : b ≠ 0) : ¬ (a = 0 ↔ b = 0) :=
  fun h => hb (h.mp ha)
private lemma not_iff_of_ne_zero {a b : ℚ} (ha : a ≠ 0) (hb : b = 0) : ¬ (a = 0 ↔ b = 0) :=
  fun h => ha (h.mpr hb)
private lemma q_ne_zero_of_eq {a b : ℚ} (h : a = b) (hb : b ≠ 0) : a ≠ 0 := h ▸ hb

private lemma part1b :
    (∀ p, leftSquare p → p.1 < 0) ∧
    (∀ q, rightSquare q → 0 < q.1) ∧
    (∀ idx : Fin 4,
      IsBitangent2 leftSquare rightSquare
        (squareBitangent idx).1 (squareBitangent idx).2.1 (squareBitangent idx).2.2
        (squareBitangentSide idx).1 (squareBitangentSide idx).2) ∧
    (∀ i j : Fin 4, i ≠ j →
      ∃ p : ℚ × ℚ, (leftSquare p ∨ rightSquare p) ∧
        ¬ (eval2 (squareBitangent i).1 (squareBitangent i).2.1 (squareBitangent i).2.2 p = 0 ↔
           eval2 (squareBitangent j).1 (squareBitangent j).2.1 (squareBitangent j).2.2 p = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl | rfl) <;> decide
  · rintro q (rfl | rfl | rfl | rfl) <;> decide
  · rintro ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ =>
      simp only [squareBitangent, squareBitangentSide]
      refine ⟨⟨Or.inr (by decide), ⟨(-1, 1), Or.inr (Or.inr (Or.inl rfl)), by unfold eval2; ring⟩, ?_⟩,
              ⟨Or.inr (by decide), ⟨(1, 1), Or.inr (Or.inr (Or.inr rfl)), by unfold eval2; ring⟩, ?_⟩⟩
      · rintro p (rfl | rfl | rfl | rfl) <;> simp only [↓reduceIte]
        · exact q_le_of_eq (b := -1) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := -1) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := 0) (by unfold eval2; ring) (by decide)
      · rintro q (rfl | rfl | rfl | rfl) <;> simp only [↓reduceIte]
        · exact q_le_of_eq (b := -1) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := -1) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := 0) (by unfold eval2; ring) (by decide)
    | 1, _ =>
      simp only [squareBitangent, squareBitangentSide]
      refine ⟨⟨Or.inr (by decide), ⟨(-1, 0), Or.inr (Or.inl rfl), by unfold eval2; ring⟩, ?_⟩,
              ⟨Or.inr (by decide), ⟨(1, 0), Or.inl rfl, by unfold eval2; ring⟩, ?_⟩⟩
      · rintro p (rfl | rfl | rfl | rfl) <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact q_ge_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 1) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 1) (by unfold eval2; ring) (by decide)
      · rintro q (rfl | rfl | rfl | rfl) <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact q_ge_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 1) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 1) (by unfold eval2; ring) (by decide)
    | 2, _ =>
      simp only [squareBitangent, squareBitangentSide]
      refine ⟨⟨Or.inr (by decide), ⟨(-1, 0), Or.inr (Or.inl rfl), by unfold eval2; ring⟩, ?_⟩,
              ⟨Or.inr (by decide), ⟨(1, 1), Or.inr (Or.inr (Or.inr rfl)), by unfold eval2; ring⟩, ?_⟩⟩
      · rintro p (rfl | rfl | rfl | rfl) <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact q_ge_of_eq (b := 1) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 2) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 3) (by unfold eval2; ring) (by decide)
      · rintro q (rfl | rfl | rfl | rfl) <;> simp only [↓reduceIte]
        · exact q_le_of_eq (b := -2) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := -3) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := -1) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := 0) (by unfold eval2; ring) (by decide)
    | 3, _ =>
      simp only [squareBitangent, squareBitangentSide]
      refine ⟨⟨Or.inr (by decide), ⟨(-1, 1), Or.inr (Or.inr (Or.inl rfl)), by unfold eval2; ring⟩, ?_⟩,
              ⟨Or.inr (by decide), ⟨(1, 0), Or.inl rfl, by unfold eval2; ring⟩, ?_⟩⟩
      · rintro p (rfl | rfl | rfl | rfl) <;> simp only [↓reduceIte]
        · exact q_le_of_eq (b := -3) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := -2) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_le_of_eq (b := -1) (by unfold eval2; ring) (by decide)
      · rintro q (rfl | rfl | rfl | rfl) <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact q_ge_of_eq (b := 0) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 1) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 3) (by unfold eval2; ring) (by decide)
        · exact q_ge_of_eq (b := 2) (by unfold eval2; ring) (by decide)
    | _ + 4, h => omega
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, hi, j, hj with
    | 0, _, 0, _ => exact absurd rfl hij
    | 0, _, 1, _ =>
      exact ⟨(-1, 1), Or.inl (Or.inr (Or.inr (Or.inl rfl))),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := 1) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 0, _, 2, _ =>
      exact ⟨(-1, 1), Or.inl (Or.inr (Or.inr (Or.inl rfl))),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := 2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 0, _, 3, _ =>
      exact ⟨(1, 1), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := 2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 1, _, 0, _ =>
      exact ⟨(-1, 0), Or.inl (Or.inr (Or.inl rfl)),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := -1) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 1, _, 1, _ => exact absurd rfl hij
    | 1, _, 2, _ =>
      exact ⟨(1, 0), Or.inr (Or.inl rfl),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := -2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 1, _, 3, _ =>
      exact ⟨(-1, 0), Or.inl (Or.inr (Or.inl rfl)),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := -2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 2, _, 0, _ =>
      exact ⟨(-1, 0), Or.inl (Or.inr (Or.inl rfl)),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := -1) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 2, _, 1, _ =>
      exact ⟨(1, 0), Or.inr (Or.inl rfl),
        not_iff_of_ne_zero
          (q_ne_zero_of_eq (b := -2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))
          (by simp only [squareBitangent]; unfold eval2; ring)⟩
    | 2, _, 2, _ => exact absurd rfl hij
    | 2, _, 3, _ =>
      exact ⟨(-1, 0), Or.inl (Or.inr (Or.inl rfl)),
        not_iff_of_zero_ne (by simp only [squareBitangent]; unfold eval2; ring)
          (q_ne_zero_of_eq (b := -2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))⟩
    | 3, _, 0, _ =>
      exact ⟨(1, 1), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        not_iff_of_ne_zero
          (q_ne_zero_of_eq (b := 2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))
          (by simp only [squareBitangent]; unfold eval2; ring)⟩
    | 3, _, 1, _ =>
      exact ⟨(-1, 0), Or.inl (Or.inr (Or.inl rfl)),
        not_iff_of_ne_zero
          (q_ne_zero_of_eq (b := -2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))
          (by simp only [squareBitangent]; unfold eval2; ring)⟩
    | 3, _, 2, _ =>
      exact ⟨(-1, 0), Or.inl (Or.inr (Or.inl rfl)),
        not_iff_of_ne_zero
          (q_ne_zero_of_eq (b := -2) (by simp only [squareBitangent]; unfold eval2; ring) (by decide))
          (by simp only [squareBitangent]; unfold eval2; ring)⟩
    | 3, _, 3, _ => exact absurd rfl hij
    | _ + 4, h, _, _ => omega
    | _, _, _ + 4, h => omega

/-! ### Part (2): General-d Minkowski-difference duality -/

private lemma dot_sub_right :
    ∀ {d : ℕ} (u v w : Fin d → ℚ), dot u (fun i => v i - w i) = dot u v - dot u w
  | 0, _, _, _ => by simp [dot]
  | _ + 1, u, v, w => by
      simp only [dot]
      rw [dot_sub_right (fun i => u i.succ) (fun i => v i.succ) (fun i => w i.succ)]
      ring

private lemma part2 :
    ∀ (d : ℕ) (V₁ V₂ : (Fin d → ℚ) → Prop) (u : Fin d → ℚ),
      (∃ c : ℚ, IsInnerBitangent V₁ V₂ u c) ↔ SupportsMinkowskiDiffAtZero V₁ V₂ u := by
  intro d V₁ V₂ u
  constructor
  · rintro ⟨c, hnz, ⟨v₀, hv₀V, hv₀⟩, hle, ⟨w₀, hw₀V, hw₀⟩, hge⟩
    refine ⟨hnz, ⟨v₀, w₀, hv₀V, hw₀V, ?_⟩, ?_⟩
    · rw [dot_sub_right, hv₀, hw₀]
      ring
    · intro v w hv hw
      rw [dot_sub_right]
      have h := le_trans (hle v hv) (hge w hw)
      have h0 := q_sub_nonneg_of_le h
      have h1 := q_add_le_add_right (c := dot u v - dot u w) h0
      have h2 : (0 : ℚ) + (dot u v - dot u w) = dot u v - dot u w := by ring
      have h3 : dot u w - dot u v + (dot u v - dot u w) = 0 := by ring
      rw [h2, h3] at h1
      exact h1
  · rintro ⟨hnz, ⟨v₀, w₀, hv₀V, hw₀V, h0⟩, hle⟩
    rw [dot_sub_right] at h0
    have hvw : dot u v₀ = dot u w₀ := sub_eq_zero.mp h0
    refine ⟨dot u v₀, hnz, ⟨v₀, hv₀V, rfl⟩, ?_, ⟨w₀, hw₀V, hvw.symm⟩, ?_⟩
    · intro v hv
      have h := hle v w₀ hv hw₀V
      rw [dot_sub_right, ← hvw] at h
      have h1 := q_add_le_add_right (c := dot u v₀) h
      have h2 : dot u v - dot u v₀ + dot u v₀ = dot u v := by ring
      have h3 : (0 : ℚ) + dot u v₀ = dot u v₀ := by ring
      rw [h2, h3] at h1
      exact h1
    · intro w hw
      have h := hle v₀ w hv₀V hw
      rw [dot_sub_right] at h
      have h1 := q_add_le_add_right (c := dot u w) h
      have h2 : dot u v₀ - dot u w + dot u w = dot u v₀ := by ring
      have h3 : (0 : ℚ) + dot u w = dot u w := by ring
      rw [h2, h3] at h1
      exact h1

/-! ### Part (3a): Dimension d = 3 explicit Ω(n) bitangent planes -/

private lemma eval3_plane3_v3 (i k : ℕ) :
    eval3 (plane3 i).1 (plane3 i).2.1 (plane3 i).2.2.1 (plane3 i).2.2.2 (v3 k) =
      ((k : ℚ) - (i : ℚ)) * ((k : ℚ) - ((i : ℚ) + 1)) := by
  simp only [eval3, plane3, v3]
  ring

private lemma eval3_plane3_w3 (i k : ℕ) :
    eval3 (plane3 i).1 (plane3 i).2.1 (plane3 i).2.2.1 (plane3 i).2.2.2 (w3 k) =
      ((k : ℚ) - (i : ℚ)) * ((k : ℚ) - ((i : ℚ) + 1)) := by
  simp only [eval3, plane3, w3]
  ring

private lemma part3a :
    ∀ n : ℕ, 2 ≤ n →
      let V₁ : ℚ × ℚ × ℚ → Prop := fun p => ∃ k : Fin n, p = v3 k.1
      let V₂ : ℚ × ℚ × ℚ → Prop := fun p => ∃ k : Fin n, p = w3 k.1
      (∀ p, V₁ p → p.2.2 = 0) ∧
      (∀ q, V₂ q → q.2.2 = 1) ∧
      (∀ i : Fin (n - 1),
        let H := plane3 i.1
        IsTangent3 V₁ H.1 H.2.1 H.2.2.1 H.2.2.2 false ∧
        IsTangent3 V₂ H.1 H.2.1 H.2.2.1 H.2.2.2 false ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (v3 i.1) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (v3 (i.1 + 1)) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (w3 i.1) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (w3 (i.1 + 1)) = 0 ∧
        v3 i.1 ≠ v3 (i.1 + 1) ∧ w3 i.1 ≠ w3 (i.1 + 1)) ∧
      (∀ i j : Fin (n - 1), i ≠ j →
        ∃ p : ℚ × ℚ × ℚ, V₁ p ∧
          ¬ (eval3 (plane3 i.1).1 (plane3 i.1).2.1 (plane3 i.1).2.2.1 (plane3 i.1).2.2.2 p = 0 ↔
             eval3 (plane3 j.1).1 (plane3 j.1).2.1 (plane3 j.1).2.2.1 (plane3 j.1).2.2.2 p = 0)) := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨k, rfl⟩; rfl
  · rintro q ⟨k, rfl⟩; rfl
  · intro i
    have hi : i.1 < n := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Or.inr (Or.inl (by simp [plane3])), ⟨v3 i.1, ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩, ?_⟩
      · rw [eval3_plane3_v3]; ring
      · rintro p ⟨k, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval3_plane3_v3]
        exact q_nat_quad_nonneg k.1 i.1
    · refine ⟨Or.inr (Or.inl (by simp [plane3])), ⟨w3 i.1, ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩, ?_⟩
      · rw [eval3_plane3_w3]; ring
      · rintro q ⟨k, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval3_plane3_w3]
        exact q_nat_quad_nonneg k.1 i.1
    · rw [eval3_plane3_v3]; ring
    · rw [eval3_plane3_v3]; simp [Nat.cast_add]
    · rw [eval3_plane3_w3]; ring
    · rw [eval3_plane3_w3]; simp [Nat.cast_add]
    · intro h
      have h1 : ((i.1 : ℚ) + 1) = (((i.1 + 1 : ℕ) : ℚ) + 1) := congrArg Prod.fst h
      have h3 : i.1 = i.1 + 1 := Nat.cast_inj.mp (add_right_cancel h1)
      omega
    · intro h
      have h1 : ((i.1 : ℚ) + 1) = (((i.1 + 1 : ℕ) : ℚ) + 1) := congrArg Prod.fst h
      have h3 : i.1 = i.1 + 1 := Nat.cast_inj.mp (add_right_cancel h1)
      omega
  · intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨v3 i.1, ⟨⟨i.1, by omega⟩, rfl⟩, ?_⟩
      rw [eval3_plane3_v3, eval3_plane3_v3, q_nat_quad_eq_zero_iff, q_nat_quad_eq_zero_iff]
      intro hiff
      rcases hiff.mp (Or.inl rfl) with h1 | h2 <;> omega
    · refine ⟨v3 j.1, ⟨⟨j.1, by omega⟩, rfl⟩, ?_⟩
      rw [eval3_plane3_v3, eval3_plane3_v3, q_nat_quad_eq_zero_iff, q_nat_quad_eq_zero_iff]
      intro hiff
      rcases hiff.mpr (Or.inl rfl) with h1 | h2 <;> omega

/-! ### Part (3b) & (3c): d = 3 pencil-tangency bound and pigeonhole -/

private lemma pigeonhole_fin3_bool (f : Fin 3 → Bool) :
    ∃ i j : Fin 3, i ≠ j ∧ f i = f j := by
  by_cases h01 : f 0 = f 1; · exact ⟨0, 1, by decide, h01⟩
  by_cases h02 : f 0 = f 2; · exact ⟨0, 2, by decide, h02⟩
  by_cases h12 : f 1 = f 2; · exact ⟨1, 2, by decide, h12⟩
  exfalso
  revert h01 h02 h12
  cases f 0 <;> cases f 1 <;> cases f 2 <;> decide

private lemma part3b :
    ∀ (W : ℚ × ℚ × ℚ → Prop),
      (∀ p, W p → 0 < p.1) →
      ∀ (P : Fin 3 → ℚ × ℚ) (S : Fin 3 → Bool),
        (∀ idx, IsTangent3 W (P idx).1 (P idx).2 0 0 (S idx)) →
        ∃ i j : Fin 3, i ≠ j ∧
          ∀ p : ℚ × ℚ × ℚ,
            eval3 (P i).1 (P i).2 0 0 p = 0 ↔ eval3 (P j).1 (P j).2 0 0 p = 0 := by
  intro W hW P S hP
  have hb_ne : ∀ idx : Fin 3, (P idx).2 ≠ 0 := by
    intro idx hb
    rcases hP idx with ⟨hne, ⟨p, hpW, hp0⟩, _⟩
    have ha : (P idx).1 ≠ 0 := by
      rcases hne with ha | hbn | hc
      · exact ha
      · exact absurd hb hbn
      · exact absurd rfl hc
    simp only [eval3, hb, zero_mul, add_zero, sub_zero] at hp0
    rcases mul_eq_zero.mp hp0 with h1 | h2
    · exact ha h1
    · exact ne_of_gt (hW p hpW) h2
  let sig : Fin 3 → Bool := fun idx => effSide (P idx).2 (S idx)
  rcases pigeonhole_fin3_bool sig with ⟨i, j, hij, hsig⟩
  refine ⟨i, j, hij, ?_⟩
  have hbi := hb_ne i
  have hbj := hb_ne j
  have hslope_bound : ∀ idx : Fin 3, ∀ p, W p →
      if sig idx then p.2.1 ≤ (-(P idx).1 / (P idx).2) * p.1
      else (-(P idx).1 / (P idx).2) * p.1 ≤ p.2.1 := by
    intro idx p hpW
    have hT : IsTangent2 (fun q => ∃ z, W (q.1, q.2, z)) (P idx).1 (P idx).2 0 (S idx) := by
      rcases hP idx with ⟨hne, ⟨q, hqW, hq0⟩, hside⟩
      refine ⟨?_, ⟨(q.1, q.2.1), ⟨q.2.2, hqW⟩, ?_⟩, ?_⟩
      · rcases hne with ha | hb | hc
        · exact Or.inl ha
        · exact Or.inr hb
        · exact absurd rfl hc
      · simpa [eval2, eval3] using hq0
      · rintro r ⟨z, hrW⟩
        simpa [eval2, eval3] using hside (r.1, r.2, z) hrW
    have hb := tangent2_slope_bound (hb_ne idx) hT (p.1, p.2.1) ⟨p.2.2, hpW⟩
    simpa [sig, zero_div, add_zero] using hb
  rcases (hP i).2.1 with ⟨pi, hpiW, hpi0⟩
  rcases (hP j).2.1 with ⟨pj, hpjW, hpj0⟩
  have hpi_eq : pi.2.1 = (-(P i).1 / (P i).2) * pi.1 := by
    have h0 : eval2 (P i).1 (P i).2 0 (pi.1, pi.2.1) = 0 := by simpa [eval2, eval3] using hpi0
    have h1 := (eval2_zero_iff_slope hbi (pi.1, pi.2.1)).mp h0
    simpa [zero_div, add_zero] using h1
  have hpj_eq : pj.2.1 = (-(P j).1 / (P j).2) * pj.1 := by
    have h0 : eval2 (P j).1 (P j).2 0 (pj.1, pj.2.1) = 0 := by simpa [eval2, eval3] using hpj0
    have h1 := (eval2_zero_iff_slope hbj (pj.1, pj.2.1)).mp h0
    simpa [zero_div, add_zero] using h1
  have hmi_mj : -(P i).1 / (P i).2 = -(P j).1 / (P j).2 := by
    have h1 := hslope_bound j pi hpiW
    have h2 := hslope_bound i pj hpjW
    rw [← hsig] at h1
    cases hs : sig i
    · rw [hs] at h1 h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      rw [hpi_eq] at h1; rw [hpj_eq] at h2
      have hge : 0 ≤ (-(P i).1 / (P i).2 - -(P j).1 / (P j).2) * pi.1 := by
        have h0 := q_sub_nonneg_of_le h1
        have heq : (-(P i).1 / (P i).2) * pi.1 - (-(P j).1 / (P j).2) * pi.1 =
            (-(P i).1 / (P i).2 - -(P j).1 / (P j).2) * pi.1 := by ring
        rw [← heq]; exact h0
      have hle : 0 ≤ (-(P j).1 / (P j).2 - -(P i).1 / (P i).2) * pj.1 := by
        have h0 := q_sub_nonneg_of_le h2
        have heq : (-(P j).1 / (P j).2) * pj.1 - (-(P i).1 / (P i).2) * pj.1 =
            (-(P j).1 / (P j).2 - -(P i).1 / (P i).2) * pj.1 := by ring
        rw [← heq]; exact h0
      exact le_antisymm
        (q_le_of_sub_nonneg (q_nonneg_of_mul_nonneg_right (hW pj hpjW) hle))
        (q_le_of_sub_nonneg (q_nonneg_of_mul_nonneg_right (hW pi hpiW) hge))
    · rw [hs] at h1 h2
      simp only [↓reduceIte] at h1 h2
      rw [hpi_eq] at h1; rw [hpj_eq] at h2
      have hle : 0 ≤ (-(P j).1 / (P j).2 - -(P i).1 / (P i).2) * pi.1 := by
        have h0 := q_sub_nonneg_of_le h1
        have heq : (-(P j).1 / (P j).2) * pi.1 - (-(P i).1 / (P i).2) * pi.1 =
            (-(P j).1 / (P j).2 - -(P i).1 / (P i).2) * pi.1 := by ring
        rw [← heq]; exact h0
      have hge : 0 ≤ (-(P i).1 / (P i).2 - -(P j).1 / (P j).2) * pj.1 := by
        have h0 := q_sub_nonneg_of_le h2
        have heq : (-(P i).1 / (P i).2) * pj.1 - (-(P j).1 / (P j).2) * pj.1 =
            (-(P i).1 / (P i).2 - -(P j).1 / (P j).2) * pj.1 := by ring
        rw [← heq]; exact h0
      exact le_antisymm
        (q_le_of_sub_nonneg (q_nonneg_of_mul_nonneg_right (hW pi hpiW) hle))
        (q_le_of_sub_nonneg (q_nonneg_of_mul_nonneg_right (hW pj hpjW) hge))
  intro p
  have hi_iff : eval3 (P i).1 (P i).2 0 0 p = 0 ↔ p.2.1 = (-(P i).1 / (P i).2) * p.1 := by
    have h := eval2_zero_iff_slope (a := (P i).1) (c := 0) hbi (p.1, p.2.1)
    simpa [eval2, eval3, zero_div, add_zero] using h
  have hj_iff : eval3 (P j).1 (P j).2 0 0 p = 0 ↔ p.2.1 = (-(P j).1 / (P j).2) * p.1 := by
    have h := eval2_zero_iff_slope (a := (P j).1) (c := 0) hbj (p.1, p.2.1)
    simpa [eval2, eval3, zero_div, add_zero] using h
  rw [hi_iff, hj_iff, hmi_mj]

private lemma part3c :
    ∀ (V₁ V₂ : ℚ × ℚ × ℚ → Prop) (p₁ p₂ p₃ : ℚ × ℚ × ℚ),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      (V₁ p₁ ∨ V₂ p₁) → (V₁ p₂ ∨ V₂ p₂) → (V₁ p₃ ∨ V₂ p₃) →
      (∃ x y, x ≠ y ∧ V₁ x ∧ V₁ y ∧ (x = p₁ ∨ x = p₂ ∨ x = p₃) ∧ (y = p₁ ∨ y = p₂ ∨ y = p₃)) ∨
      (∃ x y, x ≠ y ∧ V₂ x ∧ V₂ y ∧ (x = p₁ ∨ x = p₂ ∨ x = p₃) ∧ (y = p₁ ∨ y = p₂ ∨ y = p₃)) := by
  intro V₁ V₂ p₁ p₂ p₃ h12 h13 h23 hp1 hp2 hp3
  rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> rcases hp3 with h3 | h3
  · exact Or.inl ⟨p₁, p₂, h12, h1, h2, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨p₁, p₂, h12, h1, h2, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨p₁, p₃, h13, h1, h3, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact Or.inr ⟨p₂, p₃, h23, h2, h3, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · exact Or.inl ⟨p₂, p₃, h23, h2, h3, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · exact Or.inr ⟨p₁, p₃, h13, h1, h3, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact Or.inr ⟨p₁, p₂, h12, h1, h2, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨p₁, p₂, h12, h1, h2, Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-! ### Part (4): Dimension d = 4 explicit Ω(n²) bitangent hyperplanes -/

private lemma eval4_hyper4_v4 (i j k : ℕ) :
    eval4 (hyper4 i j).1.1 (hyper4 i j).1.2
          (hyper4 i j).2.1.1 (hyper4 i j).2.1.2 (hyper4 i j).2.2 (v4 k) =
      (((j : ℚ) + 1) * ((j : ℚ) + 2)) *
        (((k : ℚ) - (i : ℚ)) * ((k : ℚ) - ((i : ℚ) + 1))) := by
  simp only [eval4, hyper4, v4]
  ring

private lemma eval4_hyper4_w4 (i j m : ℕ) :
    eval4 (hyper4 i j).1.1 (hyper4 i j).1.2
          (hyper4 i j).2.1.1 (hyper4 i j).2.1.2 (hyper4 i j).2.2 (w4 m) =
      (((i : ℚ) + 1) * ((i : ℚ) + 2)) *
        (((m : ℚ) - (j : ℚ)) * ((m : ℚ) - ((j : ℚ) + 1))) := by
  simp only [eval4, hyper4, w4]
  ring

private lemma q_denom_pos (r : ℕ) : (0 : ℚ) < ((r : ℚ) + 1) * ((r : ℚ) + 2) := by
  have h1 : (0 : ℚ) < (r : ℚ) + 1 := q_nat_add_one_pos r
  have h2 : (0 : ℚ) < (r : ℚ) + 2 := by
    have hstep : (0 : ℚ) + 1 < ((r : ℚ) + 1) + 1 := q_add_lt_add_right h1
    have hzero : (0 : ℚ) + 1 = 1 := by ring
    have heq : ((r : ℚ) + 1) + 1 = (r : ℚ) + 2 := by ring
    rw [hzero, heq] at hstep
    exact lt_trans (by decide : (0 : ℚ) < 1) hstep
  exact Rat.mul_pos h1 h2

private lemma part4 :
    ∀ n : ℕ, 2 ≤ n →
      let V₁ : (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun p => ∃ k : Fin n, p = v4 k.1
      let V₂ : (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun p => ∃ m : Fin n, p = w4 m.1
      (∀ p, V₁ p → 1 ≤ p.1.1) ∧
      (∀ q, V₂ q → q.1.1 = 0) ∧
      (∀ i j : Fin (n - 1),
        let H := hyper4 i.1 j.1
        IsTangent4 V₁ H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 false ∧
        IsTangent4 V₂ H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 false ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (v4 i.1) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (v4 (i.1 + 1)) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (w4 j.1) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (w4 (j.1 + 1)) = 0 ∧
        v4 i.1 ≠ v4 (i.1 + 1) ∧ w4 j.1 ≠ w4 (j.1 + 1)) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n - 1), (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
        ∃ p : (ℚ × ℚ) × (ℚ × ℚ), (V₁ p ∨ V₂ p) ∧
          ¬ (eval4 (hyper4 i₁.1 j₁.1).1.1 (hyper4 i₁.1 j₁.1).1.2
                   (hyper4 i₁.1 j₁.1).2.1.1 (hyper4 i₁.1 j₁.1).2.1.2 (hyper4 i₁.1 j₁.1).2.2 p = 0 ↔
             eval4 (hyper4 i₂.1 j₂.1).1.1 (hyper4 i₂.1 j₂.1).1.2
                   (hyper4 i₂.1 j₂.1).2.1.1 (hyper4 i₂.1 j₂.1).2.1.2 (hyper4 i₂.1 j₂.1).2.2 p = 0)) := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨k, rfl⟩
    simp only [v4]
    have hk : (0 : ℚ) ≤ (k.1 : ℚ) := Rat.natCast_nonneg
    have h1 : (0 : ℚ) + 1 ≤ (k.1 : ℚ) + 1 := q_add_le_add_right hk
    rw [zero_add] at h1
    exact h1
  · rintro q ⟨m, rfl⟩; rfl
  · intro i j
    have hi : i.1 < n := by omega
    have hj : j.1 < n := by omega
    have hDj : ((j.1 : ℚ) + 1) * ((j.1 : ℚ) + 2) ≠ 0 := ne_of_gt (q_denom_pos j.1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Or.inr (Or.inl hDj), ⟨v4 i.1, ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩, ?_⟩
      · rw [eval4_hyper4_v4]; ring
      · rintro p ⟨k, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval4_hyper4_v4]
        exact Rat.mul_nonneg (le_of_lt (q_denom_pos j.1)) (q_nat_quad_nonneg k.1 i.1)
    · refine ⟨Or.inr (Or.inl hDj), ⟨w4 j.1, ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩, ?_⟩
      · rw [eval4_hyper4_w4]; ring
      · rintro q ⟨m, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval4_hyper4_w4]
        exact Rat.mul_nonneg (le_of_lt (q_denom_pos i.1)) (q_nat_quad_nonneg m.1 j.1)
    · rw [eval4_hyper4_v4]; ring
    · rw [eval4_hyper4_v4]; simp [Nat.cast_add]
    · rw [eval4_hyper4_w4]; ring
    · rw [eval4_hyper4_w4]; simp [Nat.cast_add]
    · intro h
      have h1 : ((i.1 : ℚ) + 1) = (((i.1 + 1 : ℕ) : ℚ) + 1) :=
        congrArg (fun p => p.1.1) h
      have h3 : i.1 = i.1 + 1 := Nat.cast_inj.mp (add_right_cancel h1)
      omega
    · intro h
      have h1 : ((j.1 : ℚ) + 1) = (((j.1 + 1 : ℕ) : ℚ) + 1) :=
        congrArg (fun p => p.2.1) h
      have h3 : j.1 = j.1 + 1 := Nat.cast_inj.mp (add_right_cancel h1)
      omega
  · intro i₁ j₁ i₂ j₂ hne
    rcases hne with hi | hj
    · have hni : i₁.1 ≠ i₂.1 := fun h => hi (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hni with hlt | hgt
      · refine ⟨v4 i₁.1, Or.inl ⟨⟨i₁.1, by omega⟩, rfl⟩, ?_⟩
        rw [eval4_hyper4_v4, eval4_hyper4_v4,
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos j₁.1)),
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos j₂.1)),
            q_nat_quad_eq_zero_iff, q_nat_quad_eq_zero_iff]
        intro hiff
        rcases hiff.mp (Or.inl rfl) with ha | hb <;> omega
      · refine ⟨v4 i₂.1, Or.inl ⟨⟨i₂.1, by omega⟩, rfl⟩, ?_⟩
        rw [eval4_hyper4_v4, eval4_hyper4_v4,
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos j₁.1)),
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos j₂.1)),
            q_nat_quad_eq_zero_iff, q_nat_quad_eq_zero_iff]
        intro hiff
        rcases hiff.mpr (Or.inl rfl) with ha | hb <;> omega
    · have hnj : j₁.1 ≠ j₂.1 := fun h => hj (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hnj with hlt | hgt
      · refine ⟨w4 j₁.1, Or.inr ⟨⟨j₁.1, by omega⟩, rfl⟩, ?_⟩
        rw [eval4_hyper4_w4, eval4_hyper4_w4,
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos i₁.1)),
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos i₂.1)),
            q_nat_quad_eq_zero_iff, q_nat_quad_eq_zero_iff]
        intro hiff
        rcases hiff.mp (Or.inl rfl) with ha | hb <;> omega
      · refine ⟨w4 j₂.1, Or.inr ⟨⟨j₂.1, by omega⟩, rfl⟩, ?_⟩
        rw [eval4_hyper4_w4, eval4_hyper4_w4,
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos i₁.1)),
            q_mul_eq_zero_iff_right (ne_of_gt (q_denom_pos i₂.1)),
            q_nat_quad_eq_zero_iff, q_nat_quad_eq_zero_iff]
        intro hiff
        rcases hiff.mpr (Or.inl rfl) with ha | hb <;> omega

end OMA.S_mo_331569

theorem OMA.solution : type_of% @OMA.S_mo_331569.main :=
  ⟨OMA.S_mo_331569.part1a,
   OMA.S_mo_331569.part1b,
   OMA.S_mo_331569.part2,
   OMA.S_mo_331569.part3a,
   OMA.S_mo_331569.part3b,
   OMA.S_mo_331569.part3c,
   OMA.S_mo_331569.part4⟩
