import OMAStatements.S_oeis_a258024

/-! Continued-fraction barriers for integer floor-tangent iteration.
The only remaining problem is to exclude nonterminal reachable cycles. -/

namespace OMA.R_oeis_a258024_R1

private noncomputable abbrev alpha : ℝ := Real.pi / 2

private theorem alpha_irrational : Irrational alpha := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have hr : Real.pi = ((2 * a : ℤ) : ℝ) / (b : ℝ) := by
    push_cast
    change Real.pi / 2 = (a : ℝ) / (b : ℝ) at he
    rw [mul_div_assoc, ← he]
    ring
  exact (irrational_iff_ne_rational _).mp irrational_pi _ _ hb hr

/-- A pair of successive approximants, with the alternating signed errors
and the determinant relation included. -/
private structure Basis where
  p : ℤ
  q : ℤ
  P : ℤ
  Q : ℤ
  sign : ℤ
  err : ℝ
  prev : ℝ
  q_pos : 0 < q
  Q_nonneg : 0 ≤ Q
  Q_le : Q ≤ q
  sign_cases : sign = 1 ∨ sign = -1
  err_pos : 0 < err
  err_lt : err < prev
  error : alpha * q - p = sign * err
  previous_error : alpha * Q - P = -(sign : ℝ) * prev
  det : (q : ℝ) * prev + (Q : ℝ) * err = 1

private noncomputable def initial : Basis where
  p := 1
  q := 1
  P := 1
  Q := 0
  sign := 1
  err := alpha - 1
  prev := 1
  q_pos := by norm_num
  Q_nonneg := by norm_num
  Q_le := by norm_num
  sign_cases := Or.inl rfl
  err_pos := by dsimp [alpha]; linarith [Real.pi_gt_three]
  err_lt := by dsimp [alpha]; linarith [Real.pi_lt_four]
  error := by simp
  previous_error := by norm_num
  det := by norm_num

private noncomputable def digit (v : Basis) : ℤ := ⌊v.prev / v.err⌋

private theorem digit_pos (v : Basis) : 1 ≤ digit v := by
  apply Int.le_floor.mpr
  push_cast
  exact (le_div_iff₀ v.err_pos).mpr (by linarith [v.err_lt])

private noncomputable def next (v : Basis) : Basis := by
  let a := digit v
  let r := v.prev - (a : ℝ) * v.err
  have ha : 1 ≤ a := digit_pos v
  have hq : 0 < a * v.q + v.Q := by
    have hb : v.q ≤ a * v.q := by
      simpa using mul_le_mul_of_nonneg_right ha v.q_pos.le
    linarith [v.q_pos, v.Q_nonneg]
  have hqle : v.q ≤ a * v.q + v.Q := by
    have hb : v.q ≤ a * v.q := by
      simpa using mul_le_mul_of_nonneg_right ha v.q_pos.le
    linarith [v.Q_nonneg]
  have ha_le : (a : ℝ) ≤ v.prev / v.err := Int.floor_le _
  have ha_lt : v.prev / v.err < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ v.err_pos).mp ha_le
    dsimp [r]
    linarith
  have hrlt : r < v.err := by
    have := (div_lt_iff₀ v.err_pos).mp ha_lt
    dsimp [r]
    linarith
  have herr : alpha * ((a * v.q + v.Q : ℤ) : ℝ) - ((a * v.p + v.P : ℤ) : ℝ) =
      -(v.sign : ℝ) * r := by
    push_cast
    calc
      _ = (a : ℝ) * (alpha * v.q - v.p) + (alpha * v.Q - v.P) := by ring
      _ = _ := by rw [v.error, v.previous_error]; dsimp [r]; ring
  have hr : 0 < r := by
    refine lt_of_le_of_ne hr0 ?_
    intro hz
    have hrational : alpha = ((a * v.p + v.P : ℤ) : ℝ) / ((a * v.q + v.Q : ℤ) : ℝ) := by
      apply (eq_div_iff (by exact_mod_cast hq.ne')).mpr
      rw [← hz, mul_zero, sub_eq_zero] at herr
      exact herr
    exact (irrational_iff_ne_rational _).mp alpha_irrational _ _ hq.ne' hrational
  refine ⟨a*v.p+v.P, a*v.q+v.Q, v.p, v.q, -v.sign, r, v.err, hq,
    v.q_pos.le, hqle, ?_, hr, hrlt, ?_, ?_, ?_⟩
  · rcases v.sign_cases with hs | hs <;> simp [hs]
  · simpa only [Int.cast_add, Int.cast_mul, Int.cast_neg] using herr
  · simpa using v.error
  · push_cast
    dsimp [r]
    calc
      _ = (v.q : ℝ) * v.prev + (v.Q : ℝ) * v.err := by ring
      _ = 1 := v.det

private theorem next_q (v : Basis) : (next v).q = digit v * v.q + v.Q := rfl
private theorem next_Q (v : Basis) : (next v).Q = v.q := rfl
private theorem next_prev (v : Basis) : (next v).prev = v.err := rfl
private theorem next_err (v : Basis) : (next v).err = v.prev - (digit v : ℝ) * v.err := rfl

private theorem prev_pos (v : Basis) : 0 < v.prev := v.err_pos.trans v.err_lt

private theorem next_q_mono (v : Basis) : v.q ≤ (next v).q := by
  rw [next_q]
  have hb : v.q ≤ digit v * v.q := by
    simpa using mul_le_mul_of_nonneg_right (digit_pos v) v.q_pos.le
  linarith [v.Q_nonneg]

private theorem unbounded_q (N : ℕ) : ∃ v : Basis, (N : ℤ) < v.q := by
  induction N with
  | zero => exact ⟨initial, initial.q_pos⟩
  | succ N ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨next (next v), ?_⟩
    have h1 : (next v).q ≤ digit (next v) * (next v).q := by
      simpa using mul_le_mul_of_nonneg_right (digit_pos (next v)) (next v).q_pos.le
    rw [next_q, next_Q]
    push_cast
    linarith [v.q_pos, (next v).q_pos]

private theorem small_prev (v : Basis) : (v.q : ℝ) * v.prev ≤ 1 := by
  have hq : (0 : ℝ) ≤ (v.Q : ℝ) := by exact_mod_cast v.Q_nonneg
  linarith [v.det, mul_nonneg hq v.err_pos.le]

private theorem prev_bound_of_large_digit (v : Basis) (hv : 2 ≤ digit v) :
    1 ≤ (3 / 2 : ℝ) * (next v).q * (next v).prev := by
  let w := next v
  change 1 ≤ (3 / 2 : ℝ) * w.q * w.prev
  have h1 : 2 * w.Q ≤ w.q := by
    change 2 * (next v).Q ≤ (next v).q
    rw [next_Q, next_q]
    linarith [mul_le_mul_of_nonneg_right hv v.q_pos.le, v.Q_nonneg]
  have h1R : 2 * (w.Q : ℝ) ≤ w.q := by exact_mod_cast h1
  have h0R : (0 : ℝ) ≤ w.Q := by exact_mod_cast w.Q_nonneg
  have hm := mul_le_mul_of_nonneg_right h1R (prev_pos w).le
  have hm' := mul_le_mul_of_nonneg_left w.err_lt.le h0R
  linarith [w.det]

private theorem prev_bound_of_four_ones (v : Basis)
    (a₁ : digit v = 1) (a₂ : digit (next v) = 1)
    (a₃ : digit (next (next v)) = 1) (a₄ : digit (next (next (next v))) = 1) :
    1 ≤ (3 / 2 : ℝ) * (next (next v)).q * (next (next v)).prev := by
  let w := next (next v)
  change 1 ≤ (3 / 2 : ℝ) * w.q * w.prev
  have hq : 3 * w.Q ≤ 2 * w.q := by
    have hl : (next v).q = v.q + v.Q := by rw [next_q, a₁, one_mul]
    have hr : w.q = (next v).q + v.q := by
      change (next (next v)).q = _
      rw [next_q, a₂, one_mul, next_Q]
    change 3 * (next v).q ≤ 2 * w.q
    rw [hr, hl]
    linarith [v.Q_le]
  have he : 3 * w.err ≤ 2 * w.prev := by
    have he1 : (next w).err = w.prev - w.err := by
      rw [next_err, show digit w = 1 from a₃, Int.cast_one, one_mul]
    have he2 : (next (next w)).err = w.err - (next w).err := by
      rw [next_err, show digit (next w) = 1 from a₄, Int.cast_one, one_mul, next_prev]
    have hlt := (next (next w)).err_lt
    rw [next_prev, he2, he1] at hlt
    linarith
  have hqR : 3 * (w.Q : ℝ) ≤ 2 * (w.q : ℝ) := by exact_mod_cast hq
  have h0R : (0 : ℝ) ≤ w.Q := by exact_mod_cast w.Q_nonneg
  have hm := mul_le_mul_of_nonneg_right hqR (prev_pos w).le
  have hm' := mul_le_mul_of_nonneg_left he h0R
  linarith [w.det]

private theorem good_basis (N : ℕ) :
    ∃ v : Basis, (N : ℤ) < v.q ∧ 1 ≤ (3 / 2 : ℝ) * v.q * v.prev := by
  obtain ⟨v, hv⟩ := unbounded_q N
  let v₁ := next v
  let v₂ := next v₁
  let v₃ := next v₂
  let v₄ := next v₃
  have h₁ : (N : ℤ) < v₁.q := hv.trans_le (next_q_mono _)
  have h₂ : (N : ℤ) < v₂.q := h₁.trans_le (next_q_mono _)
  have h₃ : (N : ℤ) < v₃.q := h₂.trans_le (next_q_mono _)
  have h₄ : (N : ℤ) < v₄.q := h₃.trans_le (next_q_mono _)
  by_cases a₁ : 2 ≤ digit v
  · exact ⟨v₁, h₁, prev_bound_of_large_digit _ a₁⟩
  by_cases a₂ : 2 ≤ digit v₁
  · exact ⟨v₂, h₂, prev_bound_of_large_digit _ a₂⟩
  by_cases a₃ : 2 ≤ digit v₂
  · exact ⟨v₃, h₃, prev_bound_of_large_digit _ a₃⟩
  by_cases a₄ : 2 ≤ digit v₃
  · exact ⟨v₄, h₄, prev_bound_of_large_digit _ a₄⟩
  refine ⟨v₂, h₂, prev_bound_of_four_ones v ?_ ?_ ?_ ?_⟩
  · have := digit_pos v; omega
  · change digit v₁ = 1; have := digit_pos v₁; omega
  · change digit v₂ = 1; have := digit_pos v₂; omega
  · change digit v₃ = 1; have := digit_pos v₃; omega


private theorem matrix_det (v : Basis) : v.p * v.Q - v.P * v.q = -v.sign := by
  have he : (v.p : ℝ) * v.Q - (v.P : ℝ) * v.q = -(v.sign : ℝ) := by
    calc
      _ = (v.q : ℝ) * (alpha * v.Q - v.P) -
          (v.Q : ℝ) * (alpha * v.q - v.p) := by ring
      _ = _ := by
        rw [v.error, v.previous_error]
        have hh := v.det
        linear_combination -(v.sign : ℝ) * hh
  exact_mod_cast he

private theorem square_det (v : Basis) :
    (v.p * v.Q - v.P * v.q) * (v.p * v.Q - v.P * v.q) = 1 := by
  rw [matrix_det]
  rcases v.sign_cases with h | h <;> simp [h]

/-- Use the preceding pair as an integral basis to bound the error
of every smaller positive denominator. -/
private theorem smaller_denominator (v : Basis) (x d : ℤ) (hd : 0 < d) (hd' : d < v.q) :
    v.prev ≤ |alpha * d - x| := by
  let D := v.p * v.Q - v.P * v.q
  let a := (x * v.Q - v.P * d) * D
  let b := (v.p * d - x * v.q) * D
  have hD : D * D = 1 := square_det v
  have hx : x = a * v.p + b * v.P := by
    calc
      x = x * (D * D) := by rw [hD, mul_one]
      _ = _ := by dsimp [a, b, D]; ring
  have hh : d = a * v.q + b * v.Q := by
    calc
      d = d * (D * D) := by rw [hD, mul_one]
      _ = _ := by dsimp [a, b, D]; ring
  have hb : b ≠ 0 := by
    intro hb
    have hh' : d = a * v.q := by simpa [hb] using hh
    by_cases ha : 0 < a
    · have hl : v.q ≤ a * v.q := by
        simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) v.q_pos.le
      omega
    · have hl := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) v.q_pos.le
      omega
  have he : alpha * (d : ℝ) - x = (v.sign : ℝ) * ((a : ℝ) * v.err - (b : ℝ) * v.prev) := by
    have hxR : (x : ℝ) = (a : ℝ) * v.p + (b : ℝ) * v.P := by exact_mod_cast hx
    have hdR : (d : ℝ) = (a : ℝ) * v.q + (b : ℝ) * v.Q := by exact_mod_cast hh
    calc
      _ = (a : ℝ) * (alpha * v.q - v.p) + (b : ℝ) * (alpha * v.Q - v.P) := by
        rw [hxR, hdR]
        ring
      _ = _ := by rw [v.error, v.previous_error]; ring
  rw [he, abs_mul]
  have hsign : |(v.sign : ℝ)| = 1 := by rcases v.sign_cases with h | h <;> simp [h]
  rw [hsign, one_mul]
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have ha : 0 ≤ a := by
      by_contra! hn
      have h1 := mul_nonpos_of_nonpos_of_nonneg hn.le v.q_pos.le
      have h2 := mul_nonpos_of_nonpos_of_nonneg hneg.le v.Q_nonneg
      omega
    have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    have h₁ := mul_nonneg haR v.err_pos.le
    have h₂ := mul_le_mul_of_nonneg_right hbR (prev_pos v).le
    exact (show v.prev ≤ (a : ℝ) * v.err - (b : ℝ) * v.prev by linarith).trans (le_abs_self _)
  · have ha : a ≤ 0 := by
      by_contra! hn
      have h1 : v.q ≤ a * v.q := by
        simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) v.q_pos.le
      have h2 := mul_nonneg hpos.le v.Q_nonneg
      omega
    have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have hbR : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have h₁ := mul_nonpos_of_nonpos_of_nonneg haR v.err_pos.le
    have h₂ := mul_le_mul_of_nonneg_right hbR (prev_pos v).le
    exact (show v.prev ≤ -((a : ℝ) * v.err - (b : ℝ) * v.prev) by linarith).trans (neg_le_abs _)

private theorem p_large (v : Basis) (hq : 40 < v.q) :
    (3 / 2 : ℝ) * (v.q : ℝ) < (v.p : ℝ) - 1 := by
  have hqR : (40 : ℝ) < (v.q : ℝ) := by exact_mod_cast hq
  have hprev : v.prev ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ v.q by linarith) (prev_pos v).le
    linarith [small_prev v]
  have he : |alpha * (v.q : ℝ) - v.p| = v.err := by
    rw [v.error, abs_mul, abs_of_pos v.err_pos]
    rcases v.sign_cases with h | h <;> simp [h]
  have ha : (157 / 100 : ℝ) < alpha := by dsimp [alpha]; linarith [Real.pi_gt_d2]
  have hp := mul_lt_mul_of_pos_right ha (show (0 : ℝ) < v.q by linarith)
  have he' := le_abs_self (alpha * (v.q : ℝ) - v.p)
  rw [he] at he'
  linarith [v.err_lt]

private theorem pole_distance (v : Basis) (hq : 40 < v.q)
    (hv : 1 ≤ (3 / 2 : ℝ) * (v.q : ℝ) * v.prev)
    (x d : ℤ) (hx : x < v.p) (hd : 0 < d) :
    1 / ((v.p : ℝ) - 1) < |alpha * (d : ℝ) - x| := by
  have hlarge := p_large v hq
  have hqR : (40 : ℝ) < (v.q : ℝ) := by exact_mod_cast hq
  have hpR : 0 < (v.p : ℝ) - 1 := by linarith
  by_cases hsmall : d < v.q
  · have h := smaller_denominator v x d hd hsmall
    apply lt_of_lt_of_le _ h
    apply (div_lt_iff₀ hpR).mpr
    have hmul := mul_lt_mul_of_pos_right hlarge (prev_pos v)
    calc
      (1 : ℝ) ≤ (3 / 2 : ℝ) * (v.q : ℝ) * v.prev := hv
      _ < ((v.p : ℝ) - 1) * v.prev := hmul
      _ = _ := mul_comm _ _
  · have hdR : (v.q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show v.q ≤ d by omega)
    have hgap : (x : ℝ) ≤ (v.p : ℝ) - 1 := by exact_mod_cast (show x ≤ v.p - 1 by omega)
    have he : |alpha * (v.q : ℝ) - v.p| = v.err := by
      rw [v.error, abs_mul, abs_of_pos v.err_pos]
      rcases v.sign_cases with h | h <;> simp [h]
    have he₁ : v.prev ≤ 1/2 := by
      have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ v.q by linarith) (prev_pos v).le
      linarith [small_prev v]
    have he₂ := neg_le_abs (alpha * (v.q : ℝ) - v.p)
    rw [he] at he₂
    have hpos : 0 < alpha := by dsimp [alpha]; linarith [Real.pi_gt_three]
    have hm := mul_le_mul_of_nonneg_left hdR hpos.le
    have hδ : 1/2 ≤ alpha * (d : ℝ) - x := by linarith [v.err_lt]
    have hp2 : 2 < (v.p : ℝ) - 1 := by linarith
    have hδ' : (1 : ℝ) / ((v.p : ℝ) - 1) < 1/2 := by
      apply (div_lt_iff₀ hpR).mpr
      linarith
    exact hδ'.trans_le (hδ.trans (le_abs_self _))


open OMA.S_oeis_a258024

private theorem tan_bound_nonneg (v : Basis) (hq : 40 < v.q)
    (hv : 1 ≤ (3 / 2 : ℝ) * (v.q : ℝ) * v.prev)
    (x : ℤ) (hx0 : 0 ≤ x) (hx : x < v.p) :
    |Real.tan (x : ℝ)| < (v.p : ℝ) - 1 := by
  let k : ℤ := ⌊(x : ℝ) / Real.pi⌋
  let z : ℝ := alpha - ((x : ℝ) - k * Real.pi)
  have hk : 0 ≤ k := by
    apply Int.le_floor.mpr
    have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
    simpa using div_nonneg hx0R Real.pi_pos.le
  have hkl : (k : ℝ) ≤ (x : ℝ) / Real.pi := Int.floor_le _
  have hkr : (x : ℝ) / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hl := (le_div_iff₀ Real.pi_pos).mp hkl
  have hr := (div_lt_iff₀ Real.pi_pos).mp hkr
  have hlarge := p_large v hq
  have hqR : (40 : ℝ) < (v.q : ℝ) := by exact_mod_cast hq
  have hp : 0 < (v.p : ℝ) - 1 := by linarith
  by_cases he : (x : ℝ) = k * Real.pi
  · rw [he, Real.tan_int_mul_pi, abs_zero]
    exact hp
  have hzl : -alpha < z := by dsimp [z, alpha]; linarith
  have hzr : z < alpha := by
    have := lt_of_le_of_ne hl (Ne.symm he)
    dsimp [z]
    linarith
  have hz : |z| < alpha := abs_lt.mpr ⟨hzl, hzr⟩
  have hzid : z = alpha * ((2 * k + 1 : ℤ) : ℝ) - x := by
    dsimp [z, alpha]
    push_cast
    ring
  have hdist : 1 / ((v.p : ℝ) - 1) < |z| := by
    rw [hzid]
    exact pole_distance v hq hv x _ hx (by omega)
  have htan : Real.tan (x : ℝ) = (Real.tan z)⁻¹ := by
    have hangle : (x : ℝ) - k * Real.pi = Real.pi / 2 - z := by
      dsimp [z, alpha]
      ring
    rw [← Real.tan_sub_int_mul_pi (x : ℝ) k, hangle, Real.tan_pi_div_two_sub]
  have habs : |Real.tan z| = Real.tan |z| := by
    rcases le_or_gt 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hz0 hzr.le)]
    · rw [abs_of_neg hz0, Real.tan_neg,
        abs_of_neg (Real.tan_neg_of_neg_of_pi_div_two_lt hz0 hzl)]
  have hb := hdist.trans_le (Real.le_tan (abs_nonneg z) hz)
  have hpos : 0 < Real.tan |z| := (one_div_pos.mpr hp).trans hb
  rw [htan, abs_inv, habs]
  rw [← one_div]
  apply (div_lt_iff₀ hpos).mpr
  have := (div_lt_iff₀ hp).mp hb
  linarith only [this, mul_comm ((v.p : ℝ) - 1) (Real.tan |z|)]

private theorem trap (v : Basis) (hq : 40 < v.q)
    (hv : 1 ≤ (3 / 2 : ℝ) * (v.q : ℝ) * v.prev)
    (x : ℤ) (hx : |x| < v.p) : |g x| < v.p := by
  have hlarge := p_large v hq
  have hh : |Real.tan (x : ℝ)| < (v.p : ℝ) - 1 := by
    rcases le_or_gt 0 x with h | h
    · exact tan_bound_nonneg v hq hv x h (by simpa [abs_of_nonneg h] using hx)
    · have hx' : -x < v.p := by simpa [abs_of_neg h] using hx
      have hh := tan_bound_nonneg v hq hv (-x) (by omega) hx'
      simpa [Real.tan_neg] using hh
  have h₁ := (abs_lt.mp hh).1
  have h₂ := (abs_lt.mp hh).2
  have hf := Int.floor_le (Real.tan (x : ℝ))
  have hf' := Int.lt_floor_add_one (Real.tan (x : ℝ))
  have hleft : -(v.p : ℝ) < ((g x : ℤ) : ℝ) := by
    change -(v.p : ℝ) < ((⌊Real.tan (x : ℝ)⌋ : ℤ) : ℝ)
    linarith
  have hright : ((g x : ℤ) : ℝ) < (v.p : ℝ) := by
    change ((⌊Real.tan (x : ℝ)⌋ : ℤ) : ℝ) < (v.p : ℝ)
    linarith
  exact abs_lt.mpr ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩

/-- Arbitrarily large intervals of integers are invariant under the exact
floor-tangent map. -/
theorem invariant_intervals (B : ℕ) :
    ∃ p : ℤ, (B : ℤ) < p ∧ ∀ x : ℤ, |x| < p → |g x| < p := by
  obtain ⟨v, hq, hv⟩ := good_basis (max 40 B)
  have hq40 : (40 : ℤ) < v.q := by omega
  have hB : (B : ℤ) < v.q := by omega
  have hB' : (B : ℝ) < (v.q : ℝ) := by exact_mod_cast hB
  have hpR := p_large v hq40
  have hqR : (40 : ℝ) < (v.q : ℝ) := by exact_mod_cast hq40
  refine ⟨v.p, ?_, fun x hx => trap v hq40 hv x hx⟩
  exact_mod_cast (show (B : ℝ) < v.p by linarith)

theorem every_orbit_repeats (x : ℤ) : ∃ i j : ℕ, i < j ∧ g^[i] x = g^[j] x := by
  obtain ⟨p, hp, ht⟩ := invariant_intervals x.natAbs
  have hstart : |x| < p := by simpa using hp
  have hi (n : ℕ) : |g^[n] x| < p := by
    induction n with
    | zero => exact hstart
    | succ n hn => rw [Function.iterate_succ_apply']; exact ht _ hn
  have hfinite : (Set.range fun n : ℕ => g^[n] x).Finite := by
    apply (Set.finite_Ioo (-p) p).subset
    rintro y ⟨n, rfl⟩
    exact abs_lt.mp (hi n)
  have hni : ¬ Function.Injective (fun n : ℕ => g^[n] x) := fun h =>
    (Set.infinite_range_of_injective h) hfinite
  obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.mp hni
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j, hlt, h⟩
  · exact ⟨j, i, hlt, h.symm⟩

private theorem g_zero : g 0 = 0 := by norm_num [g]

private theorem g_one : g 1 = 1 := by
  unfold g
  apply Int.floor_eq_iff.mpr
  push_cast
  have hpi4 : Real.pi / 4 < (1 : ℝ) := by linarith [Real.pi_lt_four]
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hlo := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
    (show 0 ≤ Real.pi / 4 by positivity) hpi2 hpi4
  rw [Real.tan_pi_div_four] at hlo
  have hc := Real.one_sub_sq_div_two_lt_cos (show (1 : ℝ) ≠ 0 by norm_num)
  have hs := Real.sin_lt (show (0 : ℝ) < 1 by norm_num)
  norm_num at hc
  refine ⟨hlo.le, ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (show 0 < Real.cos 1 by linarith)]
  linarith


/-- Every fixed point reachable from a natural initial value is 0 or 1. -/
def H1 : Prop :=
  ∀ n i : ℕ, g (g^[i] (n : ℤ)) = g^[i] (n : ℤ) →
    g^[i] (n : ℤ) = 0 ∨ g^[i] (n : ℤ) = 1

/-- No nonfixed point of a reachable cycle is noncontracting. -/
def H2 : Prop :=
  ∀ n i period : ℕ, 1 < period →
    g^[i + period] (n : ℤ) = g^[i] (n : ℤ) →
    g (g^[i] (n : ℤ)) ≠ g^[i] (n : ℤ) →
    |g (g^[i] (n : ℤ))| < |g^[i] (n : ℤ)|

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258024.main := by
  classical
  intro hfixed hcycle n
  obtain ⟨l, r, hlr, he⟩ := every_orbit_repeats (n : ℤ)
  let period := r - l
  have hp : 0 < period := by dsimp [period]; omega
  let S (v : ℕ) : Prop :=
    ∃ i : ℕ, g^[i + period] (n : ℤ) = g^[i] (n : ℤ) ∧
      (g^[i] (n : ℤ)).natAbs = v
  have hS : ∃ v, S v := by
    refine ⟨(g^[l] (n : ℤ)).natAbs, l, ?_, rfl⟩
    rw [show l + period = r by dsimp [period]; omega]
    exact he.symm
  obtain ⟨i, hi, habs⟩ := Nat.find_spec hS
  have hj : g^[i + 1 + period] (n : ℤ) = g^[i + 1] (n : ℤ) := by
    rw [show i + 1 + period = i + period + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', hi]
  have hm : S ((g^[i + 1] (n : ℤ)).natAbs) := ⟨i + 1, hj, rfl⟩
  have hmin := Nat.find_min' hS hm
  have hle : |g^[i] (n : ℤ)| ≤ |g (g^[i] (n : ℤ))| := by
    have hs : g^[i + 1] (n : ℤ) = g (g^[i] (n : ℤ)) := by rw [Function.iterate_succ_apply']
    rw [← hs]
    simpa only [Int.natCast_natAbs] using
      (show ((g^[i] (n : ℤ)).natAbs : ℤ) ≤ ((g^[i + 1] (n : ℤ)).natAbs : ℤ) by
        exact_mod_cast habs.trans_le hmin)
  by_cases hf : g (g^[i] (n : ℤ)) = g^[i] (n : ℤ)
  · exact ⟨i, hfixed n i hf⟩
  have hp' : 1 < period := by
    by_contra! hn
    have hp1 : period = 1 := by omega
    rw [hp1, Function.iterate_succ_apply'] at hi
    exact hf hi
  exact False.elim ((not_lt_of_ge hle) (hcycle n i period hp' hi hf))

private theorem absorption_at_periodic_point
    (h : type_of% @OMA.S_oeis_a258024.main) (n i period : ℕ)
    (hp : 0 < period) (hi : g^[i + period] (n : ℤ) = g^[i] (n : ℤ)) :
    g^[i] (n : ℤ) = 0 ∨ g^[i] (n : ℤ) = 1 := by
  obtain ⟨j, hj⟩ := h n
  let x := g^[i] (n : ℤ)
  have hperiod : g^[period] x = x := by
    rw [show i + period = period + i by omega, Function.iterate_add_apply] at hi
    exact hi
  have hback : g^[period * j + i] (n : ℤ) = x := by
    rw [Function.iterate_add_apply, Function.iterate_mul]
    exact Function.iterate_fixed hperiod j
  have hle : j ≤ period * j + i := by
    have hm : 1 * j ≤ period * j := Nat.mul_le_mul_right _ hp
    omega
  have heq : g^[period * j + i] (n : ℤ) = g^[j] (n : ℤ) := by
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply]
    rcases hj with hzero | hone
    · rw [hzero]
      exact Function.iterate_fixed g_zero _
    · rw [hone]
      exact Function.iterate_fixed g_one _
  rw [hback] at heq
  change x = 0 ∨ x = 1
  rwa [heq]

theorem cycle_criterion_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a258024.main := by
  refine ⟨fun h => main h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · intro n i hi
    apply absorption_at_periodic_point h n i 1 (by decide)
    rwa [Function.iterate_succ_apply']
  · intro n i period hp hi hn
    rcases absorption_at_periodic_point h n i period (by omega) hi with hzero | hone
    · exact False.elim (hn (by rw [hzero, g_zero]))
    · exact False.elim (hn (by rw [hone, g_one]))



end OMA.R_oeis_a258024_R1
