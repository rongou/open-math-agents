import OMAStatements.S_mo_461904
import Mathlib

def OMA.chiAux (y : ℚ) : ℚ := y * (3 : ℚ) ^ (padicValRat 3 y)

def OMA.mAux (x y : ℚ) : ℚ :=
  if x < 0 then (if y < 0 then 0 else x * OMA.chiAux y)
  else (if y < 0 then OMA.chiAux x * y else x * y)

theorem OMA.chiAux_mul (x y : ℚ) : OMA.chiAux (x * y) = OMA.chiAux x * OMA.chiAux y := by
  unfold OMA.chiAux
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [padicValRat.mul hx hy, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
  ring

theorem OMA.chiAux_nonneg {y : ℚ} (hy : 0 ≤ y) : 0 ≤ OMA.chiAux y :=
  mul_nonneg hy (zpow_nonneg (by norm_num) _)

theorem OMA.chiAux_pos {y : ℚ} (hy : 0 < y) : 0 < OMA.chiAux y :=
  mul_pos hy (zpow_pos (by norm_num) _)

theorem OMA.chiAux_zero : OMA.chiAux 0 = 0 := by simp [OMA.chiAux]

theorem OMA.mAux_np {w z : ℚ} (hw : w ≤ 0) (hz : 0 ≤ z) : OMA.mAux w z = w * OMA.chiAux z := by
  unfold OMA.mAux
  rcases hw.lt_or_eq with h | h
  · rw [if_pos h, if_neg (not_lt.2 hz)]
  · subst h; simp [not_lt.2 hz]

theorem OMA.mAux_pn {w z : ℚ} (hw : 0 ≤ w) (hz : z ≤ 0) : OMA.mAux w z = OMA.chiAux w * z := by
  unfold OMA.mAux
  rw [if_neg (not_lt.2 hw)]
  rcases hz.lt_or_eq with h | h
  · rw [if_pos h]
  · subst h; simp

theorem OMA.mAux_nn {w z : ℚ} (hw : w ≤ 0) (hz : z ≤ 0) : OMA.mAux w z = 0 := by
  unfold OMA.mAux
  rcases hw.lt_or_eq with h | h
  · rcases hz.lt_or_eq with h' | h'
    · rw [if_pos h, if_pos h']
    · subst h'; simp [OMA.chiAux_zero]
  · subst h
    rcases hz.lt_or_eq with h' | h'
    · simp [h', OMA.chiAux_zero]
    · subst h'; simp

theorem OMA.mAux_pp {w z : ℚ} (hw : 0 ≤ w) (hz : 0 ≤ z) : OMA.mAux w z = w * z := by
  unfold OMA.mAux
  rw [if_neg (not_lt.2 hw), if_neg (not_lt.2 hz)]

theorem OMA.solution : type_of% @OMA.S_mo_461904.main := by
  have chi1 : OMA.chiAux 1 = 1 := by simp [OMA.chiAux]
  have chi2 : OMA.chiAux 2 = 2 := by
    have h : padicValRat 3 ((2 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat]
      exact_mod_cast padicValNat.eq_zero_of_not_dvd (by norm_num)
    have h' : padicValRat 3 (2 : ℚ) = 0 := by exact_mod_cast h
    unfold OMA.chiAux
    rw [h']; norm_num
  have chi3 : OMA.chiAux 3 = 9 := by
    have h : padicValRat 3 ((3 : ℕ) : ℚ) = 1 := padicValRat.self (by norm_num)
    have h' : padicValRat 3 (3 : ℚ) = 1 := by exact_mod_cast h
    unfold OMA.chiAux
    rw [h']; norm_num
  have np := @OMA.mAux_np
  have pn := @OMA.mAux_pn
  have nn := @OMA.mAux_nn
  have pp := @OMA.mAux_pp
  have cn := @OMA.chiAux_nonneg
  refine ⟨OMA.mAux, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases le_total x 0 with h | h
    · rw [np h zero_le_one, chi1, mul_one]
    · rw [pp h zero_le_one, mul_one]
  · intro x y
    unfold OMA.mAux
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy, mul_comm]
  · intro x y z
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
      rcases le_total z 0 with hz | hz
    · rw [nn hx hy, nn le_rfl hz, nn hy hz, nn hx le_rfl]
    · rw [nn hx hy, pp le_rfl hz, np hy hz,
        nn hx (mul_nonpos_of_nonpos_of_nonneg hy (cn hz))]; simp
    · rw [np hx hy, nn (mul_nonpos_of_nonpos_of_nonneg hx (cn hy)) hz, pn hy hz,
        nn hx (mul_nonpos_of_nonneg_of_nonpos (cn hy) hz)]
    · rw [np hx hy, np (mul_nonpos_of_nonpos_of_nonneg hx (cn hy)) hz, pp hy hz,
        np hx (mul_nonneg hy hz), OMA.chiAux_mul]; ring
    · rw [pn hx hy, nn (mul_nonpos_of_nonneg_of_nonpos (cn hx) hy) hz, nn hy hz,
        pp hx le_rfl]; simp
    · rw [pn hx hy, np (mul_nonpos_of_nonneg_of_nonpos (cn hx) hy) hz, np hy hz,
        pn hx (mul_nonpos_of_nonpos_of_nonneg hy (cn hz))]; ring
    · rw [pp hx hy, pn (mul_nonneg hx hy) hz, pn hy hz,
        pn hx (mul_nonpos_of_nonneg_of_nonpos (cn hy) hz), OMA.chiAux_mul]; ring
    · rw [pp hx hy, pp (mul_nonneg hx hy) hz, pp hy hz, pp hx (mul_nonneg hy hz)]; ring
  · intro a b
    refine ⟨a * b, ?_⟩
    rw [pp (Nat.cast_nonneg a) (Nat.cast_nonneg b)]; push_cast; ring
  · intro x
    rcases le_total x 0 with h | h
    · rw [np h (by norm_num), chi2]; ring
    · rw [pp h (by norm_num)]; ring
  · intro x; exact ⟨x / 2, by ring⟩
  · intro x y z hxy hz
    rcases lt_or_ge x 0 with hx | hx
    · rcases lt_or_ge y 0 with hy | hy
      · rw [np hx.le hz.le, np hy.le hz.le]
        exact mul_lt_mul_of_pos_right hxy (OMA.chiAux_pos hz)
      · rw [np hx.le hz.le, pp hy hz.le]
        have h1 := mul_neg_of_neg_of_pos hx (OMA.chiAux_pos hz)
        have h2 := mul_nonneg hy hz.le
        linarith
    · rw [pp hx hz.le, pp (hx.trans hxy.le) hz.le]
      exact mul_lt_mul_of_pos_right hxy hz
  · intro x
    have h1 : x * (x.den : ℚ) = x.num := by
      have h0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      have := Rat.num_div_den x
      field_simp at this
      linarith
    rcases lt_or_ge x 0 with hx | hx
    · refine ⟨x.den, (-x.num).toNat * 3 ^ (padicValNat 3 x.den), x.den_pos, Or.inr ?_⟩
      rw [np hx.le (Nat.cast_nonneg _)]
      unfold OMA.chiAux
      rw [padicValRat.of_nat, zpow_natCast]
      have hn : ¬ 0 ≤ x.num := fun h => absurd (Rat.num_nonneg.1 h) (not_le.2 hx)
      have h2 : ((-x.num).toNat : ℤ) = -x.num := Int.toNat_of_nonneg (by omega)
      have h3 : (((-x.num).toNat : ℕ) : ℚ) = -(x.num : ℚ) := by exact_mod_cast h2
      push_cast
      rw [h3, ← mul_assoc, h1]; ring
    · refine ⟨x.den, x.num.toNat, x.den_pos, Or.inl ?_⟩
      rw [pp hx (Nat.cast_nonneg _)]
      have h2 : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hx)
      rw [h1]; exact_mod_cast h2.symm
  · refine ⟨-1, ?_⟩
    rw [np (by norm_num) (by norm_num), chi3]; norm_num
