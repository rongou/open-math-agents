import OMAStatements.S_mo_120586
import Mathlib
open OMA.S_mo_120586 MeasureTheory Real intervalIntegral
private noncomputable def R (k : ℕ) (x : ℝ) : ℝ := x^(4*k) / (1+x^2)
private lemma RI (k : ℕ) : IntervalIntegrable (R k) volume 0 1 := by
  apply Continuous.intervalIntegrable
  exact (continuous_id.pow _).div (continuous_const.add (continuous_id.pow 2)) (by intro x; positivity)
private lemma PI' (n : ℕ) : IntervalIntegrable (fun x : ℝ => x^n) volume 0 1 := (continuous_id.pow n).intervalIntegrable ..
private lemma eqn (k : ℕ) : Real.pi = (approx k : ℝ) + 4 * ∫ x in (0:ℝ)..1, R k x := by
  induction k with
  | zero => simp [approx, R, Real.arctan_one]; ring
  | succ k ih =>
    have h : (∫ x in (0:ℝ)..1, R k x) = ((∫ x in (0:ℝ)..1, x^(4*k)) - ∫ x in (0:ℝ)..1, x^(4*k+2)) + ∫ x in (0:ℝ)..1, R (k+1) x := by
      rw [← integral_sub (PI' _) (PI' _), ← integral_add ((PI' _).sub (PI' _)) (RI _)]
      apply integral_congr
      intro x hx
      dsimp [R]
      rw [show 4*(k+1) = 4*k+4 by omega, pow_add, pow_add]
      field_simp
      ring
    rw [h, integral_pow, integral_pow] at ih
    simp [Nat.succ_ne_zero, zero_pow] at ih
    rw [show (4*(k:ℝ)+2+1) = 4*k+3 by ring] at ih
    simp [approx, Finset.sum_range_succ, Rat.cast_sub, Rat.cast_div] at *
    linarith
private lemma bounds (k : ℕ) : (approx k : ℝ) ≤ Real.pi ∧ Real.pi ≤ (upper k : ℝ) := by
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, R k x := integral_nonneg (by norm_num) (by intro x hx; unfold R; have := hx.1; positivity)
  have h1 := integral_mono_on (by norm_num : (0:ℝ) ≤ 1) (RI k) (PI' (4*k)) (by intro x hx; unfold R; apply div_le_self <;> nlinarith [pow_nonneg hx.1 (4*k), sq_nonneg x])
  rw [integral_pow] at h1
  simp at h1
  push_cast at h1
  simp [upper, div_eq_mul_inv]; constructor <;> linarith [eqn k]
private lemma castFloor (q : ℚ) : q.floor = ⌊(q : ℝ)⌋ := (Rat.floor_cast q).symm
 theorem OMA.solution : type_of% @OMA.S_mo_120586.main := by
  constructor
  · intro start len fuel ds s h
    unfold block at h
    dsimp only at h
    split at h <;> rename_i he
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨List.map_congr_left fun i hi => ?_, rfl⟩
      have hi' := List.mem_range.mp hi
      rw [castFloor] at he ⊢
      push_cast at he ⊢
      rw [castFloor] at he
      push_cast at he
      have lo := Int.floor_mono (mul_le_mul_of_nonneg_left (bounds fuel).1 (by positivity : 0 ≤ (10:ℝ)^(start+len)))
      have up := Int.floor_mono (mul_le_mul_of_nonneg_left (bounds fuel).2 (by positivity : 0 ≤ (10:ℝ)^(start+len)))
      have E := le_antisymm up (he ▸ lo)
      rw [← he] at E
      rw [← E, ← Int.floor_div_cast_of_nonneg (by positivity : 0 ≤ (10:ℤ)^(len-1-i))]
      push_cast
      unfold digit
      rw [show start+len = (start+1+i)+(len-1-i) by omega, pow_add]
      congr 3
      field_simp
    · contradiction
  · intro start len
    let t : ℝ := 10^(start+len)
    have ht : 0 < t := by dsimp [t]; positivity
    have hir : Irrational (t * Real.pi) := by
      have := irrational_pi.ratCast_mul (q := (10:ℚ)^(start+len)) (by positivity)
      simpa [t] using this
    let z := ⌊t * Real.pi⌋
    have hz : (z:ℝ) < t*Real.pi := lt_of_le_of_ne (Int.floor_le _) (hir.ne_int z).symm
    have hu : t*Real.pi < (z:ℝ)+1 := Int.lt_floor_add_one _
    let d := min (t*Real.pi-z) ((z:ℝ)+1-t*Real.pi)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    obtain ⟨k,hk⟩ := exists_nat_gt (4*t/d)
    have hh := (div_lt_iff₀ hd).mp hk
    have H : t * (4/(4*(k:ℝ)+1)) < d := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hd.le]
    have hb := bounds k
    have hl := mul_le_mul_of_nonneg_left hb.1 ht.le
    have hr := mul_le_mul_of_nonneg_left hb.2 ht.le
    have huw : (upper k : ℝ) = approx k + 4/(4*(k:ℝ)+1) := by simp [upper]
    have EL : ⌊t*(approx k:ℝ)⌋ = z := Int.floor_eq_iff.mpr ⟨by rw [huw, mul_add] at hr; linarith [min_le_left (t*Real.pi-z) ((z:ℝ)+1-t*Real.pi)], by linarith⟩
    have EU : ⌊t*(upper k:ℝ)⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by rw [huw, mul_add]; linarith [min_le_right (t*Real.pi-z) ((z:ℝ)+1-t*Real.pi)]⟩
    refine ⟨k, ?_⟩
    unfold block
    simp [castFloor]
    change _ at EL
    simp [show ⌊(10:ℝ)^(start+len)*(approx k:ℝ)⌋ = ⌊(10:ℝ)^(start+len)*(upper k:ℝ)⌋ from EL.trans EU.symm]
