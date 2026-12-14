import OMAStatements.S_mo_22448
import Mathlib.Tactic

open OMA.S_mo_22448

namespace OMA.P_mo_22448

theorem power_smul {m : Nat} (X : ProjIntersectionRing m) (d : Nat) (x : X.A) (k : Nat) :
    ringPow X (X.natSmul d x) (k + 1) =
      X.natSmul (natPow d (k + 1)) (ringPow X x (k + 1)) := by
  induction k with
  | zero => simp [ringPow, natPow, X.natSmul_mul]
  | succ k ih =>
    change X.mul (X.natSmul d x) (ringPow X (X.natSmul d x) (k + 1)) =
      X.natSmul (d * natPow d (k + 1)) (X.mul x (ringPow X x (k + 1)))
    rw [ih, X.natSmul_mul, X.mul_natSmul, X.natSmul_natSmul]

theorem degree_power_smul {m : Nat} (X : ProjIntersectionRing m) (d : Nat)
    (x : X.A) (k : Nat) :
    X.degInt (ringPow X (X.natSmul d x) k) =
      (natPow d k : Int) * X.degInt (ringPow X x k) := by
  cases k with
  | zero => simp [ringPow, natPow]
  | succ k => rw [power_smul, X.degInt_natSmul]

theorem pull_power {m : Nat} {X Y : ProjIntersectionRing m}
    (F : FiniteProjMorphism X Y) (y : Y.A) (k : Nat) :
    F.pull (ringPow Y y k) = ringPow X (F.pull y) k := by
  induction k with
  | zero => exact F.pull_one
  | succ k ih => simp only [ringPow, F.pull_mul, ih]

theorem degree_formula (m : Nat) (X Y : ProjIntersectionRing m)
    (F : FiniteProjMorphism X Y) :
    (F.mapDeg : Int) * projDeg Y = (natPow F.polyDeg m : Int) * projDeg X := by
  have h := congrArg Y.degInt (F.proj_formula X.one (ringPow Y Y.H m))
  simp only [X.one_mul, F.degInt_push, F.push_one, Y.natSmul_mul, Y.one_mul,
    Y.degInt_natSmul, pull_power, F.pull_H, degree_power_smul] at h
  exact h.symm

theorem pow_eq (d k : Nat) : natPow d k = d ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natPow, ih, pow_succ, Nat.mul_comm]

theorem binom_zero_of_lt (n i : Nat) (h : n < i) : binom n i = 0 := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i => rfl
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i => rw [binom, ih i (by omega), ih (i + 1) (by omega)]

theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, binom_zero_of_lt n (n + 1) (by omega)]

theorem segre_coeff (a b k : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    segrePow a b k i j = if i.val + j.val = k then (binom k i.val : Int) else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [segrePow, prodOne, Nat.add_eq_zero_iff]
    split <;> simp_all [binom]
  | succ k ih =>
    simp only [segrePow, prodAdd, mulH1, mulH2]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [dif_pos hi, dif_pos hj, hi, hj]
    · simp only [dif_pos hi, dif_neg hj, ih, Fin.val_mk, zero_add]
      by_cases h : i.val + j.val = k + 1
      · have hprev : i.val + (j.val - 1) = k := by omega
        rw [if_pos h, if_pos hprev]
        simp [hi, binom]
      · have hprev : i.val + (j.val - 1) ≠ k := by omega
        rw [if_neg h, if_neg hprev]
    · simp only [dif_neg hi, dif_pos hj, ih, Fin.val_mk, add_zero]
      by_cases h : i.val + j.val = k + 1
      · have hprev : i.val - 1 + j.val = k := by omega
        rw [if_pos h, if_pos hprev]
        have hei : i.val = k + 1 := by omega
        simp [hei, binom_diag]
      · have hprev : i.val - 1 + j.val ≠ k := by omega
        rw [if_neg h, if_neg hprev]
    · simp only [dif_neg hi, dif_neg hj, ih, Fin.val_mk]
      by_cases h : i.val + j.val = k + 1
      · have hl : i.val - 1 + j.val = k := by omega
        have hr : i.val + (j.val - 1) = k := by omega
        rw [if_pos h, if_pos hl, if_pos hr]
        have hei : i.val - 1 + 1 = i.val := by omega
        conv_rhs => rw [← hei]
        simp only [binom, Nat.cast_add, hei]
      · have hl : i.val - 1 + j.val ≠ k := by omega
        have hr : i.val + (j.val - 1) ≠ k := by omega
        simp only [if_neg h, if_neg hl, if_neg hr, zero_add]

theorem sum_sq (k : Nat) (f : Fin k → Int) :
    let s := sumInt k (fun i => f i * f i)
    0 ≤ s ∧ ((∃ i, f i ≠ 0) → 0 < s) := by
  induction k with
  | zero =>
    refine ⟨by simp [sumInt], ?_⟩
    rintro ⟨i, _⟩
    exact i.elim0
  | succ k ih =>
    simp only [sumInt]
    have hs := ih (fun i => f i.succ)
    have hfirst := mul_self_nonneg (f 0)
    refine ⟨add_nonneg hfirst hs.1, ?_⟩
    rintro ⟨i, hi⟩
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · intro h0
      exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) hs.1
    · exact add_pos_of_nonneg_of_pos hfirst (hs.2 ⟨j, hj⟩)

end OMA.P_mo_22448

open OMA.P_mo_22448

theorem OMA.solution : type_of% @OMA.S_mo_22448.main := by
  refine ⟨degree_formula, ?_, ?_, segre_coeff, ?_, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro m X Y F hX hY
    have h := degree_formula m X Y F
    rw [hX, hY, mul_one, mul_one] at h
    have hm : F.mapDeg = natPow F.polyDeg m := by exact_mod_cast h
    refine ⟨hm, fun hd hp => ?_⟩
    rw [hm, pow_eq]
    simpa only [pow_one] using
      (pow_lt_pow_right₀ (a := F.polyDeg) (show 1 < F.polyDeg by omega) (show 1 < m by omega))
  · intro m X Y F h
    simpa [h] using degree_formula m X Y F
  · intro a b
    simp [prodDegInt, segre_coeff]
  · intro k d f
    have hs := sum_sq k f
    exact ⟨sub_le_self _ hs.1, fun h => sub_lt_self _ (hs.2 h)⟩
  · refine ⟨?_, by decide⟩
    intro x y z
    dsimp [cremonaMap]
    exact ⟨by ring, by ring, by ring⟩
