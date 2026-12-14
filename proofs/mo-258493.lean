import OMAStatements.S_mo_258493
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w4B

open OMA.S_mo_258493 Polynomial

def toP (q : Polynomial ℤ) : Poly := fun k => q.coeff k

theorem natSum_eq (n : Nat) (f : Nat → Int) : natSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

theorem toP_mul (q r : Polynomial ℤ) : pMul (toP q) (toP r) = toP (q * r) := by
  funext n
  simp only [pMul, natSum_eq, toP, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem toP_one : pConst 1 = toP 1 := by
  funext k
  simp only [pConst, toP, coeff_one]

theorem toP_pow (q : Polynomial ℤ) (n : Nat) : pPow (toP q) n = toP (q ^ n) := by
  induction n with
  | zero => simp [pPow, toP_one]
  | succ n ih => rw [pPow, ih, toP_mul, pow_succ]

theorem toP_C (c : Int) : pConst c = toP (C c) := by
  funext k
  simp only [pConst, toP, coeff_C]

theorem toP_X : pVar = toP X := by
  funext k
  simp only [pVar, toP, coeff_X]
  split_ifs <;> simp_all

theorem toP_sub (q r : Polynomial ℤ) : pSub (toP q) (toP r) = toP (q - r) := by
  funext k; simp [pSub, toP]

theorem toP_add (q r : Polynomial ℤ) : pAdd (toP q) (toP r) = toP (q + r) := by
  funext k; simp [pAdd, toP]

theorem toP_zero : pZero = toP 0 := by
  funext k; simp [pZero, toP]

theorem affine_toP (p : Nat) (a b : Polynomial ℤ) :
    affineInv p (toP a) (toP b) = toP (a ^ p - a * (a - b) ^ (p - 1)) := by
  simp only [affineInv, toP_pow, toP_sub, toP_mul]

theorem pModEq_iff (p : Nat) (q r : Polynomial ℤ) :
    pModEq (p : Int) (toP q) (toP r) ↔
      q.map (Int.castRingHom (ZMod p)) = r.map (Int.castRingHom (ZMod p)) := by
  constructor
  · intro h
    ext k
    simp only [coeff_map, eq_intCast]
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h k
  · intro h k
    show (p : Int) ∣ q.coeff k - r.coeff k
    have := congrArg (fun s => s.coeff k) h
    simp only [coeff_map, eq_intCast] at this
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, this, sub_self]

theorem even_sq_swap {R : Type} [CommRing R] (a b : R) (m : Nat) :
    (a - b) ^ (2 * m) = (b - a) ^ (2 * m) := by
  rw [pow_mul, pow_mul]; congr 1; ring

theorem frob_two {p : Nat} [Fact p.Prime] :
    ((2 : (ZMod p)[X]) - X) ^ p = 2 - X ^ p := by
  rw [sub_pow_char]
  congr 1
  rw [show (2 : (ZMod p)[X]) = 1 + 1 by norm_num, add_pow_char, one_pow]

theorem frob_one {p : Nat} [Fact p.Prime] :
    ((X : (ZMod p)[X]) - 1) ^ p = X ^ p - 1 := by
  rw [sub_pow_char, one_pow]

theorem part3 (p : Nat) (hp : IsPrimeNat p) (hodd : p % 2 = 1) :
    pModEq (p : Int) (affineInv p (pSub (pConst 2) pVar) (pConst 1))
        (affineInv p pVar (pConst 1)) ∧
      affineInv p pVar (pSub (pAdd pVar pVar) (pConst 1)) =
        affineInv p pVar (pConst 1) ∧
      ¬ pModEq (p : Int) (affineInv p pVar (pConst 1)) pZero ∧
      affineInv p (pSub (pConst 2) pVar) (pConst 1) ≠ affineInv p pVar (pConst 1) := by
  have hpr : p.Prime := Nat.prime_def.mpr hp
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have hm : 1 ≤ m := by have := hp.1; omega
  have e : 2 * m + 1 - 1 = 2 * m := by omega
  simp only [toP_C, toP_X, toP_sub, toP_add, affine_toP, e, toP_zero, pModEq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, eq_intCast, Int.cast_ofNat, Int.cast_one, Polynomial.map_ofNat,
      Polynomial.map_one]
    have h1 := frob_two (p := 2 * m + 1)
    have h2 := frob_one (p := 2 * m + 1)
    have h3 : ((2 : (ZMod (2*m+1))[X]) - X - 1) ^ (2 * m) = (X - 1) ^ (2 * m) := by
      rw [even_sq_swap]; congr 1; ring
    rw [h3, h1]
    have h4 : (X - 1 : (ZMod (2*m+1))[X]) * (X - 1) ^ (2 * m) = X ^ (2 * m + 1) - 1 := by
      rw [← h2, pow_succ]; ring
    linear_combination (2 : (ZMod (2*m+1))[X]) * h4
  · congr 1
    have : (X : ℤ[X]) - (X + X - C 1) = C 1 - X := by ring
    rw [this, even_sq_swap]
  · intro h
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_zero, map_one,
      Polynomial.map_one] at h
    have h2 := frob_one (p := 2 * m + 1)
    have h4 : (X - 1 : (ZMod (2*m+1))[X]) * (X - 1) ^ (2 * m) = X ^ (2 * m + 1) - 1 := by
      rw [← h2, pow_succ]; ring
    have h5 : (X : (ZMod (2*m+1))[X]) ^ (2 * m + 1) = X := by
      linear_combination (1 - X : (ZMod (2*m+1))[X]) * h - X * h4
    have := congrArg (fun s => s.coeff 1) h5
    simp only [coeff_X_pow, coeff_X_one] at this
    rw [if_neg (by omega)] at this
    exact zero_ne_one this
  · intro h
    have := congrFun h 0
    simp only [toP, coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at this
    have h8 : (2 : ℤ) ^ 3 ≤ 2 ^ (2 * m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this h8
    omega


theorem part1 (m : Int) :
      mMul (s1 m) (s1 m) = mId ∧
      mMul (s2 m) (s2 m) = mId ∧
      mDet (s1 m) = -1 ∧ mDet (s2 m) = -1 ∧ mDet (cox m) = 1 ∧
      mMul (mMul (s1 m) (cox m)) (s1 m) = mMul (s2 m) (s1 m) ∧
      mMul (cox m) (mMul (s2 m) (s1 m)) = mId ∧
      (∀ v : Int × Int, cartanForm m (actVec (s1 m) v) = cartanForm m v) ∧
      (∀ v : Int × Int, cartanForm m (actVec (s2 m) v) = cartanForm m v) := by
  simp only [mMul, s1, s2, mId, mDet, cox, cartanForm, actVec, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩, by ring,
    by ring, by ring, ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    fun v => by ring, fun v => by ring⟩

theorem cox2_pow (k : Nat) :
    mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int)) := by
  induction k with
  | zero => simp [mPow, mId]
  | succ n ih =>
    rw [mPow, ih]
    simp only [mMul, cox, s1, s2, Prod.mk.injEq]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem part2 :
    ((∀ k : Nat, mPow (cox 2) k = (1 + 2 * (k : Int), -(2 * (k : Int)), 2 * (k : Int), 1 - 2 * (k : Int))) ∧
     (∀ k : Nat, 1 ≤ k → mPow (cox 2) k ≠ mId) ∧
     (matModEq 2 (s1 2) mId ∧ matModEq 2 (s2 2) mId) ∧
     (∀ p : Nat, 3 ≤ p → p % 2 = 1 →
       ∀ k : Nat, matModEq (p : Int) (mPow (cox 2) k) mId ↔ p ∣ k)) := by
  refine ⟨cox2_pow, ?_, ?_, ?_⟩
  · intro k hk h
    rw [cox2_pow, mId] at h
    simp only [Prod.mk.injEq] at h
    omega
  · simp only [matModEq, s1, s2, mId]; decide
  · intro p _ hodd k
    rw [cox2_pow]
    simp only [matModEq, mId]
    obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
    constructor
    · rintro ⟨h1, -⟩
      have h2 : ((2 * r + 1 : Nat) : Int) ∣ (r + 1 : Int) * (1 + 2 * (k : Int) - 1) - (k : Int) * ((2 * r + 1 : Nat) : Int) :=
        dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_left _ _)
      have e : (r + 1 : Int) * (1 + 2 * (k : Int) - 1) - (k : Int) * ((2 * r + 1 : Nat) : Int) = (k : Int) := by
        push_cast; ring
      rw [e] at h2
      exact_mod_cast h2
    · intro h
      have h' : ((2 * r + 1 : Nat) : Int) ∣ (k : Int) := by exact_mod_cast h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (1 + 2 * (k : Int) - 1) = 2 * k by ring]; exact dvd_mul_of_dvd_right h' _
      · rw [show (-(2 * (k : Int)) - 0) = (-2) * k by ring]; exact dvd_mul_of_dvd_right h' _
      · rw [show (2 * (k : Int) - 0) = 2 * k by ring]; exact dvd_mul_of_dvd_right h' _
      · rw [show (1 - 2 * (k : Int) - 1) = (-2) * k by ring]; exact dvd_mul_of_dvd_right h' _

theorem cox3_inv (k : Nat) (hk : 1 ≤ k) :
    ∃ y z : Int, mPow (cox 3) k = (3 * y + z, -y, y, z) ∧ 1 ≤ y ∧ -y ≤ z ∧ z ≤ 0 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨3, -1, by decide, by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨y, z, he, h1, h2, h3⟩ := ih hn
      refine ⟨8 * y + 3 * z, -3 * y - z, ?_, by omega, by omega, by omega⟩
      rw [mPow, he]
      simp only [mMul, cox, s1, s2, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩

theorem part4 :
    ((∀ k : Nat, 1 ≤ k → mPow (cox 3) k ≠ mId) ∧
     (matModEq 3 (mMul (s1 3) (s2 3)) (mMul (s2 3) (s1 3)) ∧
      matModEq 3 (mPow (cox 3) 2) mId ∧ ¬ matModEq 3 (cox 3) mId) ∧
     (matModEq 5 (mPow (cox 3) 5) mId ∧
      ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 5 (mPow (cox 3) k) mId) ∧
     (matModEq 7 (mPow (cox 3) 4) mId ∧
      ∀ k : Nat, 1 ≤ k → k < 4 → ¬ matModEq 7 (mPow (cox 3) k) mId) ∧
     (matModEq 11 (mPow (cox 3) 5) mId ∧
      ∀ k : Nat, 1 ≤ k → k < 5 → ¬ matModEq 11 (mPow (cox 3) k) mId)) := by
  refine ⟨?_, ⟨by unfold matModEq; decide, by unfold matModEq; decide, by unfold matModEq; decide⟩, ⟨by unfold matModEq; decide, ?_⟩, ⟨by unfold matModEq; decide, ?_⟩,
    ⟨by unfold matModEq; decide, ?_⟩⟩
  · intro k hk h
    obtain ⟨y, z, he, h1, -, -⟩ := cox3_inv k hk
    rw [he, mId] at h
    simp only [Prod.mk.injEq] at h
    omega
  · intro k h1 h2; interval_cases k <;> (unfold matModEq; decide)
  · intro k h1 h2; interval_cases k <;> (unfold matModEq; decide)
  · intro k h1 h2; interval_cases k <;> (unfold matModEq; decide)

theorem part5 :
    ((pModEq 3 (pPow (pSub (pConst 3) pVar) 2) (pPow pVar 2) ∧
      pModEq 3 (pPow (pSub (pMul (pConst 3) pVar) (pConst 1)) 2) (pPow (pConst 1) 2) ∧
      pPow (pSub (pConst 3) pVar) 2 ≠ pPow pVar 2) ∧
     ((∀ v : Int × Int, (5 : Int) ∣ (cartanForm 3 v - (v.1 + v.2) * (v.1 + v.2))) ∧
      (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s1 3) v).1 + (actVec (s1 3) v).2 + (v.1 + v.2))) ∧
      (∀ v : Int × Int, (5 : Int) ∣ ((actVec (s2 3) v).1 + (actVec (s2 3) v).2 + (v.1 + v.2))))) := by
  simp only [toP_C, toP_X, toP_sub, toP_mul, toP_pow]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k
    show (3 : Int) ∣ ((C 3 - X) ^ 2 : ℤ[X]).coeff k - (X ^ 2 : ℤ[X]).coeff k
    rw [← coeff_sub, show ((C 3 - X) ^ 2 - X ^ 2 : ℤ[X]) = C 3 * (C 3 - X - X) by ring,
      coeff_C_mul]
    exact dvd_mul_right _ _
  · intro k
    show (3 : Int) ∣ ((C 3 * X - C 1) ^ 2 : ℤ[X]).coeff k - (C 1 ^ 2 : ℤ[X]).coeff k
    rw [← coeff_sub, show ((C 3 * X - C 1) ^ 2 - C 1 ^ 2 : ℤ[X]) =
      C 3 * (C 3 * X ^ 2 - C 1 * X - C 1 * X) by ring, coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    have := congrFun h 0
    simp only [toP, coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_C, eval_X] at this
    norm_num at this
  · intro v; exact ⟨-(v.1 * v.2), by simp only [cartanForm]; ring⟩
  · intro v; exact ⟨v.2, by simp only [actVec, s1]; ring⟩
  · intro v; exact ⟨v.1, by simp only [actVec, s2]; ring⟩

end OMA.X186w4B

theorem OMA.solution : type_of% @OMA.S_mo_258493.main :=
  ⟨OMA.X186w4B.part1, OMA.X186w4B.part2, OMA.X186w4B.part3, OMA.X186w4B.part4,
    OMA.X186w4B.part5⟩
