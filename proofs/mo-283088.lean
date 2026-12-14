import OMAStatements.S_mo_283088
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

open OMA.S_mo_283088 Polynomial

namespace OMA.P_mo_283088

abbrev inv (fs : List KodairaFiber) :=
  fs.foldr (fun F acc => invariantRank F + acc) 0

abbrev vert (fs : List KodairaFiber) :=
  fs.foldr (fun F acc => (numComponents F - 1) + acc) 0

lemma counts (fs : List KodairaFiber) :
    additiveCount fs + inv fs = fs.length ∧
    totalFiberEuler fs + inv fs = vert fs + 2 * fs.length := by
  induction fs with
  | nil => decide
  | cons F fs ih =>
    cases F <;>
      simp [additiveCount, inv, totalFiberEuler, vert, invariantRank, numComponents, eulerNum] at * <;>
      omega

lemma fiber (F : KodairaFiber) :
    chiY_fiber F = C (((1 - invariantRank F : ℕ) : ℤ)) +
      C ((numComponents F : ℕ) : ℤ) * X := by
  cases F <;>
    simp [chiY_fiber, chiY_P1, chiY_pt, invariantRank, numComponents, Nat.cast_add,
      C_add, mul_add] <;> ring

lemma naive (fs : List KodairaFiber) :
    chiY_naive fs = C (additiveCount fs : ℤ) +
      C ((totalFiberEuler fs : ℤ) - (additiveCount fs : ℤ)) * X := by
  simp only [chiY_naive, chiY_ellipticCurve, mul_zero, zero_add]
  induction fs with
  | nil => simp [additiveCount, totalFiberEuler]
  | cons F fs ih =>
    rw [List.foldr_cons, ih, fiber]
    change _ = C (((1 - invariantRank F + additiveCount fs : ℕ) : ℤ)) +
      C (((eulerNum F + totalFiberEuler fs : ℕ) : ℤ) -
        ((1 - invariantRank F + additiveCount fs : ℕ) : ℤ)) * X
    simp only [Nat.cast_add, C_add, C_sub]
    have hF : (eulerNum F : ℤ) - ((1 - invariantRank F : ℕ) : ℤ) =
        (numComponents F : ℤ) := by
      cases F <;> simp [eulerNum, invariantRank, numComponents, Nat.cast_add] <;> omega
    rw [← hF, C_sub]
    ring

lemma leray (n : ℕ) (fs : List KodairaFiber) (h : totalFiberEuler fs = 12 * n) :
    chiY_leray n fs = C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
  have balance : (totalFiberEuler fs : ℤ) + (inv fs : ℤ) =
      (vert fs : ℤ) + 2 * (fs.length : ℤ) := by exact_mod_cast (counts fs).2
  rw [h, Nat.cast_mul, Nat.cast_ofNat] at balance
  have hv : (vert fs : ℤ) =
      12 * (n : ℤ) + (inv fs : ℤ) - 2 * (fs.length : ℤ) := by omega
  change chiY_P1 + -chiY_IC_VHS n fs + (X * chiY_P1 + C (vert fs : ℤ) * X) = _
  rw [hv]
  change (1 + X) +
      -(C (-(n : ℤ) + 1) +
        C (2 * (2 - (fs.length : ℤ)) + (inv fs : ℤ) - (-(n : ℤ) + 1) -
          -((n : ℤ) - 2 + 1)) * X + C (-((n : ℤ) - 2 + 1)) * X ^ 2) + _ = _
  simp only [chiY_P1, C_add, C_sub, C_mul, map_neg, map_ofNat, map_one]
  ring

lemma smooth (n : ℕ) (fs : List KodairaFiber) :
    chiYc_smoothLocus n fs =
      (1 - X) * (C (n : ℤ) * (1 - X) - C (additiveCount fs : ℤ)) := by
  have balance : (additiveCount fs : ℤ) + (inv fs : ℤ) = (fs.length : ℤ) := by
    exact_mod_cast (counts fs).1
  have ha : (additiveCount fs : ℤ) = (fs.length : ℤ) - (inv fs : ℤ) := by omega
  rw [ha]
  change ((1 + X) - C (fs.length : ℤ) * 1) * (1 + X) -
      ((C (-(n : ℤ) + 1) +
        C (2 * (2 - (fs.length : ℤ)) + (inv fs : ℤ) - (-(n : ℤ) + 1) -
          -((n : ℤ) - 2 + 1)) * X + C (-((n : ℤ) - 2 + 1)) * X ^ 2) -
        C (inv fs : ℤ) * 1) = _
  simp only [C_add, C_sub, C_mul, map_neg, map_ofNat, map_one]
  ring

lemma monodromy (F : KodairaFiber) :
    matDet (monodromyMatrix F) = 1 ∧
    (match F with
     | .I _ => ∀ v : ℤ × ℤ, matMulVec (monodromyMatrix F) v = v ↔ v.2 = 0
     | _ => ∀ v : ℤ × ℤ, matMulVec (monodromyMatrix F) v = v ↔ v = (0, 0)) := by
  constructor
  · cases F <;> simp [matDet, monodromyMatrix]
  · cases F
    case I m =>
      rintro ⟨x, y⟩
      simp [monodromyMatrix, matMulVec, Prod.mk.injEq, add_eq_left, mul_eq_zero,
        show (m : ℤ) + 1 ≠ 0 by omega]
    case IStar m =>
      rintro ⟨x, y⟩
      simp only [monodromyMatrix, matMulVec, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy⟩
        have : y = 0 := by simp at hy; omega
        subst y
        simp at hx
        exact ⟨by omega, rfl⟩
      · rintro ⟨rfl, rfl⟩
        simp
    all_goals
      rintro ⟨x, y⟩
      simp [monodromyMatrix, matMulVec, Prod.mk.injEq]
      omega

end OMA.P_mo_283088

open OMA.P_mo_283088

theorem OMA.solution : type_of% @OMA.S_mo_283088.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F
    refine ⟨(monodromy F).1, (monodromy F).2, ?_, ?_⟩
    · cases F <;> simp [eulerNum, numComponents, invariantRank, Nat.cast_add] <;> omega
    · rw [fiber]
      cases F <;> simp [eulerNum, numComponents, invariantRank, Nat.cast_add] <;> omega
  · intro n fs h
    rw [leray n fs h]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simp
    · simp <;> ring
    · simp <;> ring
    · intro k hk
      interval_cases k <;> simp [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  · intro n fs h
    dsimp
    rw [smooth, leray n fs h, naive, h]
    push_cast
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [C_sub, C_mul, map_ofNat]
      ring
    · intro hn he
      have hc := congrArg (fun p : Polynomial ℤ => p.coeff 2) he
      simp [C_sub, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at hc
      omega
  · dsimp only
    have hK : totalFiberEuler (List.replicate 24 (.I 0)) = 12 * 2 := by decide
    have hH : totalFiberEuler (List.replicate 12 (.I 0)) = 12 * 1 := by decide
    have hA : additiveCount (List.replicate 24 (.I 0)) = 0 := by decide
    rw [naive, smooth, leray _ _ hK, leray _ _ hH, hK, hH, hA]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [chiY_blowup, chiY_P2, chiY_P1, chiY_pt, C_mul] <;> ring
  · intro n k fs h hn
    rw [leray n fs h, chiY_blowup, chiY_P1, chiY_pt]
    have hb : C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 +
        C (k : ℤ) * (1 + X - 1) =
        C (n : ℤ) + C (10 * (n : ℤ) + (k : ℤ)) * X + C (n : ℤ) * X ^ 2 := by
      rw [C_add]
      ring
    rw [hb, naive]
    refine ⟨rfl, ?_⟩
    intro he
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 2) he
    simp [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at hc
    omega
