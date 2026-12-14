import OMAReductions.R_oeis_a059928_R1
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.Associated
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing

/-!
The square factor follows from reciprocity of the Lehmer companion matrix,
as in the arithmetic discussion of Einsiedler, Everest and Ward, “Primes in
sequences associated to polynomials (after Lehmer)” (doi:10.1112/S1461157000000255).

Use the basis with columns B^j e₀ and A B^j e₀ for j=0,…,4, where
B = A + A⁻¹. The verified change of basis puts B into two identical
integer blocks. The recurrence with initial next term B or B+1 gives
the even or odd factorization into a polynomial in B times matrices of
unit absolute determinant. Only the square conclusion is proved here.
-/

namespace OMA.P_oeis_a059928_R1_H1

open Matrix OMA.S_oeis_a059928

private def Ai : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def C : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, 3, -3, 10, 0, 1, -1, 4, -4;
  0, 1, 1, 3, 5, 1, 0, 2, 1, 6;
  0, 1, 1, 4, 5, 0, 1, 1, 3, 5;
  0, 1, 0, 5, 1, 0, 0, 2, 0, 9;
  0, 1, 0, 4, 1, 0, 0, 1, 1, 5;
  0, 1, 0, 3, 0, 0, 0, 1, 0, 5;
  0, 1, -1, 3, -4, 0, 0, 1, -1, 4;
  0, 0, -1, 0, -4, 0, 0, 0, -1, 0;
  0, -1, 0, -3, -1, 0, 0, -1, 0, -4;
  0, -1, 1, -4, 4, 0, 0, -1, 1, -5]

private def Ci : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, -1, 0, 1, 0, -1, 3, -2, 0;
  0, 0, 0, -1, 0, 2, 0, 1, -1, 1;
  0, 0, 0, 0, -1, 0, 3, -5, 3, -1;
  0, 0, 0, 0, 0, -1, 0, -1, 0, -1;
  0, 0, 0, 0, 0, 0, -1, 1, -1, 0;
  0, 1, 0, -1, 0, 1, -3, 2, 0, -2;
  0, 0, 1, 0, -2, 0, -1, 1, -1, -1;
  0, 0, 0, 1, 0, -3, 5, -3, 1, 2;
  0, 0, 0, 0, 1, 0, 1, 0, 1, 1;
  0, 0, 0, 0, 0, 1, -1, 1, 0, 0]

private def D : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -3;
  1, 0, 0, 0, -4;
  0, 1, 0, 0, 5;
  0, 0, 1, 0, 5;
  0, 0, 0, 1, -1]

private def Mi : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-2, -1, -1, -1, -1, -1, -1, -1, -1, -1;
  -3, -3, -2, -2, -2, -2, -2, -2, -2, -2;
  -3, -3, -3, -2, -2, -2, -2, -2, -2, -2;
  -2, -2, -2, -2, -1, -1, -1, -1, -1, -1;
  -1, -1, -1, -1, -1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
  1, 1, 1, 1, 1, 1, 1, 2, 2, 2;
  2, 2, 2, 2, 2, 2, 2, 2, 3, 3;
  2, 2, 2, 2, 2, 2, 2, 2, 2, 3;
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def Pi : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 1, -1, 1, -1, 1, -1, 1, -1, 1;
  -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, -1, 1, -1, 1, -1;
  1, -1, 1, -1, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, -1, 1, -1;
  1, -1, 1, -1, 1, -1, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
  -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]

private def bd : Matrix (Fin 5) (Fin 5) ℤ →+* Matrix (Fin 10) (Fin 10) ℤ where
  toFun T := (Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin 10))
    (Matrix.fromBlocks T 0 0 T)
  map_one' := by rw [← map_one (Matrix.reindexAlgEquiv ℤ ℤ
    (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin 10))]; congr 1; simp
  map_zero' := by rw [← map_zero (Matrix.reindexAlgEquiv ℤ ℤ
    (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin 10))]; congr 1; simp
  map_mul' X Y := by
    rw [← map_mul]
    congr 1
    simp [Matrix.fromBlocks_multiply]
  map_add' X Y := by
    rw [← map_add]
    congr 1
    simp [Matrix.fromBlocks_add]

private theorem bd_det (T : Matrix (Fin 5) (Fin 5) ℤ) : (bd T).det = T.det * T.det := by
  change ((Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin 10))
    (Matrix.fromBlocks T 0 0 T)).det = _
  rw [Matrix.det_reindexAlgEquiv, Matrix.det_fromBlocks_zero₂₁]

-- All constant matrix identities are entrywise integer computations.
private theorem A_Ai : A * Ai = 1 := by decide
private theorem Ai_A : Ai * A = 1 := by decide
private theorem C_Ci : C * Ci = 1 := by decide
private theorem A_Mi : (A - 1) * Mi = 1 := by decide
private theorem A_Pi : (A + 1) * Pi = 1 := by decide
private theorem BC : (A + Ai) * C = C * bd D := by decide

private def seq {R : Type*} [Ring R] (b : R) (even : Bool) : ℕ → R
  | 0 => 1
  | 1 => if even then b else b + 1
  | n + 2 => b * seq b even (n+1) - seq b even n

private theorem map_seq {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (b : R) (e : Bool) (n : ℕ) : f (seq b e n) = seq (f b) e n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => cases e <;> simp [seq]
  | more k ih ih' => simp only [seq, map_sub, map_mul, ih, ih']

private theorem seq_intertwines {R : Type*} [Ring R] {b₁ b₂ c : R}
    (h : b₁ * c = c * b₂) (e : Bool) (n : ℕ) :
    seq b₁ e n * c = c * seq b₂ e n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq]
  | one =>
    cases e
    · simp [seq, add_mul, mul_add, h]
    · simpa [seq] using h
  | more k ih ih' =>
    rw [seq, seq, sub_mul, mul_sub, mul_assoc, ih', ih, ← mul_assoc b₁ c, h, mul_assoc]

private theorem det_seq (e : Bool) (n : ℕ) :
    (seq (A + Ai) e n).det = (seq D e n).det * (seq D e n).det := by
  have h := congrArg Matrix.det (seq_intertwines BC e n)
  rw [Matrix.det_mul, Matrix.det_mul, ← map_seq, bd_det] at h
  have hc : C.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det C_Ci
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at he
    exact zero_ne_one he
  exact mul_right_cancel₀ hc (by simpa only [mul_comm C.det] using h)


private def expBase (e : Bool) : ℕ := if e then 2 else 1

private theorem seq_factor {R : Type*} [Ring R] (a i : R)
    (hi : a * i = 1) (ih : i * a = 1) (e : Bool) (n : ℕ) :
    (a ^ expBase e - 1) * seq (a+i) e n = a ^ (n + expBase e) - i^n := by
  have ha : Commute a (a+i) := (Commute.refl a).add_right
    (show Commute a i from hi.trans ih.symm)
  have hc : Commute (a ^ expBase e - 1) (a+i) :=
    (ha.pow_left _).sub_left (Commute.one_left _)
  induction n using Nat.twoStepInduction with
  | zero => simp [seq]
  | one =>
    cases e
    · simp only [seq, Bool.false_eq_true, if_false, expBase, pow_one]
      noncomm_ring [hi]
    · simp only [seq, if_true, expBase]
      noncomm_ring [hi]
  | more k h₀ h₁ =>
    have ca (j : ℕ) : (a+i) * a^(j+1) = a^(j+2) + a^j := by
      rw [add_mul, ← pow_succ', pow_succ' a j, ← mul_assoc, ih, one_mul]
    have ci (j : ℕ) : (a+i) * i^(j+1) = i^j + i^(j+2) := by
      rw [add_mul, ← pow_succ' i (j+1), pow_succ' i j, ← mul_assoc, hi, one_mul]
    have hsum (j : ℕ) : k + 1 + j = k + j + 1 := by omega
    have hsum' (j : ℕ) : k + 2 + j = k + j + 2 := by omega
    rw [seq, mul_sub, ← mul_assoc (a ^ expBase e - 1) (a+i), hc.eq,
      mul_assoc (a+i), h₀, h₁]
    rw [hsum, hsum', mul_sub, ca, ci]
    noncomm_ring

private theorem powers_inverse {R : Type*} [Ring R] (a i : R)
    (hi : a * i = 1) (n : ℕ) : a^n * i^n = 1 := by
  induction n with
  | zero => simp
  | succ k hk =>
    rw [pow_succ' a k, pow_succ i k, mul_assoc a, ← mul_assoc (a^k), hk, one_mul, hi]

private theorem full_factor (e : Bool) (n : ℕ) :
    A^(n+n+expBase e) - 1 =
      A^n * (A ^ expBase e - 1) * seq (A+Ai) e n := by
  rw [mul_assoc, seq_factor A Ai A_Ai Ai_A, mul_sub, ← pow_add, powers_inverse A Ai A_Ai]
  congr 2
  omega

private theorem natAbs_det_eq_one (P Q : Matrix (Fin 10) (Fin 10) ℤ) (h : P * Q = 1) :
    P.det.natAbs = 1 := by
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at he
  have hu : IsUnit P.det := isUnit_iff_dvd_one.mpr ⟨Q.det, he.symm⟩
  exact Int.isUnit_iff_natAbs_eq.mp hu

private theorem other_det (e : Bool) : (A ^ expBase e - 1).det.natAbs = 1 := by
  cases e
  · simpa [expBase] using natAbs_det_eq_one _ _ A_Mi
  · have he : A^2 - 1 = (A-1) * (A+1) := by noncomm_ring
    simp [expBase, he, Matrix.det_mul, Int.natAbs_mul,
      natAbs_det_eq_one _ _ A_Mi, natAbs_det_eq_one _ _ A_Pi]

theorem main : OMA.R_oeis_a059928_R1.H1 := by
  intro n hn
  have hrep : ∃ (e : Bool) (k : ℕ), n = k+k+expBase e := by
    refine if h : n % 2 = 0 then ⟨true, (n-2)/2, ?_⟩ else ⟨false, n/2, ?_⟩
    · simp only [expBase, if_true]; omega
    · simp only [expBase, Bool.false_eq_true, if_false]; omega
  obtain ⟨e,k,rfl⟩ := hrep
  refine ⟨(seq D e k).det.natAbs, ?_⟩
  rw [a, full_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow, det_seq]
  simp only [Int.natAbs_mul, Int.natAbs_pow, other_det, natAbs_det_eq_one _ _ A_Ai,
    one_pow, mul_one, one_mul]

end OMA.P_oeis_a059928_R1_H1

theorem OMA.solution : OMA.R_oeis_a059928_R1.H1 :=
  OMA.P_oeis_a059928_R1_H1.main
