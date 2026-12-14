import OMAStatements.S_mo_442590
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

open OMA.S_mo_442590

namespace OMA.P_mo_442590

lemma sum_eq (n : ℕ) (f : Fin n → ℚ) : finSumQ n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, Fin.sum_univ_succ, ih]

abbrev QMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def comm {n : ℕ} (A B : QMat n) : QMat n := A * B - B * A

lemma comm_apply {n : ℕ} (A B : QMat n) (i j : Fin n) :
    comm A B i j = matNBracket A B i j := by
  change (A * B) i j - (B * A) i j = _
  simp only [Matrix.mul_apply, matNBracket, matNMul, sum_eq]

lemma comm_weight {n : ℕ} (H A B : QMat n) (l m : ℚ)
    (ha : comm H A = l • A) (hb : comm H B = m • B) :
    comm H (comm A B) = (l + m) • comm A B := by
  calc
    comm H (comm A B) = comm (comm H A) B + comm A (comm H B) := by
      unfold comm
      noncomm_ring
    _ = (l + m) • comm A B := by
      rw [ha, hb]
      simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub, add_smul]
      abel

lemma contact (f : FPS3) (a b c : ℕ) :
    vfBracket vf1 vf2 f a b c = -dz3 f a b c := by
  cases b <;>
    simp [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3, Nat.cast_succ] <;> ring

end OMA.P_mo_442590

open OMA.P_mo_442590

theorem OMA.solution : type_of% @OMA.S_mo_442590.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      simp [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, sl2X]
    · intro a b
      simp [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, sl2Y]
    · intro a1 a2 b1 b2
      refine ⟨2 * (a2 * b1 - a1 * b2), 0, ?_⟩
      simp [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, mat2Add, sl2X, sl2H] <;> ring_nf <;> simp
    · intro a1 a2 b1 b2
      refine ⟨2 * (a1 * b2 - a2 * b1), 0, ?_⟩
      simp [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, mat2Add, sl2Y, sl2H] <;> ring_nf <;> simp
    · rintro ⟨a, b, h⟩
      have hd := congrArg (fun M : Mat2 => M.1.1) h
      norm_num [mat2Bracket, mat2Mul, mat2Sub, mat2Add, mat2Smul, sl2X, sl2Y] at hd
  · intro n H A B l m ha hb
    have ha' : comm (Matrix.of H) (Matrix.of A) = l • Matrix.of A := by
      funext i j
      exact (comm_apply (Matrix.of H) (Matrix.of A) i j).trans (ha i j)
    have hb' : comm (Matrix.of H) (Matrix.of B) = m • Matrix.of B := by
      funext i j
      exact (comm_apply (Matrix.of H) (Matrix.of B) i j).trans (hb i j)
    refine ⟨?_, add_neg, add_pos, add_nonpos, add_nonneg⟩
    intro i j
    have hAB : comm (Matrix.of A) (Matrix.of B) = Matrix.of (matNBracket A B) := by
      funext i j
      exact comm_apply (Matrix.of A) (Matrix.of B) i j
    have h := comm_weight (Matrix.of H) (Matrix.of A) (Matrix.of B) l m ha' hb'
    rw [hAB] at h
    exact (comm_apply (Matrix.of H) (Matrix.of (matNBracket A B)) i j).symm.trans
      (congrArg (fun M : QMat n => M i j) h)
  · refine ⟨contact, ?_, ?_, ?_⟩
    · intro f a b c
      exact sub_self _
    · intro f a b c
      exact sub_self _
    · rintro ⟨p, q, h⟩
      let z : FPS3 := fun a b c => if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0
      have hz := h z 0 0 0
      rw [contact] at hz
      norm_num [z, fps3Mul, finSumQ, vf1, vf2, dx3, dy3, dz3, mulY3] at hz
  · rintro ⟨phi, hx, hy⟩
    have h1 := congrArg (fun f : FPS2 => f 0 1) hx
    have h0 := congrArg (fun f : FPS2 => f 1 0) hy
    norm_num [dx2, dy2, coordY2] at h1 h0
    rw [h0] at h1
    exact zero_ne_one h1
