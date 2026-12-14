import OMAStatements.S_mo_386231
import Mathlib.Tactic

namespace OMA.S_mo_386231

open Matrix

private def evaluation {K : Type*} [Field K] {δ s : ℕ} (a b : Fin s → K)
    (r : Interior δ) (j : Fin s) : K :=
  a j ^ (r.1.val - (r.2.val + 1)) * b j ^ r.2.val

private def leftFactor {K : Type*} [Field K] {δ s : ℕ} (a b : Fin s → K) :
    Matrix (Boundary δ ⊕ Interior δ) (Boundary δ ⊕ Fin s) K :=
  fun i j => match i, j with
  | .inl r, .inl k => if r = k then 1 else 0
  | .inr r, .inr k => evaluation a b r k
  | _, _ => 0

private def rightFactor {K : Type*} [Field K] {δ s : ℕ} (a b : Fin s → K) :
    Matrix (Boundary δ ⊕ Fin s) (Bool × Fin s) K :=
  fun i j => match i with
  | .inl r => boundary δ s a b r j
  | .inr k => if k = j.2 then (if j.1 then a k else b k) else 0

/-- The interior column blocks differ only by scalar factors at each evaluation point. -/
private theorem factors {K : Type*} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    stacked δ s a b = leftFactor (δ := δ) a b * rightFactor a b := by
  ext i j
  cases i with
  | inl r =>
      change boundary δ s a b r j = (leftFactor (δ := δ) a b * rightFactor (δ := δ) a b) (.inl r) j
      simp [Matrix.mul_apply, Fintype.sum_sum_type, leftFactor, rightFactor, ite_mul]
  | inr r =>
      change interior δ s a b r j = (leftFactor (δ := δ) a b * rightFactor (δ := δ) a b) (.inr r) j
      have hr : r.1.val - r.2.val = (r.1.val - (r.2.val + 1)) + 1 := by
        have h := r.2.isLt
        omega
      rcases j with ⟨flag,j⟩
      cases flag <;>
        simp [interior, Matrix.mul_apply, Fintype.sum_sum_type, leftFactor, rightFactor, mul_ite,
          evaluation, hr, pow_succ] <;> ring

private theorem rank_bound {K : Type*} [Field K] (δ s : ℕ) (a b : Fin s → K) :
    (stacked δ s a b).rank ≤ (δ + 1) * 2 + s := by
  rw [factors]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (leftFactor (δ := δ) a b).rank_le_card_width)

end OMA.S_mo_386231

open Matrix OMA.S_mo_386231 in
theorem OMA.solution : type_of% @OMA.S_mo_386231.main := by
  intro K _
  constructor
  · intro a b
    have h := rank_bound 5 13 a b
    omega
  · intro a b
    have h := rank_bound 5 14 a b
    omega
