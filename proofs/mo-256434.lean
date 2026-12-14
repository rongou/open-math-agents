import OMAStatements.S_mo_256434

open OMA.S_mo_256434
open Matrix
open scoped Classical

namespace OMA.P_mo_256434

lemma extend_value {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι K) (B : Border ι K) (b : Matrix ι Unit K) :
    (extend T B).value b = B.value (T * b) := by
  letI := B.ft
  letI := B.de
  unfold Border.value
  have hM : (extend T B).A + (extend T B).L * b * (extend T B).R =
      fromBlocks 1 (b * B.R) (-(B.L * T)) B.A := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [extend, Matrix.mul_apply, Matrix.one_apply]
  rw [hM, det_fromBlocks_one₁₁]
  simp only [Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]

lemma blocks_value {K : Type} [Field K] (d : YoungDiagram) (q t : K) :
    ∀ (xs : List K) (b : Matrix (Shape d) Unit K),
      (blocks d q t xs).value b = ∑ u : Shape d, b u () * skewP q t xs u
  | [], b => by
    dsimp only [Border.value, blocks]
    rw [Matrix.det_unique]
    simp [skewP, Matrix.mul_apply]
  | x :: xs, b => by
    change (extend (of fun v u => strip q t x u v) (blocks d q t xs)).value b = _
    rw [extend_value, blocks_value d q t xs]
    simp only [skewP, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring

end OMA.P_mo_256434

theorem OMA.solution : type_of% @OMA.S_mo_256434.main := by
  intro F _ q t outer inner
  have h : ∀ xs : List F, skewP q t xs inner = formula q t xs inner := by
    intro xs
    unfold formula
    rw [OMA.P_mo_256434.blocks_value]
    simp
  exact ⟨h, fun n => h (principal t n)⟩
