import OMAStatements.S_mo_230455
import Mathlib

open Matrix OMA.S_mo_230455
open scoped BigOperators

private lemma match_cost {n : ℕ} (W C : Matrix (Fin n) (Fin n) ℝ) (h : W ∈ doublyStochastic ℝ (Fin n)) : ∃ p : Equiv.Perm (Fin n), ∑ i, C i (p i) ≤ ∑ i, ∑ j, W i j * C i j := by
  classical
  let f := fun (X : Matrix (Fin n) (Fin n) ℝ) => ∑ i, ∑ j, X i j * C i j
  have hf : IsLinearMap ℝ f := by
    constructor
    · intro x y
      simp [f, add_mul, Finset.sum_add_distrib]
    · intro a x
      simp [f, Finset.mul_sum, mul_assoc]
  by_contra! hn
  have hs : {x | ∃ p : Equiv.Perm (Fin n), p.permMatrix ℝ = x} ⊆ {x | f W < f x} := by
    rintro _ ⟨p,rfl⟩
    simpa [f, Equiv.Perm.permMatrix, PEquiv.toMatrix, ite_mul] using hn p
  have hh := convexHull_min hs (convex_halfSpace_gt hf (f W))
  rw [← doublyStochastic_eq_convexHull_permMatrix] at hh
  have hlt : f W < f W := hh h
  exact (lt_irrefl _ hlt)

private lemma frob_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (frobeniusSq A : ℂ) = (A * Aᴴ).trace := by
  simp [frobeniusSq, Matrix.trace, Matrix.mul_apply, Complex.sq_norm, ← Complex.mul_conj, Complex.star_def]

private lemma row_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ha : A * Aᴴ = 1) (i : Fin n) : ∑ j, ‖A i j‖ ^ 2 = 1 := by
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) ha
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply, Complex.sq_norm, ← Complex.mul_conj, Complex.star_def] using e

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := by
  intro n U V l v hU hV
  let T := Uᴴ * V
  have hT : T * Tᴴ = 1 := by simp [T, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV.2, hU.1]
  have hTs : Tᴴ * T = 1 := by simp [T, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU.2, hV.1]
  let W : Matrix (Fin n) (Fin n) ℝ := fun i j => ‖T i j‖ ^ 2
  have hw : W ∈ doublyStochastic ℝ (Fin n) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => sq_nonneg _, row_sq T hT, ?_⟩
    intro j
    simpa [W] using row_sq Tᴴ (by simpa using hTs) j
  obtain ⟨p,hp⟩ := match_cost W (fun i j => ‖l i - v j‖ ^ 2) hw
  refine ⟨p,hp.trans (le_of_eq ?_)⟩
  let A := U * diagonal l * Uᴴ - V * diagonal v * Vᴴ
  let B := diagonal l * T - T * diagonal v
  have hb : Uᴴ * A * V = B := by
    simp [A, B, T, mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, ← Matrix.mul_assoc Vᴴ V, hU.1, hV.1]
  have he : frobeniusSq B = frobeniusSq A := by
    apply Complex.ofReal_injective
    rw [frob_trace, frob_trace, ← hb]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV.2, one_mul]
    rw [Matrix.trace_mul_comm Uᴴ]
    simp [Matrix.mul_assoc, hU.2]
  rw [← show frobeniusSq A = _ from rfl, ← he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [B, W, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (T i j) (v j), ← sub_mul, mul_pow, mul_comm]
