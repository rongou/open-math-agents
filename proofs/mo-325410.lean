import OMAStatements.S_mo_325410
import Mathlib
open Matrix OMA.S_mo_325410

private lemma rowGramIdentity {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [selected, Matrix.mul_diagonal, conjTranspose_apply, rows]
  symm
  apply Finset.sum_of_injOn e e.injective.injOn (by simp [Set.MapsTo])
  · intro k _ hk
    simp only [Finset.coe_univ, Set.image_univ] at hk
    simp [hk]
  · intro k _
    simp

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  classical
  intro m n e A d C U
  suffices h : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) → C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) * (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det by
    refine ⟨h, fun p hp => ?_⟩
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.finite_range (fun i => (d i : ℂ))).infinite_compl).mono
    intro t ht
    have hn : ∀ i, t ≠ (d i : ℂ) := fun i hi => ht ⟨i, hi.symm⟩
    exact (hp t hn).trans (h t hn).symm
  intro t ht
  let D := diagonal (fun i => t - (d i : ℂ))
  let E := diagonal (fun i => (t - (d i : ℂ))⁻¹)
  have hDE : D * E = 1 := by simp [D,E, diagonal_mul_diagonal, sub_ne_zero.mpr (ht _), ← diagonal_one]
  have hmat : scalar (Fin m) t - C = D - Uᴴ * U := by
    dsimp only [C,U]
    rw [rowGramIdentity]
    have hd : scalar (Fin m) t - diagonal (fun i => (d i : ℂ)) = D := by
      ext i j
      by_cases hh : i = j <;> simp [D, Matrix.scalar_apply, diagonal_apply, hh]
    rw [← hd]
    abel
  rw [Matrix.eval_charpoly, hmat]
  have hf : D - Uᴴ * U = D * (1 - (E * Uᴴ) * U) := by rw [mul_sub, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDE, Matrix.one_mul]
  rw [hf, det_mul, Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc, det_diagonal]
