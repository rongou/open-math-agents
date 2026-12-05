import OMAStatements.S_mo_312483
import Mathlib

open Matrix

theorem OMA.dual_iff_aux {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (y : Fin d → ℤ) :
    OMA.S_mo_312483.dualLattice A y ↔ ∀ k, 0 ≤ (y ᵥ* A) k := by
  have key : (fun i => (y i : ℝ)) ᵥ* OMA.S_mo_312483.realMatrix A =
      fun k => (((y ᵥ* A) k : ℤ) : ℝ) := by
    funext k
    simp [Matrix.vecMul, dotProduct, OMA.S_mo_312483.realMatrix]
  constructor
  · intro h k
    have h1 := h (Pi.single k 1) (by
      intro i
      by_cases hik : i = k <;> simp [hik])
    rw [Matrix.dotProduct_mulVec, key, dotProduct_single_one] at h1
    exact_mod_cast h1
  · intro h x hx
    rw [Matrix.dotProduct_mulVec, key]
    refine Finset.sum_nonneg (fun k _ => mul_nonneg ?_ (hx k))
    show (0 : ℝ) ≤ (((y ᵥ* A) k : ℤ) : ℝ)
    exact_mod_cast h k

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  have hrow : ∀ j, (B j) ᵥ* A = (1 : Matrix (Fin d) (Fin d) ℤ) j := by
    intro j
    have h0 : (B j) ᵥ* A = (B * A) j := rfl
    rw [h0, hBA]
  refine ⟨fun j => B j, A *ᵥ 1, ?_, ?_⟩
  · intro j
    constructor
    · rw [OMA.dual_iff_aux]
      intro k
      rw [hrow, Matrix.one_apply]
      split_ifs <;> norm_num
    · show (A *ᵥ 1) ⬝ᵥ B j = 1
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, hrow]
      simp [dotProduct, Matrix.one_apply]
  · intro y
    rw [OMA.dual_iff_aux]
    constructor
    · intro h
      have hc : (fun j => (((y ᵥ* A) j).toNat : ℤ)) = y ᵥ* A := by
        funext j
        exact Int.toNat_of_nonneg (h j)
      have hsum : ∑ j, (((y ᵥ* A) j).toNat : ℤ) • B j = y := by
        rw [← Matrix.vecMul_eq_sum, hc, Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
      exact ⟨fun j => ((y ᵥ* A) j).toNat, hsum.symm⟩
    · rintro ⟨c, rfl⟩ k
      have hsum : ∑ j, (c j : ℤ) • B j = (fun j => (c j : ℤ)) ᵥ* B := by
        rw [Matrix.vecMul_eq_sum]
      rw [hsum, Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]
      exact Int.natCast_nonneg _
