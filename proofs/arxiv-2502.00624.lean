import OMAStatements.S_arxiv_2502_00624

open Matrix

theorem pow_entry {K : Type} [Field K] {m : ℕ} (L : Matrix (Fin m) (Fin m) K)
    (hL : ∀ i j, i ≤ j → L i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin m, i.val < j.val + k → (L ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero]
    exact Matrix.one_apply_ne (by rintro rfl; omega)
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l ≤ j
    · rw [hL l j hl, mul_zero]
    · rw [ih i l (by omega), zero_mul]

theorem nilp {K : Type} [Field K] {m : ℕ} (L : Matrix (Fin m) (Fin m) K)
    (hL : ∀ i j, i ≤ j → L i j = 0) : L ^ m = 0 := by
  ext i j
  exact pow_entry L hL m i j (by omega)

theorem inv_one_add {K : Type} [Field K] {m : ℕ} (L : Matrix (Fin m) (Fin m) K)
    (hL : ∀ i j, i ≤ j → L i j = 0) :
    (1 + L) * ∑ k ∈ Finset.range m, (-L) ^ k = 1 := by
  have h := mul_geom_sum (-L) m
  have hm : (-L) ^ m = 0 := by
    rw [neg_pow, nilp L hL, mul_zero]
  rw [hm] at h
  have e : (1 + L) = -(-L - 1) := by abel
  rw [e, neg_mul, h]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd D
  have h1 : D * diagonal (fun i => (d i)⁻¹) = 1 := by
    simp only [D, diagonal_mul_diagonal, diagonal_eq_one]
    funext i
    exact mul_inv_cancel₀ (hd i)
  have hDinv : D⁻¹ = diagonal (fun i => (d i)⁻¹) := Matrix.inv_eq_right_inv h1
  have hDD : D * D⁻¹ = 1 := by rw [hDinv, h1]
  have hL' : ∀ i j, i ≤ j → (D⁻¹ * L) i j = 0 := by
    intro i j h
    rw [hDinv, diagonal_mul, hL i j h, mul_zero]
  refine ⟨Matrix.inv_eq_right_inv (inv_one_add L hL), Matrix.inv_eq_right_inv ?_⟩
  have e : D + L = D * (1 + D⁻¹ * L) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + D⁻¹ * L), inv_one_add _ hL', Matrix.one_mul, hDD]
