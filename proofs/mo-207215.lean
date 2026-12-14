import OMAStatements.S_mo_207215
import Mathlib

open OMA.S_mo_207215 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_207215.main := by
  intro d Λ p c C hp hsum hc hC hcov f S T a b
  have hprod : ∀ x, block univ f x = block S f x * block T f x := by
    intro x
    unfold block
    rw [← Real.exp_add]
    congr 1
    rw [add_comm]
    exact (sum_sdiff (f := fun i => f i * bit x i) (subset_univ S)).symm
  have bnd : ∀ (S' : Finset Λ) (x : Λ → Bool),
      low S' f ≤ block S' f x ∧ block S' f x ≤ high S' f := by
    intro S' x
    constructor
    · unfold low block
      apply Real.exp_le_exp.mpr
      apply sum_le_sum
      intro i _
      by_cases h : x i <;> simp [bit, h]
    · unfold high block
      apply Real.exp_le_exp.mpr
      apply sum_le_sum
      intro i _
      by_cases h : x i <;> simp [bit, h]
  have gen : ∀ (X Y : (Λ → Bool) → ℝ) (u v : ℝ), (∀ x, 0 ≤ (X x - u) * (Y x - v)) →
      0 ≤ ∑ x, p x * (X x * Y x) - v * ∑ x, p x * X x - u * ∑ x, p x * Y x + u * v := by
    intro X Y u v h
    have h1 : 0 ≤ ∑ x, p x * ((X x - u) * (Y x - v)) :=
      sum_nonneg (fun x _ => mul_nonneg (hp x) (h x))
    have h2 : ∑ x, p x * ((X x - u) * (Y x - v)) =
        ∑ x, p x * (X x * Y x) - v * ∑ x, p x * X x - u * ∑ x, p x * Y x
          + u * v * ∑ x, p x := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    rw [hsum] at h2
    linarith
  have hE : mean p (block univ f) = ∑ x, p x * (block S f x * block T f x) := by
    unfold mean
    exact sum_congr rfl (fun x _ => by rw [hprod x])
  have ha : a = ∑ x, p x * block S f x := rfl
  have hb : b = ∑ x, p x * block T f x := rfl
  have h1 := gen (block S f) (block T f) (low S f) (low T f)
    (fun x => mul_nonneg (sub_nonneg.2 (bnd S x).1) (sub_nonneg.2 (bnd T x).1))
  have h2 := gen (block S f) (block T f) (high S f) (high T f)
    (fun x => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (bnd S x).2)
      (sub_nonpos.2 (bnd T x).2))
  rw [← ha, ← hb, ← hE] at h1 h2
  by_cases h : (a - low S f) * (b - low T f) ≤ (high S f - a) * (high T f - b)
  · rw [min_eq_left h]; nlinarith [h1]
  · rw [min_eq_right (le_of_not_ge h)]; nlinarith [h2]
