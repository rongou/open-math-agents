import OMAReductions.R_oeis_a007299_R2

/-!
Reduction oeis-a007299.R2.H2.R1 of the unbounded tail H2 of oeis-a007299.R2.
Proves `hadamard_to_code` (normalizing column 0 of any order-4*index Hadamard matrix
to obtain a binary code of length 4*index - 1 with pairwise Hamming distance at least
2*index), and splits the remaining odd non-Paley indices above 500 into bounded
(501..2000), intermediate (2001..10000), and asymptotic (> 10000) Hadamard matrix
subproblems H1, H2, H3.
-/

namespace OMA.R_oeis_a007299_R2_H2_R1

open Finset Matrix OMA.S_oeis_a007299 OMA.R_oeis_a007299_R2

section Helpers

private lemma hadamard_to_code {index : ℕ} (hpos : 0 < index)
    (hmat : ∃ table : Matrix (Fin (4 * index)) (Fin (4 * index)) ℤ, IsHadamardMatrix table) :
    ∃ code : Fin (4 * index) → Fin (4 * index - 1) → Bool,
      ∀ left right, left ≠ right →
        2 * index ≤ (univ.filter fun col => code left col ≠ code right col).card := by
  classical
  rcases hmat with ⟨table, hsigns, hgram⟩
  have h4 : 0 < 4 * index := by omega
  let col0 : Fin (4 * index) := ⟨0, h4⟩
  let s : Fin (4 * index) → ℤ := fun row => table row col0
  have hs_pm : ∀ row, s row = 1 ∨ s row = -1 := fun row => hsigns row col0
  have hs_sq : ∀ row, s row * s row = 1 := fun row => by
    rcases hs_pm row with h | h <;> rw [h] <;> norm_num
  let normTable : Matrix (Fin (4 * index)) (Fin (4 * index)) ℤ :=
    fun row col => s row * table row col
  have hnorm_pm : ∀ row col, normTable row col = 1 ∨ normTable row col = -1 := by
    intro row col
    rcases hs_pm row with h | h <;> rcases hsigns row col with hc | hc <;>
      simp [normTable, h, hc]
  have hnorm_col0 : ∀ row, normTable row col0 = 1 := fun row => hs_sq row
  have hnorm_orth : ∀ left right, left ≠ right →
      ∑ col : Fin (4 * index), normTable left col * normTable right col = 0 := by
    intro left right hne
    have hdot : (∑ col : Fin (4 * index), table left col * table right col) = 0 := by
      have h := congrFun (congrFun hgram left) right
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
      simpa [Matrix.transpose_apply, hne] using h
    calc
      ∑ col : Fin (4 * index), normTable left col * normTable right col
          = ∑ col : Fin (4 * index), (s left * s right) * (table left col * table right col) := by
            refine Finset.sum_congr rfl fun col _ => ?_
            dsimp only [normTable]; ring
      _ = (s left * s right) * ∑ col : Fin (4 * index), table left col * table right col := by
            rw [← Finset.mul_sum]
      _ = 0 := by rw [hdot, mul_zero]
  have heq : 4 * index - 1 + 1 = 4 * index := by omega
  let e : Fin (4 * index - 1 + 1) ≃ Fin (4 * index) := finCongr heq
  have he0 : e 0 = col0 := by ext; rfl
  let code : Fin (4 * index) → Fin (4 * index - 1) → Bool :=
    fun row col => decide (normTable row (e col.succ) = -1)
  refine ⟨code, fun left right hne => ?_⟩
  have horth := hnorm_orth left right hne
  rw [← Equiv.sum_comp e (fun k => normTable left k * normTable right k), Fin.sum_univ_succ] at horth
  rw [he0, hnorm_col0 left, hnorm_col0 right, mul_one] at horth
  have hterm : ∀ col : Fin (4 * index - 1),
      normTable left (e col.succ) * normTable right (e col.succ) =
        1 - 2 * (if code left col ≠ code right col then (1 : ℤ) else 0) := by
    intro col
    rcases hnorm_pm left (e col.succ) with hl | hl <;>
      rcases hnorm_pm right (e col.succ) with hr | hr <;>
      simp [code, hl, hr]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at horth
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_boole] at horth
  omega

end Helpers

def H1 : Prop := ∀ index : Fin 2001, 500 < index.val → Odd index.val →
  ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
  ∃ table : Matrix (Fin (4 * index.val)) (Fin (4 * index.val)) ℤ, IsHadamardMatrix table

def H2 : Prop := ∀ index : Fin 10001, 2000 < index.val → Odd index.val →
  ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
  ∃ table : Matrix (Fin (4 * index.val)) (Fin (4 * index.val)) ℤ, IsHadamardMatrix table

def H3 : Prop := ∀ index : ℕ, 10000 < index → Odd index →
  ¬ IsPrimePow (4 * index - 1) → ¬ IsPrimePow (2 * index - 1) →
  ∃ table : Matrix (Fin (4 * index)) (Fin (4 * index)) ℤ, IsHadamardMatrix table

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007299_R2.H2 := by
  intro h1 h2 h3 index hgt hodd hnp4 hnp2
  apply hadamard_to_code (by omega)
  by_cases h2000 : index ≤ 2000
  · exact h1 ⟨index, by omega⟩ (by dsimp only; omega) hodd hnp4 hnp2
  by_cases h10000 : index ≤ 10000
  · exact h2 ⟨index, by omega⟩ (by dsimp only; omega) hodd hnp4 hnp2
  exact h3 index (by omega) hodd hnp4 hnp2

end OMA.R_oeis_a007299_R2_H2_R1
