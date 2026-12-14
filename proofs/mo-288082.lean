import OMAStatements.S_mo_288082
import Mathlib

open OMA.S_mo_288082
open scoped BigOperators
namespace OMA.P_mo_288082

lemma pure_eq {N : ℕ} {h : WeightTable N} (hp : IsPure h) :
    virtPoincare h = compactPoincare h := by
  funext j
  have hv : virtPoincare h j = (h j j : ℤ) := by
    unfold virtPoincare
    rw [Finset.sum_eq_single j]
    · rw [pow_add, ← mul_pow]
      norm_num
    · intro k _ hk
      simp [hp k j hk]
    · simp
  have hc : compactPoincare h j = (h j j : ℤ) := by
    unfold compactPoincare
    apply Finset.sum_eq_single j
    · intro k _ hk
      simp [hp j k (Ne.symm hk)]
    · simp
  exact hv.trans hc.symm

def defect {N : ℕ} (h : WeightTable N) (k j : Fin (N+1)) : ℤ :=
  ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ)

lemma defect_eq {N : ℕ} (h : WeightTable N) :
    (∑ j, (j.val : ℤ) * (compactPoincare h j - virtPoincare h j)) =
    ∑ k, ∑ j, defect h k j := by
  simp only [defect, compactPoincare, virtPoincare, mul_sub, sub_mul, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_assoc]
  congr 1
  exact Finset.sum_comm

lemma defect_pos {N : ℕ} (h : WeightTable N) (k j : Fin (N+1))
    (hk : j.val < k.val) (hh : h k j ≠ 0) : 0 < defect h k j := by
  unfold defect
  apply mul_pos
  · rcases neg_one_pow_eq_or ℤ (k.val + j.val) with hs | hs <;> rw [hs] <;> omega
  · omega

lemma defect_nonneg {N : ℕ} {h : WeightTable N} (hb : SatisfiesDeligneBound h)
    (k j : Fin (N+1)) : 0 ≤ defect h k j := by
  by_cases he : k = j
  · subst j
    simp [defect, pow_add, ← mul_pow]
  by_cases hh : h k j = 0
  · simp [defect, hh]
  have hk : j.val < k.val := by
    have hne : k.val ≠ j.val := fun hv => he (Fin.ext hv)
    by_contra! H
    exact hh (hb k j (by omega))
  exact (defect_pos h k j hk hh).le

lemma eq_pure {N : ℕ} {h : WeightTable N} (hb : SatisfiesDeligneBound h)
    (he : virtPoincare h = compactPoincare h) : IsPure h := by
  have hz : (∑ k, ∑ j, defect h k j) = 0 := by
    rw [← defect_eq h, he]
    simp
  intro k j hk
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => defect_nonneg hb a b))).mp hz k (Finset.mem_univ k)
  have hz'' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => defect_nonneg hb k b)).mp hz' j (Finset.mem_univ j)
  by_contra hh
  have hne : k.val ≠ j.val := fun hv => hk (Fin.ext hv)
  have hlt : j.val < k.val := by
    by_contra! H
    exact hh (hb k j (by omega))
  exact (ne_of_gt (defect_pos h k j hlt hh)) hz''

lemma compact_diag {N : ℕ} {h : WeightTable N} (hp : IsPure h) (j : Fin (N+1)) :
    compactPoincare h j = (h j j : ℤ) := by
  unfold compactPoincare
  apply Finset.sum_eq_single j
  · intro k _ hk
    simp [hp j k (Ne.symm hk)]
  · simp

lemma paving_pure {r N : ℕ} (d : Fin r → ℕ) : IsPure (affinePavingTable (N := N) d) := by
  intro k j hk
  unfold affinePavingTable
  apply Finset.sum_eq_zero
  intro i _
  have hn : ¬ (k.val = 2 * d i ∧ j.val = 2 * d i) := fun H => hk (Fin.ext (H.1.trans H.2.symm))
  simp [hn]

lemma kunneth_bound {N₁ N₂ : ℕ} {h₁ : WeightTable N₁} {h₂ : WeightTable N₂}
    (hb₁ : SatisfiesDeligneBound h₁) (hb₂ : SatisfiesDeligneBound h₂) :
    SatisfiesDeligneBound (kunnethTable h₁ h₂) := by
  intro k j hj
  unfold kunnethTable
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro c _
  apply Finset.sum_eq_zero; intro d _
  split_ifs with H
  · by_cases ha : a.val < c.val
    · simp [hb₁ a c ha]
    · simp [hb₂ b d (by omega)]
  · rfl

lemma kunneth_pure {N₁ N₂ : ℕ} {h₁ : WeightTable N₁} {h₂ : WeightTable N₂}
    (hp₁ : IsPure h₁) (hp₂ : IsPure h₂) : IsPure (kunnethTable h₁ h₂) := by
  intro k j hj
  unfold kunnethTable
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro c _
  apply Finset.sum_eq_zero; intro d _
  split_ifs with H
  · by_cases ha : a = c
    · subst c
      have hb : b ≠ d := by
        intro e
        subst d
        exact hj (Fin.ext (H.1.symm.trans H.2))
      simp [hp₂ b d hb]
    · simp [hp₁ a c ha]
  · rfl

lemma sum_four_swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℤ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_comm]

lemma kunneth_mul {N₁ N₂ : ℕ} (h₁ : WeightTable N₁) (h₂ : WeightTable N₂) :
    virtPoincare (kunnethTable h₁ h₂) = polyMul (virtPoincare h₁) (virtPoincare h₂) := by
  funext j
  unfold virtPoincare kunnethTable polyMul
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    intro a
    rw [Finset.sum_comm]
    arg 2
    intro b
    rw [Finset.sum_comm]
    arg 2
    intro c
    rw [Finset.sum_comm]
  rw [sum_four_swap]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  by_cases hj : c.val + d.val = j.val
  · simp only [hj, and_true, if_true, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    let k : Fin (N₁ + N₂ + 1) := ⟨a.val+b.val, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hk : a.val + b.val = k.val := rfl
      rw [if_pos hk]
      have he : k.val + j.val = (a.val + c.val) + (b.val + d.val) := by omega
      rw [he, pow_add]
      ring
    · intro l _ hl
      have hn : a.val + b.val ≠ l.val := fun e => hl (Fin.ext e.symm)
      simp [hn]
    · simp
  · simp [hj]

end OMA.P_mo_288082

open OMA.P_mo_288082
theorem OMA.solution : type_of% @OMA.S_mo_288082.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N h
    exact ⟨defect_eq h, fun hb => ⟨eq_pure hb, pure_eq⟩⟩
  · intro d h hp
    rw [pure_eq hp]
  · intro d hd
    dsimp
    rw [pure_eq (paving_pure _)]
    refine ⟨rfl, ?_⟩
    rw [compact_diag (paving_pure _), compact_diag (paving_pure _)]
    simp [affinePavingTable, show d ≠ 0 by omega]
  · intro N₁ N₂ h₁ h₂
    exact ⟨kunneth_bound, kunneth_pure, kunneth_mul h₁ h₂⟩
  · intro r N d
    exact ⟨paving_pure d, pure_eq (paving_pure d)⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold SatisfiesDeligneBound; decide +kernel
    · unfold IsPure; decide +kernel
    · intro e
      have hn : virtPoincare gmTable 0 ≠ compactPoincare gmTable 0 := by decide +kernel
      exact hn (congrFun e 0)
    · decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold SatisfiesDeligneBound; decide +kernel
    · unfold IsPure; decide +kernel
    · intro e
      have hn : virtPoincare nodalCubicTable 0 ≠ compactPoincare nodalCubicTable 0 := by decide +kernel
      exact hn (congrFun e 0)
    · decide +kernel
    · decide +kernel
