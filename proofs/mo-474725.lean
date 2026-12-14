import OMAStatements.S_mo_474725
import Mathlib

namespace OMA.P_mo_474725

open Finset OMA.S_mo_474725

-- The part of one column below the inner shape has labels 0, 1, and so on.
private def entry (a h r t : ℕ) : ℕ := if r = a + t ∧ r < h then 1 else 0

private theorem rowSum (a h r T : ℕ) :
    (∑ t ∈ range T, entry a h r t) = if a ≤ r ∧ r < h ∧ r - a < T then 1 else 0 := by
  have hentry (t : ℕ) : entry a h r t =
      if t = r - a then (if a ≤ r ∧ r < h then 1 else 0) else 0 := by
    unfold entry
    split_ifs <;> omega
  simp only [hentry, Finset.sum_ite_eq', mem_range]
  split_ifs <;> omega

private theorem colSum (a h R t : ℕ) :
    (∑ r ∈ range R, entry a h r t) = if a + t < R ∧ a + t < h then 1 else 0 := by
  have hentry (r : ℕ) : entry a h r t =
      if r = a + t then (if a + t < h then 1 else 0) else 0 := by
    unfold entry
    split_ifs <;> omega
  simp only [hentry, Finset.sum_ite_eq', mem_range]
  split_ifs <;> omega

private theorem certificateOfSplits {m : ℕ} (h a : Fin m → ℕ) (ha : ∀ j, a j ≤ h j) :
    Certificate (heightSum h) (heightSum a) (heightSum fun j => h j - a j) := by
  let H := Finset.univ.sup h
  have hH (j : Fin m) : h j ≤ H := Finset.le_sup (f := h) (mem_univ j)
  refine ⟨H, H, fun r t => ∑ j, entry (a j) (h j) r t, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hlim
    apply Finset.sum_eq_zero
    intro j _
    have hj := hH j
    unfold entry
    split_ifs <;> omega
  · intro r
    rw [Finset.sum_comm]
    unfold heightSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [rowSum]
    have hj := hH j
    have haj := ha j
    split_ifs <;> omega
  · intro t
    rw [Finset.sum_comm]
    unfold heightSum
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [colSum]
    have hj := hH j
    split_ifs <;> omega
  · intro r t
    rw [Finset.sum_comm (s := range (t + 1)), Finset.sum_comm (s := range t)]
    unfold heightSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [rowSum, rowSum]
    split_ifs <;> omega
  · intro r t
    rw [Finset.sum_comm (s := range (r + 1)), Finset.sum_comm (s := range r)]
    apply Finset.sum_le_sum
    intro j _
    rw [colSum, colSum]
    split_ifs <;> omega

-- A nonzero coefficient in the coproduct comes from some choice of split for each column.
theorem certificateOfCoeff {m : ℕ} (h : Fin m → ℕ) (μ ν : ℕ → ℕ)
    (hc : jackZeroCoeff h μ ν ≠ 0) : Certificate (heightSum h) μ ν := by
  classical
  simp only [jackZeroCoeff, splitColumn, Fintype.prod_sum, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
  have hex : ∃ a : (j : Fin m) → Fin (h j + 1),
      (∑ j, (column (a j).val, column (h j - (a j).val))) = (μ, ν) := by
    by_contra hnone
    apply hc
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun heq => hnone ⟨a, heq⟩)
  obtain ⟨a, heq⟩ := hex
  have hμ : heightSum (fun j => (a j).val) = μ := by
    funext r
    have hr := congrFun (congrArg Prod.fst heq) r
    simpa only [Prod.fst_sum, Finset.sum_apply, heightSum, column] using hr
  have hν : heightSum (fun j => h j - (a j).val) = ν := by
    funext r
    have hr := congrFun (congrArg Prod.snd heq) r
    simpa only [Prod.snd_sum, Finset.sum_apply, heightSum, column] using hr
  rw [← hμ, ← hν]
  exact certificateOfSplits h (fun j => (a j).val) fun j => Nat.le_of_lt_succ (a j).isLt

end OMA.P_mo_474725

theorem OMA.solution : type_of% @OMA.S_mo_474725.main := by
  intro m h μ ν hc
  exact OMA.P_mo_474725.certificateOfCoeff h μ ν hc
