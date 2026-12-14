import OMAStatements.S_arxiv_2105_06043
import Mathlib
open Finset OMA.S_arxiv_2105_06043

private def ker {S L : Type} [DecidableEq S] [DecidableEq L] (v : S → ℝ) (A : Finset L) (i : L) (x y : S) := if i ∈ A then (if y = x then 1 else 0) else v y

private lemma expandK {S L : Type} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L] (v : S → ℝ) (A : Finset L) (f : (L → S) → ℝ) (x : L → S) : condExp v A f x = ∑ y, f y * ∏ i, ker v A i (x i) (y i) := by
  classical
  rw [condExp, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : ∀ i ∈ A, y i = x i
  · rw [if_pos h]
    congr 1
    have he : Aᶜ = univ.filter (fun i => i ∉ A) := by ext; simp
    rw [he, Finset.prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [ker, hi, h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,hn⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [ker,hi,hn]), mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043.main := by
  classical
  intro S L _ _ _ _ v _ hv A B f
  funext x
  simp only [expandK, sum_mul, mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, ← Fintype.prod_sum (fun i (t : S) => ker v B i t (z i) * ker v A i (x i) t)]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ker, ha, hb, mul_ite, ite_mul, ← mul_sum, hv]
