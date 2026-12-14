import OMAStatements.S_arxiv_2306_07039
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2306_07039

namespace OMA.P_arxiv_2306_07039

open Finset

lemma step (n : ℕ) :
    ∑ i ∈ range (n + 1), (i + 1) * (n + 1 - (i + 1)) =
      ∑ i ∈ range n, (i + 1) * (n - (i + 1)) + ∑ i ∈ range n, (i + 1) := by
  rw [sum_range_succ, Nat.sub_self, Nat.mul_zero, Nat.add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.1 hi
  rw [show n + 1 - (i + 1) = n - (i + 1) + 1 by omega]
  ring

lemma key (n : ℕ) : 2 * (∑ i ∈ range n, (i + 1)) = n * (n + 1) ∧
    6 * (2 * (∑ i ∈ range n, (i + 1) * (n - (i + 1))) + ∑ i ∈ range n, (i + 1)) =
      n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [step, sum_range_succ]
    constructor
    · nlinarith [h1]
    · nlinarith [h1, h2]

end OMA.P_arxiv_2306_07039

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07039.main := by
  intro n q
  rw [← pow_add, ← pow_add]
  congr 1
  obtain ⟨_, h2⟩ := OMA.P_arxiv_2306_07039.key n
  generalize n * (n + 1) * (2 * n + 1) = P at h2 ⊢
  generalize Finset.sum (Finset.range n) (fun i => (i + 1) * (n - (i + 1))) = S at h2 ⊢
  generalize Finset.sum (Finset.range n) (fun i => i + 1) = T at h2 ⊢
  omega
