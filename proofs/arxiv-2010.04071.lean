import OMAStatements.S_arxiv_2010_04071

/-!
Counterexample with `L = 1`: the PLRS defined by `[3]` is `Hₙ = 3ⁿ⁻¹`, i.e. `1, 3, 9, …`.
For `L = 1` the hypothesis only concerns `B_{H,1} = 1 - H₁ = 0 ≥ 0`, but `2` is not a sum of
distinct terms (every term other than `H₁ = 1` exceeds `2`), so the sequence is incomplete;
its first negative Brown's gap is `B_{H,2} = 1 + 1 - 3 = -1`, at term `2 > 2L - 1`.
-/

namespace Arxiv201004071

open Finset OMA.S_arxiv_2010_04071

def H (n : ℕ) : ℕ := 3 ^ (n - 1)

lemma isPLRS : IsPLRS 1 (fun _ => 3) H := by
  refine ⟨one_pos, by decide, by decide, by decide, fun n h1 h2 => by omega, ?_⟩
  intro n hn
  simp only [Icc_self, sum_singleton, H]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ, mul_comm]

lemma gap_ok : ∀ n, 1 ≤ n → n ≤ 1 → 0 ≤ brownGap H n := by
  intro n h1 h2
  obtain rfl : n = 1 := by omega
  simp [brownGap, H]

lemma H_ge (i : ℕ) (hi : 2 ≤ i) : 3 ≤ H i := by
  unfold H
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma not_complete : ¬ IsComplete H := by
  intro h
  obtain ⟨S, hS1, hsum⟩ := h 2 (by decide)
  have hsub : S ⊆ {1} := by
    intro i hi
    by_contra hne
    have h2 : 2 ≤ i := by have := hS1 i hi; simp at hne; omega
    have : H i ≤ ∑ j ∈ S, H j := single_le_sum (fun j _ => zero_le) hi
    have := H_ge i h2
    omega
  have hle : ∑ j ∈ S, H j ≤ H 1 := by
    simpa using sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le)
  have h1 : H 1 = 1 := by decide
  omega

end Arxiv201004071

open Arxiv201004071 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_04071.main) := fun h =>
  not_complete (h 1 (fun _ => 3) H isPLRS gap_ok)
