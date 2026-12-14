import OMAStatements.S_mo_416529
open Finset

namespace OMA.S_mo_416529

lemma s1 : samples Bool 1 = {{false}, {true}} := by
  ext S
  simp only [samples, mem_filter, mem_univ, true_and, mem_insert,
    mem_singleton, card_eq_one]
  constructor
  · rintro ⟨a, rfl⟩
    cases a <;> simp
  · rintro (rfl | rfl) <;> simp

lemma s2 : samples Bool 2 = {univ} := by
  ext S
  simp only [samples, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    apply eq_univ_of_card
    simpa using h
  · rintro rfl; simp

end OMA.S_mo_416529

open OMA.S_mo_416529 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416529.main) := by
  intro h
  have h1 := s1
  have h2 := s2
  have := h Bool 1 (1/2) (fun u => if u then 1 else 0)
    (fun S u => if u ∈ S then 1 else 0) (fun S u => if u = true then 1 else 0)
    (by norm_num) (by simp) (by norm_num) (by norm_num)
    (by intro u; cases u <;> simp)
    (by
      intro S hS
      rw [h1] at hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl <;> simp)
    (by
      intro S hS
      refine ⟨fun u => by split_ifs <;> norm_num, by simp⟩)
    (by
      simp only [successMass, h1]
      rw [sum_pair (by simp)]
      simp [goodBest, Fintype.sum_bool]
      norm_num)
    (by
      simp only [successMass, h2]
      have hg : goodHalf Bool (fun u => if u then (1:ℝ) else 0) 1 univ true := by
        refine ⟨mem_univ _, ?_⟩
        have : (univ.filter (fun v : Bool => v ≠ true ∧
            (fun u : Bool => if u then (1:ℝ) else 0) v ≤
            (fun u : Bool => if u then (1:ℝ) else 0) true)) = {false} := by
          ext v; cases v <;> simp
        rw [this]; simp
      rw [sum_singleton, Fintype.sum_bool, if_pos hg]
      have hf : ¬ goodHalf Bool (fun u => if u then (1:ℝ) else 0) 1 univ false := by
        intro hh
        have := hh.2
        have e : (univ.filter (fun v : Bool => v ≠ false ∧
            (fun u : Bool => if u then (1:ℝ) else 0) v ≤
            (fun u : Bool => if u then (1:ℝ) else 0) false)) = ∅ := by
          ext v; cases v <;> simp
        rw [e] at this; simp at this
      rw [if_neg hf]
      simp)
  simp only [meanOutput, h1, h2] at this
  rw [sum_pair (by simp)] at this
  simp [Fintype.sum_bool] at this
