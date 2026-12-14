import OMAStatements.S_wp_what_is_the_smallest_skewes_s_number
import Mathlib

open OMA.S_wp_what_is_the_smallest_skewes_s_number

theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_smallest_skewes_s_number.main := by
  let S := {x : ℕ | (Nat.primeCounting x : ℝ) > li (x : ℝ)}
  have h : S.Nonempty := by
    refine ⟨2, ?_⟩
    have hv : Nat.primeCounting 2 = 1 := by decide
    change (Nat.primeCounting 2 : ℝ) > li ((2 : ℕ) : ℝ)
    simp [hv, li]
  change (∀ y < sInf S, _) ∧ sInf S ∈ S
  constructor
  · intro y hy
    by_contra! hn
    exact (not_lt_of_ge (Nat.sInf_le (s := S) hn)) hy
  · exact Nat.sInf_mem h
