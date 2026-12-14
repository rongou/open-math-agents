import OMAStatements.S_mo_165782
open Finset

open OMA.S_mo_165782

lemma key (a b : ℕ) (h : a + b = 3) : (a = 1 ∨ b = 0) ↔ ((b : ℕ) : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_165782.main := by
  intro P L _ _ _ _ line h3 H
  unfold IsHyperplane
  apply forall_congr'
  intro l
  simp only [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  have hc := card_filter_add_card_filter_not (s := line l) (fun v => v ∈ H)
  rw [h3 l] at hc
  rw [← filter_mem_eq_inter]
  have hs : line l ⊆ H ↔ ((line l).filter (fun v => v ∉ H)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h x hx; exact not_not.mpr (h hx)
    · intro h x hx; exact not_not.mp (h hx)
  rw [hs]
  exact key _ _ hc
