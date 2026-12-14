import OMAReductions.R_Erdos710_erdos_710_variants_lower_bound_R1
import Mathlib
open Erdos710 Finset

theorem OMA.solution : OMA.R_Erdos710_erdos_710_variants_lower_bound_R1.H2 := by
  intro m y B h
  by_contra! htop; unfold f at htop
  obtain ⟨a, ainj, ha⟩ := Nat.sInf_mem (s := {L | Erdos711.HasDivisibleDistinctTuple m m L}) ⟨_, hasDivisibleDistinctTuple_sq m⟩
  refine h.not_ge (card_le_card_of_injOn (fun d => if h : d - 1 < m then a ⟨d-1, h⟩ else 0) (fun d hd => ?_) fun d hd e he hde => ?_)
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hd
    obtain ⟨hl, hu, q, hq⟩ := ha ⟨d-1, by omega⟩
    simp only [show d - 1 < m by omega, dif_pos, show d - 1 + 1 = d by omega] at hq ⊢
    rcases q.eq_zero_or_pos with rfl | hq0
    · simp_all
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨hl, by omega⟩, hq ▸ Nat.mul_mem_smoothNumbers hd.2.1 (Nat.mem_smoothNumbers_of_lt hq0 (Nat.lt_of_mul_lt_mul_left (a := d) ?_))⟩
    linarith
  · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hd he
    simp only [show d - 1 < m by omega, show e - 1 < m by omega, dif_pos] at hde
    have := Fin.mk.inj_iff.1 (ainj hde)
    omega
