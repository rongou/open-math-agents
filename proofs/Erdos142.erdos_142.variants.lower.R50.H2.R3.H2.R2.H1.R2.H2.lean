import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R50.H2.R3.H2.R2.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R50.H2.R3.H2.R2.H1.R2
-- Credit: @MatEE404
-- H2 := some colour class of a q-colouring of [1, M] has at least M / q elements.
-- Proof: pigeonhole; the q fibres partition [1, M], so if every fibre had q * size < M,
-- summing over the q colours would give q * M < q * M.

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2.H2 := by
  intro M q f
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact (f 0).elim0
  by_contra h
  push_neg at h
  have hsum : ∑ c : Fin q, ((Icc 1 M).filter fun n => f n = c).card = (Icc 1 M).card :=
    (card_eq_sum_card_fiberwise (by intro x _; exact mem_univ (f x))).symm
  have hlt : ∑ c : Fin q, q * ((Icc 1 M).filter fun n => f n = c).card < ∑ _c : Fin q, M :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hq⟩, mem_univ _⟩ (fun c _ => h c)
  rw [← Finset.mul_sum, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.card_Icc] at hlt
  simp at hlt
