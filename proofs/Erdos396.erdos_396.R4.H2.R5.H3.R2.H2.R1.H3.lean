import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R5.H3.R2.H2.R1.H3: Kummer: the lowest base-p digit of q carries when doubled
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R1.H3 := by
  intro p q hp hle
  haveI := Fact.mk hp
  have hq : q % p ≤ q := Nat.mod_le q p
  have hlog : 0 < Nat.log p (2 * q) := Nat.log_pos hp.one_lt (by omega)
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (p := p) (n := 2 * q) (k := q) (b := Nat.log p (2 * q) + 1) (by omega) (Nat.lt_succ_self _)]
  refine Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, ?_⟩)
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨le_refl 1, by omega⟩, ?_⟩
  rw [pow_one]
  have e : 2 * q - q = q := by omega
  rw [e]
  omega
