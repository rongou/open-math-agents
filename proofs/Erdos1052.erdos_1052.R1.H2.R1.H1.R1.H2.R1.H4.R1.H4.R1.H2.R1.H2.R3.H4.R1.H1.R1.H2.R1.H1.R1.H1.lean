import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1

/-!
The canonical sibling theorem `odd_sieve_extra` excludes 83 by forcing 997
and then 499 into the prime support (reduction Git blob
`62df27658fd5c07e046fa9f7d20d6fa6e48c7708`). This proof adapts that
certificate as written for the first 83 leaf by sess-20261208-0624-a091
(source Git blob `839523d477e0a68ccd68325a910fbf8e421025ca`).
The binary-divisor lemma is due to @lettucrisp, as credited in the parent.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (fac_one mem_pf odd_dvd seed_dvd single_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1 (two_pow_add_one_dvd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hS _ _ _ h4 _ _ hres
  intros
  have hd : 83 ∣ padicValNat 2 n := by assumption
  exfalso
  have binary : 1 + 2 ^ padicValNat 2 n ∣ n := by
    rw [Nat.add_comm 1]
    exact two_pow_add_one_dvd h (by omega)
  have hq : 997 ∣ n :=
    (by decide +kernel : 997 ∣ 2 ^ (2 * 83) + 1).trans ((seed_dvd h4 (by decide) hd).trans binary)
  have hqmem := mem_pf h.2.ne' (by norm_num : Nat.Prime 997) hq
  have component := single_dvd h hqmem
  rw [fac_one h.2.ne' hS hqmem (by decide) (by decide), pow_one] at component
  have hr : 499 ∣ n := odd_dvd (by decide) ((by decide : 499 ∣ 1 + 997).trans component)
  exact (hres 499 (mem_pf h.2.ne' (by norm_num) hr) (by decide) (by decide)
    (by decide) (by decide)).2 (by decide)
