import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1
open Finset

-- Step Erdos677.erdos_677.R2.H2.R2.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1.H1 := by
  intro m n k _ _ hp heq
  obtain ⟨p, pp, hlt, hd⟩ := hp
  rw [heq] at hd
  have hprod : lcmInterval n k ∣ ∏ i ∈ Ioc n (n + k), i := by
    unfold lcmInterval
    apply Finset.lcm_dvd
    intro i hi
    exact dvd_prod_of_mem _ hi
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff pp.prime _).mp (hd.trans hprod)
  have hi' := mem_Ioc.mp hi
  have := Nat.le_of_dvd (by omega) hpi
  omega

