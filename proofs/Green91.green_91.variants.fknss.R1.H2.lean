import OMAReductions.R_Green91_green_91_variants_fknss_R1
import Mathlib

open Filter in
-- P k n ≥ 1 - 1/k from n ≥ N k on; take k n = the largest k with N k + k ≤ n.
theorem OMA.solution : OMA.R_Green91_green_91_variants_fknss_R1.H2 := by
  intro P hP
  choose N hN using fun k => eventually_atTop.1 ((ENNReal.tendsto_nhds ENNReal.one_ne_top).1 (hP k)
    (k : ENNReal)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)))
  let kk n := Nat.findGreatest (fun k => N k + k ≤ n) n
  have hkg {K n} (h : N K + K ≤ n) : K ≤ kk n := Nat.le_findGreatest (by omega) h
  refine ⟨kk, tendsto_atTop_atTop.2 fun K => ⟨N K + K, fun _ => hkg⟩,
    (ENNReal.tendsto_nhds ENNReal.one_ne_top).2 fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  filter_upwards [eventually_ge_atTop (N K + K)] with n hn
  have hk : N (kk n) + kk n ≤ n := Nat.findGreatest_spec (P := fun k => N k + k ≤ n) (by omega) hn
  have hin := hN (kk n) n (by omega)
  have e : ((kk n : ENNReal))⁻¹ ≤ ε := (ENNReal.inv_le_inv.2 (by exact_mod_cast hkg hn)).trans hK.le
  exact ⟨(tsub_le_tsub_left e 1).trans hin.1, hin.2.trans (add_le_add_right e 1)⟩
