import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R1.H2 := by
  intro q M hq f
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hb : (Finset.univ : Finset (Fin q)).card • M ≤ ∑ _x ∈ Finset.Icc 1 M, q := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
      Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, Nat.mul_comm]
  obtain ⟨c, -, hc⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := Finset.Icc 1 M) (t := Finset.univ) (f := f) (w := fun _ => q) (b := M)
    (fun a _ => Finset.mem_univ (f a)) hne hb
  refine ⟨(Finset.Icc 1 M).filter (fun x => f x = c), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Finset.sum_const, smul_eq_mul] at hc
    rw [Nat.mul_comm]
    exact hc
  · intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    rw [hx.2, hy.2]
