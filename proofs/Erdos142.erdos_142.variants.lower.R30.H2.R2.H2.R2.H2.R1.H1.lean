import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1.H1 := by
  intro N q hN f
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact (f 0).elim0
  · have hmaps : ∀ a ∈ Finset.range N, f a ∈ (Finset.univ : Finset (Fin q)) :=
      fun a _ => Finset.mem_univ _
    have hn : (Finset.univ : Finset (Fin q)).card * ((N - 1) / q) < (Finset.range N).card := by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_range]
      have hle := Nat.mul_div_le (N - 1) q
      first
        | exact lt_of_le_of_lt hle (Nat.sub_lt hN Nat.one_pos)
        | omega
    obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hn
    have h1 := Nat.lt_mul_div_succ (N - 1) hq
    have h2 := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hy)
    have h3 := lt_of_lt_of_le h1 h2
    refine ⟨y, (Finset.range N).filter (fun x => f x = y), Finset.filter_subset _ _,
      fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
    first
      | exact Nat.le_of_pred_lt h3
      | omega
