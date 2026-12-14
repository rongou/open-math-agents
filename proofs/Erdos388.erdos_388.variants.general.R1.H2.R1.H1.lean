import OMAReductions.R_Erdos388_erdos_388_variants_general_R1_H2_R1

-- Credit: @FransDevelopment
-- Shortening of the proof by @dogaozden (#78438).

open Finset in
theorem OMA.solution : OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1.H1 := by
  -- The lower block starts after m and has length k. The upper starts after n and has length l.
  intro a b m k n l _ hb hk _ h ha hkl
  apply ne_of_lt
  refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ hb)
  -- The first extra factor already exceeds a, even when there is no further tail.
  have hs : Icc 1 (k+1) ⊆ Icc 1 l := Icc_subset_Icc le_rfl hkl
  refine lt_of_lt_of_le ?_ (prod_le_prod_of_subset_of_one_le' hs (by intros; omega))
  rw [prod_Icc_succ_top (by omega), mul_comm _ (n + (k+1))]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show a < n + (k+1) by omega)
    (prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega)) ?_
  exact Nat.mul_le_mul_left _ (prod_le_prod' fun i _ => by omega)
