import OMAReductions.R_wp_ryser_s_conjecture_R1

/-!
Ryser's conjecture for pairwise disjoint hypergraph edges

Proves `wp-ryser-s-conjecture.R1.H1`: when the edges of an `r`-partite hypergraph `H`
(`r ≥ 2`) are pairwise disjoint, `M = H` is already a matching, and picking the unique
vertex of each edge in part `0` forms a transversal `T` of size at most
`|H| ≤ (r - 1) * |M|`.
-/

open Finset in
theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R1.H1 := by
  intro r hr V _ _ part H hH hdisj
  let i₀ : Fin r := ⟨0, by omega⟩
  let pick : {e // e ∈ H} → V := fun e ↦ (hH e.1 e.2 i₀).exists.choose
  let T := H.attach.image pick
  refine ⟨T, fun e he ↦ ⟨pick ⟨e, he⟩, mem_inter.2 ⟨(hH e he i₀).exists.choose_spec.1,
    mem_image_of_mem pick (mem_attach H ⟨e, he⟩)⟩⟩, H, Subset.rfl, hdisj, ?_⟩
  exact (card_image_le.trans_eq card_attach).trans (Nat.le_mul_of_pos_left _ (by omega))
