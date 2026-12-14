import OMAStatements.S_mo_462695
-- Term-mode proof: tsum_of_norm_bounded for the bound, norm_mul_le_of_le for the dominations,
-- and the indicator of m as test sequence for the converse.
theorem OMA.solution : type_of% @OMA.S_mo_462695.main := fun a => ⟨fun ⟨C,k,hC,ha⟩ => ⟨C,k,hC,fun b hb =>
  have hle n := (norm_mul_le_of_le (ha n) (le_refl ‖b n‖)).trans_eq (mul_assoc ..)
  have hs := ((hb k).mul_left C).of_norm_bounded hle
  ⟨hs, tsum_of_norm_bounded ((hb k).hasSum.mul_left C) hle, fun χ ⟨M,hM⟩ hχ => tendsto_tsum_of_dominated_convergence (hs.norm.mul_left M) (fun n => by simpa using (hχ n).mul_const _) (.of_forall fun j n => norm_mul_le_of_le (hM j n) le_rfl)⟩⟩,
  fun ⟨C,k,hC,h⟩ => ⟨C,k,hC,fun m => by simpa [apply_ite] using (h (fun n => if n = m then 1 else 0) fun l => (hasSum_single m fun n hn => by simp [hn]).summable).2.1⟩⟩
