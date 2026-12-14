import OMAStatements.S_mo_210153
open Finset

open OMA.S_mo_210153
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_210153.main := by
  intro N d n hn X
  have identity (T : Finset (Fin N)) :
      (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) = 2 * momentScore X T := by
    simp only [momentScore, norm_sub_sq_real, sum_add_distrib,
      sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
    ring
  let L := ((univ : Finset (Fin N)).powersetCard n).toList
  have member (T : Finset (Fin N)) : T ∈ L ↔ T.card = n := by
    simp [L, mem_powersetCard]
  change ∃ S : Finset (Fin N), L.argmax (momentScore X) = some S ∧ _
  cases he : L.argmax (momentScore X) with
  | none =>
    have hempty := List.argmax_eq_none.mp he
    obtain ⟨T, hT⟩ := powersetCard_nonempty_of_le
      (show n ≤ (univ : Finset (Fin N)).card by simpa using hn)
    have hmem : T ∈ L := mem_toList.mpr hT
    simp [hempty] at hmem
  | some S =>
    have hS : S ∈ L.argmax (momentScore X) := he
    refine ⟨S, rfl, (member S).mp (List.argmax_mem hS), ?_⟩
    intro T hT
    rw [identity T, identity S]
    exact mul_le_mul_of_nonneg_left (List.le_of_mem_argmax ((member T).mpr hT) hS) (by norm_num)
