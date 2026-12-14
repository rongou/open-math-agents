import OMAStatements.S_mse_5127397
import Mathlib

/- The 2-adic product example is due to David Gao in the source discussion.
The topology is nonarchimedean by the open additive embedding from the product.
Credit to @carl2sheriff and @sturdy4days for the earlier product disproof and coordinate calculation. -/
open Filter Topology WithLp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5127397.main) := by
  intro h
  let E := WithLp 1 (ℚ_[2] × ℚ_[2])
  let e := (prodContinuousLinearEquiv 1 ℚ_[2] ℚ_[2] ℚ_[2]).symm
  let _ : NonarchimedeanAddGroup E :=
    NonarchimedeanAddGroup.nonarchimedean_of_emb e.toAddMonoidHom e.toHomeomorph.isOpenEmbedding
  have t := (h ℚ_[2] E ?_).2 (toLp 1 ((1 : ℚ_[2]), 0)) (toLp 1 ((0 : ℚ_[2]), 1))
  · dsimp only [E] at t
    rw [prod_norm_eq_of_L1, norm_toLp_fst, norm_toLp_snd] at t
    norm_num [add_fst, add_snd] at t
  intro u
  constructor
  · rintro ⟨s, hs⟩
    simpa [Function.comp_def, Finset.sum_range_succ] using
      (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  · intro hu
    have hs := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (Nat.cofinite_eq_atTop ▸ hu)
    exact ⟨_, hs.hasSum.tendsto_sum_nat⟩
