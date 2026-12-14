import OMAStatements.S_mo_38335
import Mathlib

/-!
For `u` in `Higher k`, let `R` be the total energy of `u` and `C` the bound given for `R`.
The truncations `v S = ∑_{i ∈ S} single i (u i)` are finitely supported with energy at most
that of `u`, so their partial energies are at most `R`, hence those of `f (v S)` are at most `C`.
Since `v S → u` and `f` and finite partial energies are continuous, every finite partial energy
of `f u` is at most `C`, so the energy of `f u` is summable.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_38335.main := by
  intro k _ f hf hbd u hu
  have hu' : Summable (OMA.S_mo_38335.energy k u) := hu
  have hnn : ∀ (w : OMA.S_mo_38335.Base) (n : ℤ), 0 ≤ OMA.S_mo_38335.energy k w n := by
    intro w n
    unfold OMA.S_mo_38335.energy
    positivity
  obtain ⟨C, hC⟩ := hbd (∑' n, OMA.S_mo_38335.energy k u n)
  let v : Finset ℤ → OMA.S_mo_38335.Base := fun S => ∑ i ∈ S, lp.single 2 i (u i)
  have hv : ∀ S j, v S j = if j ∈ S then u j else 0 := by
    intro S j
    simp only [v, lp.coeFn_single, lp.coeFn_sum, Finset.sum_apply, Finset.sum_pi_single]
  have hvS : ∀ S A, ∑ n ∈ A, OMA.S_mo_38335.energy k (f (v S)) n ≤ C := by
    intro S
    apply hC
    · apply S.finite_toSet.subset
      intro n hn
      by_contra h
      rw [Function.mem_support, hv] at hn
      exact hn (if_neg (Finset.mem_coe.not.mp h))
    · intro A
      refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hu'.sum_le_tsum A fun n _ => hnn u n)
      unfold OMA.S_mo_38335.energy
      rw [hv]
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_zero]; exact norm_nonneg _) 2)
          (by positivity)
  have ht : Tendsto v atTop (𝓝 u) := lp.hasSum_single (by simp) u
  show Summable (OMA.S_mo_38335.energy k (f u))
  refine summable_of_sum_le (c := C) (fun n => hnn _ n) fun A => ?_
  have hg : Continuous fun w : OMA.S_mo_38335.Base => ∑ n ∈ A, OMA.S_mo_38335.energy k w n := by
    unfold OMA.S_mo_38335.energy
    exact continuous_finsetSum _ fun n _ =>
      continuous_const.mul
        (((lp.lipschitzWith_one_eval (E := fun _ : ℤ => ℂ) 2 n).continuous.norm).pow 2)
  exact le_of_tendsto' (((hg.comp hf).tendsto u).comp ht) fun S => hvS S A
