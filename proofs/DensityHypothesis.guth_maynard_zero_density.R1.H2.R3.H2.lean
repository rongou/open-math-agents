import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
import Mathlib

/-!
Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H2: for `4/5 ≤ σ ≤ 1`,
`zetaZeroCount σ 2 ≤ zetaZeroCount (4/5) 2`.

Proof. The zero count is monotone: both rectangles meet the zeros of `ζ` in a finite set
(`zetaZeroSet_finite`), and a multiplicity-weighted count over a finite set only grows on a
larger set.
-/

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := fun σ hσ _ => by
  have F : ∀ τ : ℝ, ({z : ℂ | τ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2} ∩
      Function.support (analyticOrderNatAt riemannZeta)).Finite := fun τ =>
    (DensityHypothesis.zetaZeroSet_finite τ 2).subset fun z hz =>
      ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2, by_contra fun hn =>
        hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)⟩
  unfold DensityHypothesis.zetaZeroCount Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ (F _), finsum_mem_eq_sum _ (F _)]
  exact Finset.sum_le_sum_of_subset fun z hz => by
    rw [Set.Finite.mem_toFinset] at hz ⊢
    exact ⟨⟨hσ.trans hz.1.1, hz.1.2⟩, hz.2⟩
