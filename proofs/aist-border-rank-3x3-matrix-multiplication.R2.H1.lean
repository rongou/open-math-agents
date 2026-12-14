import OMAReductions.R_aist_border_rank_3x3_matrix_multiplication_R2
import Mathlib

-- A polynomial degeneration gives border rank: evaluate at t, divide by t^h, let t tend to 0.

namespace OMA.P_BR3R2H1

open OMA.S_aist_border_rank_3x3_matrix_multiplication

theorem h1b : OMA.R_aist_border_rank_3x3_matrix_multiplication_R2.H1 := by
  intro r h a b c E hid
  unfold HasBorderRankLE
  have key : ∀ t : ℂ, t ≠ 0 →
      (fun p q s => matMul p q s + t * (E p q s).eval t) ∈ RankLE r := by
    intro t ht
    have htp : t ^ h ≠ 0 := pow_ne_zero h ht
    refine ⟨fun l p => (a l p).eval t / t ^ h, fun l q => (b l q).eval t,
      fun l s => (c l s).eval t, ?_⟩
    intro p q s
    have e := congrArg (Polynomial.eval t) (hid p q s)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at e
    rw [eq_comm]
    calc ∑ l : Fin r, (a l p).eval t / t ^ h * (b l q).eval t * (c l s).eval t
        = (∑ l : Fin r, (a l p).eval t * (b l q).eval t * (c l s).eval t) / t ^ h := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ = matMul p q s + t * (E p q s).eval t := by
          rw [e, mul_div_cancel_left₀ _ htp]
  have hT : Filter.Tendsto (fun t : ℂ => (fun p q s => matMul p q s + t * (E p q s).eval t))
      (nhdsWithin 0 {0}ᶜ) (nhds matMul) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    rw [tendsto_pi_nhds]; intro p
    rw [tendsto_pi_nhds]; intro q
    rw [tendsto_pi_nhds]; intro s
    have hc : Continuous (fun t : ℂ => matMul p q s + t * (E p q s).eval t) :=
      continuous_const.add (continuous_id.mul (E p q s).continuous)
    simpa using hc.tendsto 0
  exact mem_closure_of_tendsto hT (eventually_nhdsWithin_of_forall fun t ht => key t ht)

end OMA.P_BR3R2H1

theorem OMA.solution : OMA.R_aist_border_rank_3x3_matrix_multiplication_R2.H1 := OMA.P_BR3R2H1.h1b
