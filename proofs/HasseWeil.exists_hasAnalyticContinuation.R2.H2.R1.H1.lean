import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `HasseWeil.exists_hasAnalyticContinuation.R2.H2.R1.H1`

Glues `Λ₀` on `{z | -1/2 < z.re}` with `z ↦ w * Λ₀ (-z)` on `{z | z.re < 1/2}` using the strip
functional equation `Λ₀ (-z) = w * Λ₀ z` and `w ^ 2 = 1` to produce an entire function `F`, and
shifts `Λ s = F (s - 1)` so that `Λ x = Λ₀ (x - 1)` for all real `x > 2`.
-/

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R1.H1 := by
  classical
  intro w Λ₀ hw hdiff hfe
  let U : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) < z.re}
  let V : Set ℂ := {z : ℂ | z.re < (1 / 2 : ℝ)}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  let F : ℂ → ℂ := fun z => if -(1 / 2 : ℝ) < z.re then Λ₀ z else w * Λ₀ (-z)
  have hF : Differentiable ℂ F := by
    intro z
    by_cases hz : -(1 / 2 : ℝ) < z.re
    · have hdz : DifferentiableAt ℂ Λ₀ z := hdiff.differentiableAt (hU.mem_nhds hz)
      refine hdz.congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem (hU.mem_nhds hz) (fun s hs => ?_)
      dsimp only [U] at hs
      rw [Set.mem_ofPred_eq] at hs
      dsimp only [F]
      rw [if_pos hs]
    · have hzV : z ∈ V := by
        dsimp only [V]
        rw [Set.mem_ofPred_eq]
        linarith
      have hnegz : (-z) ∈ U := by
        dsimp only [U]
        rw [Set.mem_ofPred_eq, Complex.neg_re]
        linarith
      have hΛneg : DifferentiableAt ℂ Λ₀ (-z) := hdiff.differentiableAt (hU.mem_nhds hnegz)
      have hcomp : DifferentiableAt ℂ (fun s : ℂ => Λ₀ (-s)) z :=
        hΛneg.comp z differentiableAt_id.neg
      have hg : DifferentiableAt ℂ (fun s : ℂ => w * Λ₀ (-s)) z :=
        (differentiableAt_const w).mul hcomp
      refine hg.congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem (hV.mem_nhds hzV) (fun s hs => ?_)
      dsimp only [V] at hs
      rw [Set.mem_ofPred_eq] at hs
      dsimp only [F]
      by_cases hs1 : -(1 / 2 : ℝ) < s.re
      · rw [if_pos hs1, hfe s hs1 hs]
        calc Λ₀ s = 1 * Λ₀ s := (one_mul _).symm
          _ = w ^ 2 * Λ₀ s := by rw [hw]
          _ = w * (w * Λ₀ s) := by ring
      · rw [if_neg hs1]
  let Λ : ℂ → ℂ := fun s => F (s - 1)
  have hΛ : Differentiable ℂ Λ := hF.comp (differentiable_id.sub (differentiable_const 1))
  refine ⟨Λ, hΛ, fun x hx => ?_⟩
  dsimp only [Λ, F]
  have hre : -(1 / 2 : ℝ) < ((x : ℂ) - 1).re := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  rw [if_pos hre]
