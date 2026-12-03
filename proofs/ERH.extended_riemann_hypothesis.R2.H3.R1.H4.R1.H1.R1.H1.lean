import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R2.H3.R1.H4.R1.H1.R1.H1`

We prove Schwarz reflection symmetry for entire continuations of `(s - 1) * dedekindZeta K s`:
1. **Holomorphy of the Schwarz reflection**: if `F : ℂ → ℂ` is entire, then
   `G s := star (F (star s))` is entire (at every `s₀`, `G` has complex derivative
   `star (deriv F (star s₀))` by `hasDerivAt_iff_isLittleO` and `norm_star`).
2. **Real-coefficient symmetry of `dedekindZeta K`**: since `dedekindZeta K s` is an `LSeries`
   with natural-number coefficients, `(RCLike.conjCLE (K := ℂ)).map_tsum` and `Complex.cpow_conj`
   give `star (dedekindZeta K (star s)) = dedekindZeta K s` for all `s : ℂ`.
3. **Identity principle**: on the open right half-plane `Re s > 1` (a neighborhood of `2 : ℂ`),
   `G s = star ((star s - 1) * dedekindZeta K (star s)) = (s - 1) * dedekindZeta K s = F s`.
   Since both `G` and `F` are analytic on the preconnected set `Set.univ`, they agree everywhere
   on `ℂ`.
-/

private lemma differentiable_star_comp_star {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (fun s : ℂ => star (F (star s))) := by
  intro s₀
  have hf : HasDerivAt F (deriv F (star s₀)) (star s₀) := (hF (star s₀)).hasDerivAt
  have ho : (fun w : ℂ => F w - F (star s₀) - (w - star s₀) • deriv F (star s₀)) =o[nhds (star s₀)]
      (fun w : ℂ => w - star s₀) :=
    hasDerivAt_iff_isLittleO.mp hf
  have hcomp := ho.comp_tendsto (continuous_star.tendsto s₀)
  have hderiv : HasDerivAt (fun s : ℂ => star (F (star s))) (star (deriv F (star s₀))) s₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    rw [Asymptotics.isLittleO_iff] at hcomp
    intro c hc
    filter_upwards [hcomp hc] with s hs
    have hlhs :
        star (F (star s)) - star (F (star s₀)) - (s - s₀) • star (deriv F (star s₀)) =
        star (F (star s) - F (star s₀) - (star s - star s₀) • deriv F (star s₀)) := by
      simp only [smul_eq_mul, star_sub, star_mul', star_star]
    have hrhs : star s - star s₀ = star (s - s₀) := (star_sub s s₀).symm
    rw [hlhs, norm_star]
    dsimp only [Function.comp_apply] at hs
    conv_rhs at hs => rw [hrhs, norm_star]
    exact hs
  exact hderiv.differentiableAt

private lemma star_dedekindZeta_star (K : Type) [Field K] [NumberField K] (s : ℂ) :
    star (NumberField.dedekindZeta K (star s)) = NumberField.dedekindZeta K s := by
  unfold NumberField.dedekindZeta LSeries
  rw [Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [← Complex.star_def]
  unfold LSeries.term
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn, star_zero]
  · rw [if_neg hn, if_neg hn, star_div₀, star_natCast]
    congr 1
    have harg : (n : ℂ).arg ≠ Real.pi := by
      have h0 : (n : ℂ).arg = 0 := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm]
        exact Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)
      rw [h0]
      exact Real.pi_ne_zero.symm
    simp_rw [Complex.star_def]
    rw [Complex.cpow_conj (n : ℂ) s harg, map_natCast, Complex.conj_conj]

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H4_R1_H1_R1.H1 := by
  intro K _ _ F hF hseries s
  let G : ℂ → ℂ := fun z => star (F (star z))
  have hG : Differentiable ℂ G := differentiable_star_comp_star hF
  have heq : Set.EqOn G F Set.univ := by
    apply (hG.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hF.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ
      (Set.mem_univ (2 : ℂ))
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hre : 1 < (star z).re := by
      rw [Complex.star_def, Complex.conj_re]
      exact hz
    dsimp only [G]
    rw [hseries (star z) hre, star_mul', star_sub, star_star, star_one,
      star_dedekindZeta_star K z, hseries z hz]
  exact heq (Set.mem_univ s)
