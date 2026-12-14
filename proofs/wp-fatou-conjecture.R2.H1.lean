import OMAReductions.R_wp_fatou_conjecture_R2

/-!
# Openness of the hyperbolic parameter locus for `z ↦ z ^ 2 + c`

Credit: @bigdegenenergy

Proves `OMA.R_wp_fatou_conjecture_R2.H1`: `{c : ℂ | IsHyperbolicParam c}` is open in `ℂ`.
-/

namespace OMA.P_wp_fatou_conjecture_R2_H1

open OMA.S_wp_fatou_conjecture OMA.R_wp_fatou_conjecture_R2
open Filter Topology Bornology
open scoped NNReal

/-- Explicit formula for the `z`-derivative of `(quadMap c)^[n] z`, obtained by the chain rule. -/
private def dQuad : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | n + 1, c, z => 2 * (quadMap c)^[n] z * dQuad n c z

private lemma hasDerivAt_iterate_quadMap (n : ℕ) (c z : ℂ) :
    HasDerivAt (fun w => (quadMap c)^[n] w) (dQuad n c z) z := by
  induction n with
  | zero =>
    change HasDerivAt (fun w : ℂ => w) 1 z
    exact hasDerivAt_id z
  | succ n ih =>
    have hquad : HasDerivAt (quadMap c) (2 * (quadMap c)^[n] z) ((quadMap c)^[n] z) := by
      change HasDerivAt (fun w : ℂ => w ^ 2 + c) (2 * (quadMap c)^[n] z) ((quadMap c)^[n] z)
      simpa using hasDerivAt_pow 2 ((quadMap c)^[n] z)
    simp_rw [dQuad, Function.iterate_succ_apply']
    exact hquad.comp z ih

private lemma differentiableAt_iterate_quadMap (n : ℕ) (c z : ℂ) :
    DifferentiableAt ℂ (fun w => (quadMap c)^[n] w) z :=
  (hasDerivAt_iterate_quadMap n c z).differentiableAt

private lemma deriv_iterate_quadMap (n : ℕ) (c z : ℂ) :
    deriv (fun w => (quadMap c)^[n] w) z = dQuad n c z :=
  (hasDerivAt_iterate_quadMap n c z).deriv

private lemma continuous_iterate_quadMap (n : ℕ) :
    Continuous (fun q : ℂ × ℂ => (quadMap q.1)^[n] q.2) := by
  induction n with
  | zero =>
    simpa using continuous_snd
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply', quadMap]
    exact (ih.pow 2).add continuous_fst

private lemma continuous_dQuad (n : ℕ) :
    Continuous (fun q : ℂ × ℂ => dQuad n q.1 q.2) := by
  induction n with
  | zero =>
    simpa [dQuad] using continuous_const
  | succ n ih =>
    simp_rw [dQuad]
    exact (continuous_const.mul (continuous_iterate_quadMap n)).mul ih

private lemma continuous_param_iterate (n : ℕ) (z : ℂ) :
    Continuous (fun c : ℂ => (quadMap c)^[n] z) :=
  (continuous_iterate_quadMap n).comp (continuous_id.prodMk continuous_const)

private lemma isHyperbolicParam_nhd_of_escaping {c₀ : ℂ}
    (hesc : Tendsto (fun k => (quadMap c₀)^[k] 0) atTop (cobounded ℂ)) :
    ∃ ε > 0, ∀ c ∈ Metric.ball c₀ ε, IsHyperbolicParam c := by
  rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop] at hesc
  rcases (hesc (‖c₀‖ + 3)).exists with ⟨n, hn⟩
  have hcont : ContinuousAt (fun c : ℂ => ‖(quadMap c)^[n] 0‖ - ‖c‖) c₀ :=
    ((continuous_param_iterate n 0).norm.sub continuous_norm).continuousAt
  have hlt : 2 < ‖(quadMap c₀)^[n] 0‖ - ‖c₀‖ := by linarith
  have hmem : {c : ℂ | 2 < ‖(quadMap c)^[n] 0‖ - ‖c‖} ∈ 𝓝 c₀ :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hlt)
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hsub⟩
  refine ⟨ε, hε, fun c hc => Or.inl (tendsto_cobounded_of_norm_iterate_ge (n := n) ?_)⟩
  have h2 : 2 < ‖(quadMap c)^[n] 0‖ - ‖c‖ := hsub hc
  linarith

private lemma isHyperbolicParam_nhd_of_attracting {c₀ : ℂ} {p : ℕ} {z₀ : ℂ}
    (hp : 0 < p) (hfix : (quadMap c₀)^[p] z₀ = z₀)
    (hmult : ‖deriv (quadMap c₀)^[p] z₀‖ < 1) {j : ℕ}
    (hconv : Tendsto (fun k => (quadMap c₀)^[j + p * k] 0) atTop (𝓝 z₀)) :
    ∃ ε > 0, ∀ c ∈ Metric.ball c₀ ε, IsHyperbolicParam c := by
  have hm0 : ‖dQuad p c₀ z₀‖ < 1 := by
    simpa [deriv_iterate_quadMap] using hmult
  let Kreal : ℝ := (‖dQuad p c₀ z₀‖ + 1) / 2
  have hKreal_nonneg : 0 ≤ Kreal := by
    have := norm_nonneg (dQuad p c₀ z₀)
    dsimp [Kreal]
    linarith
  have hm0_lt_K : ‖dQuad p c₀ z₀‖ < Kreal := by
    dsimp [Kreal]
    linarith
  have hKreal_lt_one : Kreal < 1 := by
    dsimp [Kreal]
    linarith
  let K : ℝ≥0 := ⟨Kreal, hKreal_nonneg⟩
  have hK_lt_one : K < 1 := by exact_mod_cast hKreal_lt_one
  have hd_cont : ContinuousAt (fun q : ℂ × ℂ => ‖dQuad p q.1 q.2‖) (c₀, z₀) :=
    (continuous_dQuad p).norm.continuousAt
  have hd_mem : {q : ℂ × ℂ | ‖dQuad p q.1 q.2‖ < Kreal} ∈ 𝓝 (c₀, z₀) :=
    hd_cont.preimage_mem_nhds (Iio_mem_nhds hm0_lt_K)
  rcases Metric.mem_nhds_iff.mp hd_mem with ⟨r, hr, hball⟩
  let δ : ℝ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hconv' := Metric.tendsto_atTop.mp hconv (δ / 2) (by linarith)
  rcases hconv' with ⟨k₀, hk₀⟩
  have hk₀_dist : dist ((quadMap c₀)^[j + p * k₀] 0) z₀ < δ / 2 := hk₀ k₀ le_rfl
  let m : ℕ := j + p * k₀
  have hf_cont : ContinuousAt (fun c : ℂ => (quadMap c)^[p] z₀) c₀ :=
    (continuous_param_iterate p z₀).continuousAt
  have hfix_mem : {c : ℂ | dist ((quadMap c)^[p] z₀) z₀ < (1 - Kreal) * δ} ∈ 𝓝 c₀ := by
    have hpos : 0 < (1 - Kreal) * δ := mul_pos (by linarith) hδ
    have : Metric.ball z₀ ((1 - Kreal) * δ) ∈ 𝓝 ((quadMap c₀)^[p] z₀) := by
      rw [hfix]
      exact Metric.ball_mem_nhds z₀ hpos
    exact hf_cont.preimage_mem_nhds this
  rcases Metric.mem_nhds_iff.mp hfix_mem with ⟨ε₂, hε₂, hsub₂⟩
  have hm_cont : ContinuousAt (fun c : ℂ => (quadMap c)^[m] 0) c₀ :=
    (continuous_param_iterate m 0).continuousAt
  have hm_mem : {c : ℂ | dist ((quadMap c)^[m] 0) ((quadMap c₀)^[m] 0) < δ / 2} ∈ 𝓝 c₀ :=
    hm_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith))
  rcases Metric.mem_nhds_iff.mp hm_mem with ⟨ε₃, hε₃, hsub₃⟩
  refine ⟨min r (min ε₂ ε₃), lt_min hr (lt_min hε₂ hε₃), fun c hc => ?_⟩
  have hcr : dist c c₀ < r := lt_of_lt_of_le (Metric.mem_ball.mp hc) (min_le_left _ _)
  have hc₂ : c ∈ Metric.ball c₀ ε₂ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hc)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hc₃ : c ∈ Metric.ball c₀ ε₃ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hc)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  let f : ℂ → ℂ := (quadMap c)^[p]
  let s : Set ℂ := Metric.closedBall z₀ δ
  have hbound : ∀ z ∈ s, ‖deriv f z‖ ≤ Kreal := by
    intro z hz
    rw [deriv_iterate_quadMap]
    have hz_ball : dist (c, z) (c₀, z₀) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hcr, ?_⟩
      have hz' : dist z z₀ ≤ δ := Metric.mem_closedBall.mp hz
      dsimp [δ] at hz'
      linarith
    exact (hball (Metric.mem_ball.mpr hz_ball)).le
  have hlip : ∀ z₁ ∈ s, ∀ z₂ ∈ s, dist (f z₁) (f z₂) ≤ Kreal * dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    have hmv := (convex_closedBall z₀ δ).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => differentiableAt_iterate_quadMap p c z) hbound hz₂ hz₁
    simpa [dist_eq_norm] using hmv
  have hmaps : Set.MapsTo f s s := by
    intro z hz
    have hz0 : z₀ ∈ s := Metric.mem_closedBall_self hδ.le
    have h1 : dist (f z) (f z₀) ≤ Kreal * dist z z₀ := hlip z hz z₀ hz0
    have h2 : dist (f z₀) z₀ < (1 - Kreal) * δ := hsub₂ hc₂
    have h3 : dist z z₀ ≤ δ := Metric.mem_closedBall.mp hz
    have h4 : dist (f z) z₀ ≤ dist (f z) (f z₀) + dist (f z₀) z₀ := dist_triangle _ _ _
    have h5 : Kreal * dist z z₀ ≤ Kreal * δ := mul_le_mul_of_nonneg_left h3 hKreal_nonneg
    rw [Metric.mem_closedBall]
    linarith
  have hcontr : ContractingWith K (hmaps.restrict f s s) := by
    refine ⟨hK_lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact hlip x.1 x.2 y.1 y.2
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  let x₀ : ℂ := (quadMap c)^[m] 0
  have hx₀s : x₀ ∈ s := by
    have h1 : dist x₀ ((quadMap c₀)^[m] 0) < δ / 2 := hsub₃ hc₃
    have h2 : dist ((quadMap c₀)^[m] 0) z₀ < δ / 2 := hk₀_dist
    have h3 : dist x₀ z₀ ≤ dist x₀ ((quadMap c₀)^[m] 0) + dist ((quadMap c₀)^[m] 0) z₀ :=
      dist_triangle _ _ _
    rw [Metric.mem_closedBall]
    linarith
  have hx₀_ne : edist x₀ (f x₀) ≠ ⊤ := edist_ne_top x₀ (f x₀)
  let zc : ℂ := ContractingWith.efixedPoint' f hsc hmaps hcontr x₀ hx₀s hx₀_ne
  have hzc_mem : zc ∈ s := ContractingWith.efixedPoint_mem' hsc hmaps hcontr hx₀s hx₀_ne
  have hzc_fix : f zc = zc := ContractingWith.efixedPoint_isFixedPt' hsc hmaps hcontr hx₀s hx₀_ne
  have hzc_conv : Tendsto (fun k => f^[k] x₀) atTop (𝓝 zc) :=
    ContractingWith.tendsto_iterate_efixedPoint' hsc hmaps hcontr hx₀s hx₀_ne
  refine Or.inr ⟨p, zc, ⟨hp, hzc_fix, differentiableAt_iterate_quadMap p c zc, ?_⟩, m, ?_⟩
  · exact lt_of_le_of_lt (hbound zc hzc_mem) hKreal_lt_one
  · convert hzc_conv using 1
    ext k
    dsimp [f, x₀]
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.add_comm]

end OMA.P_wp_fatou_conjecture_R2_H1

theorem OMA.solution : OMA.R_wp_fatou_conjecture_R2.H1 := by
  rw [OMA.R_wp_fatou_conjecture_R2.H1, Metric.isOpen_iff]
  intro c₀ hc₀
  rcases hc₀ with hesc | ⟨p, z₀, ⟨hp, hfix, _, hmult⟩, j, hconv⟩
  · exact OMA.P_wp_fatou_conjecture_R2_H1.isHyperbolicParam_nhd_of_escaping hesc
  · exact OMA.P_wp_fatou_conjecture_R2_H1.isHyperbolicParam_nhd_of_attracting
      hp hfix hmult hconv
