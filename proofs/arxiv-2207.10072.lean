import OMAStatements.S_arxiv_2207_10072

open OMA.S_arxiv_2207_10072

open scoped Gradient InnerProductSpace ContDiff

namespace OMA.P_arxiv_2207_10072

theorem grad_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun x => ∇ f x) U := by
  let L0 : StrongDual ℝ E →ₗ[ℝ] E :=
    { toFun := fun φ => (InnerProductSpace.toDual ℝ E).symm φ
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  let L : StrongDual ℝ E →L[ℝ] E := L0.mkContinuous 1 (fun φ => by simp [L0])
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have := L.contDiff.comp_contDiffOn hfd
  exact this.congr (fun x _ => rfl)

theorem key {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d g : E) (hg : g ≠ 0) (hli : LinearIndependent ℝ ![d, g]) :
    let v := d - (⟪d, g⟫_ℝ / ‖g‖ ^ 2) • g
    ⟪g, v⟫_ℝ = 0 ∧ 0 < ⟪d, v⟫_ℝ ∧ (∀ w : E, ⟪g, w⟫_ℝ = 0 → ⟪d, w⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0) := by
  intro v
  have hgn : ‖g‖ ^ 2 ≠ 0 := by positivity
  have h1 : ⟪g, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm]
    field_simp
    ring
  refine ⟨h1, ?_, ?_⟩
  · have hv : v ≠ 0 := by
      intro h0
      have := (LinearIndependent.pair_iff.mp hli) 1 (-(⟪d, g⟫_ℝ / ‖g‖ ^ 2)) (by
        rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact h0)
      exact one_ne_zero this.1
    have hdv : ⟪d, v⟫_ℝ = ⟪v, v⟫_ℝ := by
      have : d = v + (⟪d, g⟫_ℝ / ‖g‖ ^ 2) • g := by simp [v]
      conv_lhs => rw [this]
      rw [inner_add_left, real_inner_smul_left, h1, mul_zero, add_zero]
    rw [hdv, real_inner_self_eq_norm_sq]
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity
  · intro w hw1 hw2
    simp only [v, inner_sub_left, real_inner_smul_left]
    rw [hw1, hw2]
    ring

end OMA.P_arxiv_2207_10072

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_10072.main := by
  intro E _ _ _ f x₀ U hU hx₀ hf hg0 hgne hli
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hsub : Metric.closedBall x₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hε
  refine ⟨ε / 2, by positivity, hsub, ?_⟩
  refine ⟨fun x => (x - x₀) - (⟪x - x₀, ∇ f x⟫_ℝ / ‖∇ f x‖ ^ 2) • ∇ f x, ?_, ?_⟩
  · have hG := OMA.P_arxiv_2207_10072.grad_smooth f U hU hf
    have hS : {x ∈ Metric.closedBall x₀ (ε / 2) | f x = f x₀ ∧ x ≠ x₀} ⊆ U \ {x₀} := by
      intro x hx
      exact ⟨hsub hx.1, hx.2.2⟩
    have hG' : ContDiffOn ℝ ∞ (fun x => ∇ f x) (U \ {x₀}) := hG.mono Set.sdiff_subset
    have hd : ContDiffOn ℝ ∞ (fun x : E => x - x₀) (U \ {x₀}) :=
      (contDiff_id.sub contDiff_const).contDiffOn
    refine ContDiffOn.mono ?_ hS
    refine hd.sub (ContDiffOn.smul (ContDiffOn.div (hd.inner ℝ hG') (hG'.norm_sq ℝ) ?_) hG')
    intro x hx
    have := hgne x hx.1 hx.2
    positivity
  · intro x hx hfx hne
    have hxU : x ∈ U := hsub hx
    obtain ⟨h1, h2, h3⟩ := OMA.P_arxiv_2207_10072.key (x - x₀) (∇ f x) (hgne x hxU hne)
      (hli x hxU hfx hne)
    have hfd : ∀ w, fderiv ℝ f x w = ⟪∇ f x, w⟫_ℝ := by
      intro w
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    refine ⟨?_, h2, ?_⟩
    · rw [hfd]; exact h1
    · intro w hw1 hw2
      rw [hfd] at hw1
      exact h3 w hw1 hw2
