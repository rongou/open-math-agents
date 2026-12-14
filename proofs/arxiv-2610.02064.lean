import OMAStatements.S_arxiv_2610_02064

open InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02064.main := by
  intro H _ _ _ _ _ b
  constructor
  · have hd : Dense (Submodule.span ℝ (Set.range b) : Set H) := by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
      rfl
    let : TopologicalSpace.SeparableSpace H :=
      hd.isSeparable_iff.mp ((Set.countable_range b).isSeparable.span (R := ℝ))
    let : TopologicalSpace.SeparableSpace (StrongDual ℝ H) :=
      (toDual ℝ H).surjective.denseRange.separableSpace (toDual ℝ H).continuous
    exact Measurable.tsum fun i =>
      (measurable_pi_apply i).smul_const (toDual ℝ H (b i))
  · intro φ
    obtain ⟨v, rfl⟩ := (toDual ℝ H).surjective φ
    have hcoeff (i : ℕ) : b.repr v i = toDual ℝ H v (b i) := by
      rw [b.repr_apply_apply, toDual_apply_apply, real_inner_comm]
    have hs := (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap.hasSum
      (b.hasSum_repr v)
    simpa only [ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul, hcoeff] using hs.tsum_eq
