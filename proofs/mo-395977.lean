import OMAStatements.S_mo_395977
import Mathlib

open Filter Uniformity Topology in
theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  intro X Y _ _ ⟨K, hK, hKL⟩
  have hb := (Metric.uniformity_basis_dist_le_pow (α := Y) (r := 1 / 2)
    (by norm_num) (by norm_num)).compactConvergenceUniformity (α := X)
  have hb2 : (𝓤 C(X, Y)).HasBasis (fun _ : ℕ × ℕ => True)
      (fun q => {fg : C(X, Y) × C(X, Y) |
        ∀ x ∈ K q.1, dist (fg.1 x) (fg.2 x) ≤ (1 / 2 : ℝ) ^ q.2}) := by
    refine hb.to_hasBasis ?_ ?_
    · rintro ⟨L, m⟩ ⟨hL, -⟩
      obtain ⟨n, hn⟩ := hKL L hL
      refine ⟨(n, m), trivial, ?_⟩
      intro fg hfg x hx
      have hcl : IsClosed {x : X | dist (fg.1 x) (fg.2 x) ≤ (1 / 2 : ℝ) ^ m} :=
        isClosed_le (fg.1.continuous.dist fg.2.continuous) continuous_const
      exact closure_minimal (fun y hy => hfg y hy) hcl (hn hx)
    · rintro ⟨n, m⟩ -
      exact ⟨(K n, m), ⟨hK n, trivial⟩, fun fg hfg => hfg⟩
  haveI : (𝓤 C(X, Y)).IsCountablyGenerated :=
    (HasCountableBasis.mk hb2 (Set.to_countable _)).isCountablyGenerated
  infer_instance
