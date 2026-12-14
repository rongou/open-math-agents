import OMAStatements.S_mo_429072
open OMA.S_mo_429072
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_429072.main := by
  intro E _ _ _
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro u f hu hpoint hsep
  obtain ⟨r, hr, hsep⟩ := hsep
  exfalso
  have hc : IsCompact (Metric.closedBall (0 : E →L[ℝ] ℝ) 1) :=
    isCompact_closedBall _ _
  have hus : ∀ n, u n ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) 1 := by
    intro n
    simpa [Metric.mem_closedBall, dist_zero_right] using hu n
  obtain ⟨a, ha, φ, hφ, ht⟩ := hc.isSeqCompact hus
  have hr0 : 0 < r := hε.trans hr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (r / 2) (by linarith)
  have h₁ : dist (u (φ N)) a < r / 2 := hN N le_rfl
  have h₂ : dist (u (φ (N + 1))) a < r / 2 := hN (N + 1) (by omega)
  have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (by omega)
  have hle := hsep (φ N) (φ (N + 1)) hne
  have htri := dist_triangle (u (φ N)) a (u (φ (N + 1)))
  rw [dist_comm a] at htri
  linarith
