import OMAStatements.S_mo_317134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB hAne hBne R hR
  have hAc := hA.isClosed
  have hBc := hB.isClosed
  constructor
  · intro hdisj F
    have hpos : ∀ x, 0 < Metric.infDist x A + Metric.infDist x B := by
      intro x
      by_cases hx : x ∈ A
      · have hxB : x ∉ B := fun h => Set.disjoint_left.1 hdisj hx h
        have h1 : 0 < Metric.infDist x B := (hBc.notMem_iff_infDist_pos hBne).1 hxB
        have h2 := Metric.infDist_nonneg (x := x) (s := A)
        linarith
      · have h1 : 0 < Metric.infDist x A := (hAc.notMem_iff_infDist_pos hAne).1 hx
        have h2 := Metric.infDist_nonneg (x := x) (s := B)
        linarith
    have hcont : Continuous F := by
      refine continuous_id.prodMk (continuous_const.mul ?_)
      exact (Metric.continuous_infDist_pt A).div
        ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B))
        (fun x => (hpos x).ne')
    have hA0 : ∀ x ∈ A, (F x).2 = 0 := by
      intro x hx
      simp [F, Metric.infDist_zero_of_mem hx]
    have hB1 : ∀ y ∈ B, (F y).2 = R := by
      intro y hy
      have hyA : y ∉ A := fun h => Set.disjoint_left.1 hdisj h hy
      have h1 : 0 < Metric.infDist y A := (hAc.notMem_iff_infDist_pos hAne).1 hyA
      simp [F, Metric.infDist_zero_of_mem hy, h1.ne']
    refine ⟨?_, hA0, hB1, ?_⟩
    · have hid : Topology.IsEmbedding (Prod.fst ∘ F) := Topology.IsEmbedding.id
      exact Topology.IsEmbedding.of_comp hcont continuous_fst hid
    · intro x hx y hy
      have h1 : dist (F x).2 (F y).2 ≤ dist (F x) (F y) := by
        rw [Prod.dist_eq]
        exact le_max_right _ _
      rw [hA0 x hx, hB1 y hy, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hR] at h1
      exact h1
  · intro h
    obtain ⟨_, hA0, hB1, _⟩ := h
    rw [Set.disjoint_left]
    intro x hxA hxB
    have h0 := hA0 x hxA
    rw [hB1 x hxB] at h0
    exact hR.ne' h0
