import OMAStatements.S_mo_476147

theorem OMA.solution : type_of% @OMA.S_mo_476147.main := by
  intro k hk ⟨e⟩
  haveI : TotallyDisconnectedSpace
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := e.totallyDisconnectedSpace
  haveI : PreconnectedSpace
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hs := subsingleton_of_preconnected_totallyDisconnected
    (α := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1))
  let i : Fin k := ⟨0, hk⟩
  have h1 : (EuclideanSpace.single i (1:ℝ)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    simp
  have h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    simp
  have := congrArg Subtype.val (hs.elim ⟨_, h1⟩ ⟨_, h0⟩)
  have h2 := congrArg (fun v => v i) this
  simp at h2
