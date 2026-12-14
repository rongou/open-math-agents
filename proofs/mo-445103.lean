import OMAStatements.S_mo_445103

open OMA.S_mo_445103

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_445103.main := by
  intro X _ P _ _ r g hg e
  have hT : Tendsto g cofinite (𝓝 e) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro s
    refine tendsto_const_nhds.congr' ?_
    have hfin : (↑s : Set X).Finite := s.finite_toSet
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    exact (hg x s hx).symm
  refine ⟨hT, ?_⟩
  intro H _ _ _ h hh ⟨φ, hφ, he, hgx⟩
  have h2 : Tendsto (fun x => φ (g x)) cofinite (𝓝 (φ e)) :=
    (hφ.tendsto e).comp hT
  rw [he, nhds_discrete, tendsto_pure] at h2
  obtain ⟨x, hx⟩ := h2.exists
  exact hh ((hgx x).symm.trans hx)
