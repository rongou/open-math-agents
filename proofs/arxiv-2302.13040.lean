import OMAStatements.S_arxiv_2302_13040
import Mathlib

open OMA.S_arxiv_2302_13040

theorem OMA.S_arxiv_2302_13040.key_zero (u : Component) (hu : ContDiff ℝ ⊤ u)
    (hc : HasCompactSupport u) : u = 0 := by
  have ha : AnalyticOnNhd ℝ u Set.univ := by
    intro x _
    have hx : ContDiffAt ℝ ⊤ u x := hu.contDiffAt
    first
      | exact hx.analyticAt
      | exact ContDiffAt.analyticAt hx
  obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport u := by
    by_contra h
    push_neg at h
    have : tsupport u = Set.univ := Set.eq_univ_of_forall h
    exact (HasCompactSupport.isCompact hc).ne_univ this
  have hev : u =ᶠ[nhds z] 0 := by
    first
      | exact notMem_tsupport_iff_eventuallyEq.mp hz
      | exact not_mem_tsupport_iff_eventuallyEq.mp hz
      | (have hO : (tsupport u)ᶜ ∈ nhds z := (isClosed_tsupport u).isOpen_compl.mem_nhds hz
         filter_upwards [hO] with y hy
         exact image_eq_zero_of_notMem_tsupport hy)
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hev
  funext x
  exact this (Set.mem_univ x)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13040.main := by
  intro m a b k hm ha hb hk
  have h0 : ∀ a b : ℝ, eigenvalueSq m a b = 0 := by
    intro a b
    unfold eigenvalueSq
    have hempty : {r : ℝ | ∃ u v : Component, Core a b u v ∧ 0 < massNormSq a b u v ∧
        r = diracNormSq m a b u v / massNormSq a b u v} = ∅ := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, v, hcore, hpos, -⟩
      have hu := OMA.S_arxiv_2302_13040.key_zero u hcore.1 hcore.2.2.1
      have hv := OMA.S_arxiv_2302_13040.key_zero v hcore.2.1 hcore.2.2.2.1
      subst hu hv
      simp [massNormSq] at hpos
    rw [hempty, Real.sInf_empty]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [h0, h0]
  · rw [h0, h0]
