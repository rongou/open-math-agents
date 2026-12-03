import OMAStatements.S_mo_225715
import Mathlib
open OMA.S_mo_225715 Set Filter Topology
private theorem op (x : E) : IsOpenMap (chart x) := by
  have h : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  exact (isOpenMap_add_left x).comp ((h.prodMap h).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225715.main) := by
  intro H
  obtain ⟨u, hu, hz, hp, ⟨a,b,ha,hb,hab⟩, hf⟩ := H (1/2) (by norm_num) (by norm_num)
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set E)) univ_nonempty hu.continuousOn
  have maxb (x : E) : u x ≤ u m := hm (mem_univ x)
  have hnset : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z, hne, hlo, _⟩ := (hnset.and hab).exists
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have pos := lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hn _)) (hlo.trans (maxb _))
  let S := {x : E | u x = u m}
  have cl : IsClosed S := isClosed_eq hu continuous_const
  have oo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change u x = u m at hx
    have xn : x ≠ 0 := by intro he; rw [he, hz] at hx; linarith
    obtain ⟨f, fd, fe⟩ := hf x xn
    have cz : chart x 0 = x := by simp [chart]
    have fz := fe.self_of_nhds
    rw [cz] at fz
    have lm : IsLocalMax (norm ∘ f) 0 := by
      filter_upwards [fe] with w he
      change ‖f w‖ ≤ ‖f 0‖
      rw [← he, ← fz, hx]; exact maxb _
    have nc := Complex.norm_eventually_eq_of_isLocalMax fd lm
    have hs : (chart x) ⁻¹' S ∈ 𝓝 0 := by
      filter_upwards [fe, nc] with w he hnorm
      exact he.trans (hnorm.trans (fz.symm.trans hx))
    have hi := (op x).image_mem_nhds hs
    rw [cz] at hi
    exact mem_of_superset hi (image_preimage_subset _ _)
  have allS := IsClopen.eq_univ ⟨cl, oo⟩ (show S.Nonempty from ⟨m,rfl⟩)
  have zS : (0 : E) ∈ S := allS ▸ mem_univ _
  change u 0 = u m at zS
  linarith
