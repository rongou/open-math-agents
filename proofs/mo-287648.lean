import OMAStatements.S_mo_287648

-- Problem: mo-287648 (statement written in this run, statements/mo-287648.lean)
-- Credit: @julianibarz

open Set MeasureTheory
open scoped CompactlySupported Topology

namespace OMA.Mo287648

theorem no_compact_nhds {K : Set (ℕ → ℕ)} (hK : IsCompact K) (x : ℕ → ℕ)
    (hx : K ∈ 𝓝 x) : False := by
  rw [nhds_pi, Filter.mem_pi] at hx
  obtain ⟨I, hI, U, hU, hsub⟩ := hx
  obtain ⟨j, _, hj⟩ := Set.infinite_univ.exists_notMem_finite hI
  have himage : (fun y : ℕ → ℕ => y j) '' K = univ := by
    apply eq_univ_of_forall
    intro n
    refine ⟨Function.update x j n, hsub ?_, Function.update_self j n x⟩
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    exact mem_of_mem_nhds (hU i)
  have hfinite := (hK.image (continuous_apply j)).finite_of_discrete
  rw [himage] at hfinite
  exact Set.infinite_univ hfinite

theorem test_zero (f : C_c(ℕ → ℕ, ℝ)) : f = 0 := by
  ext x
  change f x = 0
  by_contra hx
  apply no_compact_nhds f.hasCompactSupport x
  apply Filter.mem_of_superset _ subset_closure
  exact (isOpen_ne_fun f.continuous continuous_const).mem_nhds hx

end OMA.Mo287648

open OMA.S_mo_287648

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287648.main) := by
  intro h
  let : TopologicalSpace (LocallyFiniteMeasure (ℕ → ℕ)) := vagueTopology (ℕ → ℕ)
  let : PolishSpace (LocallyFiniteMeasure (ℕ → ℕ)) := h (ℕ → ℕ)
  let : IndiscreteTopology (LocallyFiniteMeasure (ℕ → ℕ)) := by
    constructor
    change vagueTopology (ℕ → ℕ) = ⊤
    simp [vagueTopology, Mo287648.test_zero, induced_const]
  let d : LocallyFiniteMeasure (ℕ → ℕ) := ⟨Measure.dirac (fun _ => 0), inferInstance⟩
  let z : LocallyFiniteMeasure (ℕ → ℕ) := ⟨0, inferInstance⟩
  have hd : d = z := inseparable_iff_eq.mp (Inseparable.all d z)
  exact Measure.dirac_ne_zero (congrArg Subtype.val hd)
