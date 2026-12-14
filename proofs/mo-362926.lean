import OMAStatements.S_mo_362926
open OMA.S_mo_362926 Topology

private abbrev K := ZMod 2
local instance : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
private abbrev R := ℕ → K
private lemma basic (U : Set R) (hU : U ∈ 𝓝 0) : ∃ s : Finset ℕ, ∀ f : R, (∀ i ∈ s, f i = 0) → f ∈ U := by
  rw [nhds_pi] at hU
  obtain ⟨s, hfin, V, hV, hs⟩ := Filter.mem_pi.mp hU
  refine ⟨hfin.toFinset, fun f hf => hs (fun i hi => ?_)⟩
  rw [hf i (hfin.mem_toFinset.mpr hi)]
  exact mem_of_mem_nhds (hV i)
theorem OMA.solution : type_of% @OMA.S_mo_362926.main := by
  refine ⟨fun k R _ _ _ _ _ _ _ _ h U hU => (h U hU).imp fun I h => ⟨h.1, h.2.1⟩, fun R _ _ _ _ _ _ h => h.1, fun h => ?_⟩
  obtain ⟨I, ho, hp⟩ := (h K R fun U hU => by
    obtain ⟨s, hs⟩ := basic U hU
    let a : R →ₐ[K] s → K := Pi.algHom K _ fun i => Pi.evalAlgHom K _ i.1
    exact ⟨RingHom.ker a, (isOpen_discrete {0}).preimage (continuous_pi fun i => continuous_apply i.1),
      fun f hf => hs f fun i hi => congrFun hf ⟨i, hi⟩, .of_injective (Ideal.kerLiftAlg a).toLinearMap (Ideal.kerLiftAlg_injective a)⟩).2
  obtain ⟨s, hs⟩ := basic _ (ho.mem_nhds I.zero_mem)
  obtain ⟨j, hj⟩ := s.exists_notMem
  obtain ⟨n, hn⟩ := hp _ (((isOpen_discrete {0}).preimage (continuous_apply j)).mem_nhds rfl)
  simpa using hn (Ideal.pow_mem_pow (hs (Pi.single j 1) fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _) n)
