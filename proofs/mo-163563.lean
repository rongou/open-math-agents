import OMAStatements.S_mo_163563

open OMA.S_mo_163563 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K _ _ _ _ _
  have hsum : ∀ f : G → K, Vanishes f → Summable f := fun f hf =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact (hsum f hf).hasSum
  · intro f h hf hh
    exact ((hsum f hf).hasSum.add (hsum h hh).hasSum).tsum_eq
  · intro a f hf
    exact ((hsum f hf).hasSum.mul_left a).tsum_eq
  · intro g f _
    exact Equiv.tsum_eq (Equiv.mulLeft g) f
  · intro g
    exact tsum_ite_eq g (fun _ => (1 : K))
  · intro f r _ hfr
    exact IsUltrametricDist.norm_tsum_le_of_forall_le hfr
  · constructor
    · intro hG
      have : Finite G := hG
      refine ⟨fun _ => (1 : K), ?_, ⟨1, one_ne_zero⟩, fun _ _ => rfl⟩
      rw [Vanishes, Filter.tendsto_def]
      intro s _
      rw [Filter.mem_cofinite]
      exact Set.toFinite _
    · rintro ⟨w, hw, ⟨x₀, hx₀⟩, hinv⟩
      have hconst : ∀ y : G, w y = w x₀ := fun y => by
        simpa [inv_mul_cancel_right] using hinv (y * x₀⁻¹) x₀
      have hmem : w ⁻¹' {z : K | z ≠ w x₀} ∈ cofinite :=
        hw (isOpen_ne.mem_nhds hx₀.symm)
      have hempty : w ⁻¹' {z : K | z ≠ w x₀} = ∅ := by
        ext y
        simp [hconst y]
      rw [hempty, Filter.mem_cofinite, Set.compl_empty] at hmem
      exact Set.finite_univ_iff.mp hmem
