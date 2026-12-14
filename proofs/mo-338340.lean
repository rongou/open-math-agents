import OMAStatements.S_mo_338340

open Function OMA.S_mo_338340

theorem OMA.solution : type_of% @OMA.S_mo_338340.main := by
  classical
  intro V G t A
  have threshold {k : ℕ∞} : ((t + 1 : ℕ) : ℕ∞) ≤ k ↔ (t : ℕ∞) < k := by
    rw [Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff]
  have step_inflationary (B : Set V) : B ⊆ bootstrapStep G t B := Set.subset_union_left
  have step_monotone : Monotone (bootstrapStep G t) := by
    intro B C hBC v hv
    rcases Set.mem_or_mem_of_mem_union hv with hv | hv
    · exact Set.mem_union_left _ (hBC hv)
    · have hcard : (G.neighborSet v ∩ B).encard ≤ (G.neighborSet v ∩ C).encard :=
        Set.encard_le_encard fun _ hx => ⟨hx.1, hBC hx.2⟩
      exact Set.mem_union_right _ (le_trans hv hcard)
  have closed_iff (B : Set V) : BoundsOutside G t B ↔ bootstrapStep G t B ⊆ B := by
    constructor
    · intro h v hv
      rcases Set.mem_or_mem_of_mem_union hv with hv | hv
      · exact hv
      · by_contra hout
        exact (not_lt_of_ge (h v hout)) (threshold.mp hv)
    · intro h v hv
      apply le_of_not_gt
      intro hlt
      exact hv (h (Set.mem_union_right _ (threshold.mpr hlt)))
  let stages : ℕ → Set V := fun n => ((bootstrapStep G t)^[n]) A
  have stage_succ (n : ℕ) : stages (n + 1) = bootstrapStep G t (stages n) :=
    Function.iterate_succ_apply' (bootstrapStep G t) n A
  have stages_monotone : Monotone stages := by
    apply monotone_nat_of_le_succ
    intro n
    rw [stage_succ]
    exact step_inflationary _
  have base : A ⊆ bootstrapClosure G t A := by
    intro v hv
    exact Set.mem_iUnion.mpr ⟨0, show v ∈ stages 0 from hv⟩
  have union_closed : BoundsOutside G t (bootstrapClosure G t A) := by
    intro v hv
    apply le_of_not_gt
    intro hlt
    obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq (threshold.mpr hlt)
    have hfinite : S.Finite :=
      Set.encard_lt_top_iff.mp (hcard.trans_lt (ENat.natCast_lt_top _))
    have hSunion : S ⊆ ⋃ n, stages n := hS.trans Set.inter_subset_right
    rw [← hfinite.coe_toFinset] at hSunion
    obtain ⟨n, hn⟩ := stages_monotone.directed_le.exists_mem_subset_of_finset_subset_biUnion hSunion
    rw [hfinite.coe_toFinset] at hn
    have hSstage : S ⊆ G.neighborSet v ∩ stages n :=
      fun _ hx => ⟨(hS hx).1, hn hx⟩
    apply hv
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    change v ∈ stages (n + 1)
    rw [stage_succ]
    exact Set.mem_union_right _ (hcard.ge.trans (Set.encard_le_encard hSstage))
  have least (B : Set V) (hAB : A ⊆ B) (hB : BoundsOutside G t B) :
      bootstrapClosure G t A ⊆ B := by
    have stage_subset (n : ℕ) : stages n ⊆ B := by
      induction n with
      | zero => exact hAB
      | succ n ih =>
        rw [stage_succ]
        exact (step_monotone ih).trans ((closed_iff B).mp hB)
    exact Set.iUnion_subset stage_subset
  refine ⟨?_, base, union_closed, least, ?_⟩
  · constructor
    · intro h
      exact (least A (fun _ hx => hx) h).antisymm base
    · intro h
      simpa only [h] using union_closed
  · intro d hreg
    have regular_at (v : V) :
        (G.neighborSet v ∩ A).encard ≤ (t : ℕ) ↔
          (d - t : ℕ) ≤ (G.neighborSet v ∩ Aᶜ).encard := by
      have hfinite : (G.neighborSet v ∩ Aᶜ).encard < ⊤ :=
        (Set.encard_le_encard Set.inter_subset_left).trans_lt
          ((hreg v).trans_lt (ENat.natCast_lt_top d))
      rw [ENat.natCast_sub, tsub_le_iff_right, ← hreg v,
        ← Set.encard_sdiff_add_encard_inter (G.neighborSet v) A, Set.sdiff_eq,
        ENat.add_le_add_iff_left hfinite.ne]
    exact ⟨fun h v hv => (regular_at v).mp (h v hv), fun h v hv => (regular_at v).mpr (h v hv)⟩
