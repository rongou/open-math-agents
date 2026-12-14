import OMAStatements.S_mo_251196

-- Problem: mo-251196 (statement written in this run, statements/mo-251196.lean)
-- Credit: @julianibarz

open Filter Function Set OMA.S_mo_251196

theorem OMA.solution : type_of% @OMA.S_mo_251196.main := by
  intro f hf x hfinite
  let L := forwardLimit f x
  let orbit (n : ℕ) := f^[n] x
  have hnonempty : L.Nonempty :=
    nonempty_omegaLimit atTop (fun n : ℕ ↦ f^[n]) {x} (singleton_nonempty x)
  have hinvariant : MapsTo f L L := by
    refine (mapsTo_omegaLimit (f := atTop) (ϕ := fun n : ℕ ↦ f^[n])
      (ϕ' := fun n : ℕ ↦ f^[n + 1]) {x}
      (mapsTo_id {x}) (fun n y ↦ (iterate_succ_apply' f n y).symm) hf).mono_right ?_
    exact omegaLimit_subset_of_tendsto (fun n : ℕ ↦ f^[n]) {x} (tendsto_add_atTop_nat 1)
  obtain ⟨b, hb⟩ := hnonempty
  have hbIter (n : ℕ) : f^[n] b ∈ L := (hinvariant.iterate n) hb
  have : Finite L := hfinite
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨f^[n] b, hbIter n⟩ : L))
  have heq' : f^[i] b = f^[j] b := congrArg Subtype.val heq
  have hperiod {m n : ℕ} (hlt : m < n) (h : f^[m] b = f^[n] b) :
      ∃ (a : Circle) (p : ℕ), a ∈ L ∧ 0 < p ∧ f^[p] a = a := by
    refine ⟨f^[m] b, n - m, hbIter m, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, h]
  obtain ⟨a, p, ha, hp, hpa⟩ := (lt_or_gt_of_ne hij).elim
    (fun h ↦ hperiod h heq') (fun h ↦ hperiod h heq'.symm)
  refine ⟨a, p, hp, hpa, ?_⟩
  let C := range (fun n : ℕ ↦ f^[n] a)
  have haC : a ∈ C := ⟨0, rfl⟩
  have hCL : C ⊆ L := by
    rintro _ ⟨n, rfl⟩
    exact (hinvariant.iterate n) ha
  have hCC : MapsTo f C C := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, iterate_succ_apply' f n a⟩
  obtain ⟨U, V, hU, hV, hCU, hLV, hUV⟩ :=
    normal_separation (hfinite.subset hCL).isClosed
      (hfinite.subset (sdiff_subset : L \ C ⊆ L)).isClosed disjoint_sdiff_right
  let W := (U ∩ f ⁻¹' U) ∪ V
  have hW : IsOpen W := (hU.inter (hU.preimage hf)).union hV
  have hLW : L ⊆ W := by
    intro y hy
    by_cases hyC : y ∈ C
    · exact Or.inl ⟨hCU hyC, hCU (hCC hyC)⟩
    · exact Or.inr (hLV ⟨hy, hyC⟩)
  have hEventually : ∀ᶠ n in atTop, orbit n ∈ W := by
    filter_upwards [eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop
      (fun n : ℕ ↦ f^[n]) {x} hW hLW] with n hn
    exact hn (mem_singleton x)
  have hFrequently (y : Circle) (hy : y ∈ L) (A : Set Circle)
      (hA : IsOpen A) (hyA : y ∈ A) : ∃ᶠ n in atTop, orbit n ∈ A :=
    mapClusterPt_iff_frequently.mp
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ ↦ f^[n]) x y).mp hy)
      A (hA.mem_nhds hyA)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  obtain ⟨m, hm, hmU⟩ := (hFrequently a ha U hU (hCU haC)).forall_exists_of_atTop N
  have hTail (k : ℕ) (hk : m ≤ k) : orbit k ∈ U := by
    induction k, hk using Nat.le_induction with
    | base => exact hmU
    | succ k hk ih =>
        rcases hN k (hm.trans hk) with hkU | hkV
        · change f^[k + 1] x ∈ U
          rw [iterate_succ_apply']
          exact hkU.2
        · exact (Set.disjoint_left.mp hUV ih hkV).elim
  apply Subset.antisymm _ hCL
  intro y hy
  by_contra hyC
  obtain ⟨k, hk, hkV⟩ := (hFrequently y hy V hV (hLV ⟨hy, hyC⟩)).forall_exists_of_atTop m
  exact Set.disjoint_left.mp hUV (hTail k hk) hkV

