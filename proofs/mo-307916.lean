import OMAStatements.S_mo_307916

open OMA.S_mo_307916

theorem OMA.solution : type_of% @OMA.S_mo_307916.main := by
  intro X Y _ _ _ D hD f hf hnc
  have hres : ∀ n : ℕ, (closure (f ⁻¹' D n))ᶜ ∈ residual Y := by
    intro n
    have hopen : IsOpen (closure (f ⁻¹' D n))ᶜ := isOpen_compl_iff.mpr isClosed_closure
    have hdense : Dense (closure (f ⁻¹' D n))ᶜ := by
      rw [dense_iff_inter_open]
      intro V hV hVne
      by_contra hdisj
      have hVE : V ⊆ closure (f ⁻¹' D n) := by
        intro v hv
        by_contra hvE
        exact hdisj ⟨v, hv, hvE⟩
      obtain ⟨v₀, hv₀⟩ := hVne
      obtain ⟨y, hyV, hyD⟩ := mem_closure_iff.mp (hVE hv₀) V hV hv₀
      have hopen_sing : IsOpen ({⟨f y, hyD⟩} : Set (D n)) := @isOpen_discrete _ _ (hD n) _
      rw [isOpen_induced_iff] at hopen_sing
      obtain ⟨U, hUopen, hUeq⟩ := hopen_sing
      have hU_inter : ∀ x ∈ D n, x ∈ U ↔ x = f y := by
        intro x hx
        have := Set.ext_iff.mp hUeq ⟨x, hx⟩
        simpa [Subtype.ext_iff] using this
      let W : Set Y := V ∩ f ⁻¹' U
      have hWopen : IsOpen W := hV.inter (hUopen.preimage hf)
      have hyW : y ∈ W := ⟨hyV, (hU_inter (f y) hyD).mpr rfl⟩
      obtain ⟨y₁, hy₁W, y₂, hy₂W, hne⟩ := hnc W hWopen ⟨y, hyW⟩
      have hex : ∃ z ∈ W, f z ≠ f y := by
        by_cases h1 : f y₁ = f y
        · exact ⟨y₂, hy₂W, fun h2 => hne (h1.trans h2.symm)⟩
        · exact ⟨y₁, hy₁W, h1⟩
      obtain ⟨z, hzW, hzne⟩ := hex
      let W' : Set Y := W ∩ (f ⁻¹' {f y})ᶜ
      have hW'open : IsOpen W' :=
        hWopen.inter (isOpen_compl_iff.mpr (isClosed_singleton.preimage hf))
      have hzW' : z ∈ W' := ⟨hzW, hzne⟩
      obtain ⟨w, hwW', hwD⟩ := mem_closure_iff.mp (hVE hzW.1) W' hW'open hzW'
      have hfw : f w = f y := (hU_inter (f w) hwD).mp hwW'.1.2
      exact hwW'.2 hfw
    exact residual_of_dense_open hopen hdense
  have hInter : (⋂ n : ℕ, (closure (f ⁻¹' D n))ᶜ) ∈ residual Y :=
    countable_iInter_mem.mpr hres
  rw [IsMeagre]
  refine Filter.mem_of_superset hInter ?_
  intro y hy hyU
  rw [Set.mem_preimage, Set.mem_iUnion] at hyU
  obtain ⟨n, hn⟩ := hyU
  exact (Set.mem_iInter.mp hy n) (subset_closure hn)
