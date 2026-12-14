import OMAStatements.S_mo_137375

private lemma isClosed_smul_image {U Γ : Type} [TopologicalSpace U] [Group Γ]
    [MulAction Γ U] [ContinuousConstSMul Γ U] (g : Γ) {C : Set U} (hC : IsClosed C) :
    IsClosed ((fun x => g • x) '' C) := by
  have hEq : (fun x => g • x) '' C = (fun x => g⁻¹ • x) ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨g⁻¹ • y, hy, by simp⟩
  rw [hEq]
  exact hC.preimage (continuous_const_smul g⁻¹)

private lemma subset_pow_smul {U Γ : Type} [Group Γ] [MulAction Γ U]
    {g : Γ} {C : Set U} (h : C ⊆ (fun x => g • x) '' C) :
    ∀ k : ℕ, C ⊆ (fun x => (g ^ k) • x) '' C
  | 0 => by
    intro x hx
    exact ⟨x, hx, by simp⟩
  | k + 1 => by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := h hx
    obtain ⟨z, hz, rfl⟩ := subset_pow_smul h k hy
    exact ⟨z, hz, by dsimp only; rw [pow_succ', mul_smul]⟩

private lemma isIrreducible_subset_iUnion_closed {U Γ : Type} [TopologicalSpace U] [Finite Γ]
    {S : Set U} (hS : IsIrreducible S) {F : Γ → Set U}
    (hF : ∀ g, IsClosed (F g)) (hsub : S ⊆ ⋃ g, F g) :
    ∃ g : Γ, S ⊆ F g := by
  classical
  have hfin : Fintype Γ := Fintype.ofFinite Γ
  have hcov : S ⊆ ⋃ g ∈ (Finset.univ : Finset Γ), F g := by
    simpa using hsub
  have haux : ∀ (s : Finset Γ), S ⊆ ⋃ g ∈ s, F g → ∃ g ∈ s, S ⊆ F g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h
      obtain ⟨x, hx⟩ := hS.nonempty
      have := h hx
      simp at this
    | @insert a t ha ih =>
      intro h
      have h1 : S ⊆ F a ∪ ⋃ g ∈ t, F g := by
        intro x hx
        have := h hx
        simpa [Finset.mem_insert] using this
      have hcl : IsClosed (⋃ g ∈ t, F g) :=
        isClosed_biUnion_finset (fun g _ => hF g)
      have hsub_or : S ⊆ F a ∨ S ⊆ ⋃ g ∈ t, F g := by
        by_contra hnot
        rw [not_or, Set.not_subset, Set.not_subset] at hnot
        obtain ⟨⟨x, hxS, hxa⟩, ⟨y, hyS, hyt⟩⟩ := hnot
        obtain ⟨z, hzS, hza, hzt⟩ :=
          hS.isPreirreducible (F a)ᶜ (⋃ g ∈ t, F g)ᶜ (hF a).isOpen_compl hcl.isOpen_compl
            ⟨x, hxS, hxa⟩ ⟨y, hyS, hyt⟩
        rcases h1 hzS with h | h
        · exact hza h
        · exact hzt h
      rcases hsub_or with hFa | ht
      · exact ⟨a, Finset.mem_insert_self a t, hFa⟩
      · obtain ⟨g, hg, hFg⟩ := ih ht
        exact ⟨g, Finset.mem_insert_of_mem hg, hFg⟩
  obtain ⟨g, _, hg⟩ := haux Finset.univ hcov
  exact ⟨g, hg⟩

private lemma isGammaClosed_of_isClosed {U Γ : Type} [TopologicalSpace U] [Group Γ] [Finite Γ]
    [MulAction Γ U] [ContinuousConstSMul Γ U] {Z : Set U} (hZ : IsClosed Z) :
    OMA.S_mo_137375.IsGammaClosed (Γ := Γ) Z := by
  refine ⟨hZ, ?_⟩
  intro C hC
  rcases hC with ⟨hCirred, hCZ, hCmax⟩
  have hCclosed : IsClosed C := by
    have hcl : closure C = C :=
      hCmax (closure C) hCirred.closure subset_closure (hZ.closure_subset_iff.mpr hCZ)
    rw [← hcl]
    exact isClosed_closure
  refine ⟨⋃ g : Γ, (fun x => g • x) '' C, ?_, ?_, ?_⟩
  · exact isClosed_iUnion_of_finite (fun g => isClosed_smul_image g hCclosed)
  · intro h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_iUnion] at hx ⊢
      obtain ⟨g, z, hz, rfl⟩ := hx
      exact ⟨h * g, z, hz, by dsimp only; rw [mul_smul]⟩
    · intro hy
      rw [Set.mem_iUnion] at hy
      obtain ⟨g, z, hz, rfl⟩ := hy
      refine ⟨(h⁻¹ * g) • z, ?_, by simp [mul_smul]⟩
      rw [Set.mem_iUnion]
      exact ⟨h⁻¹ * g, z, hz, rfl⟩
  · refine ⟨hCirred, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_iUnion]
      exact ⟨1, x, hx, one_smul Γ x⟩
    · intro S hSirred hCS hSA
      obtain ⟨g, hSg⟩ := isIrreducible_subset_iUnion_closed hSirred
        (fun g => isClosed_smul_image g hCclosed) hSA
      have hCg : C ⊆ (fun x => g • x) '' C := hCS.trans hSg
      obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite g)
      have hpow : C ⊆ (fun x => (g ^ (n - 1)) • x) '' C := subset_pow_smul hCg (n - 1)
      have hgC : (fun x => g • x) '' C ⊆ C := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hpow hx
        have h1 : g • (g ^ (n - 1)) • y = (g ^ n) • y := by
          rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hn]
        dsimp only
        rw [h1, hgn, one_smul]
        exact hy
      exact Set.Subset.antisymm (hSg.trans hgC) hCS

theorem OMA.solution : type_of% @OMA.S_mo_137375.main := by
  intro U Γ _ _ _ _ _
  refine ⟨isGammaClosed_of_isClosed isClosed_empty,
          isGammaClosed_of_isClosed isClosed_univ,
          fun Z₁ Z₂ h₁ h₂ => isGammaClosed_of_isClosed (h₁.1.union h₂.1),
          fun ι Z hZ => isGammaClosed_of_isClosed (isClosed_iInter (fun i => (hZ i).1))⟩
