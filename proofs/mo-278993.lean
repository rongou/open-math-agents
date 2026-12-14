import OMAStatements.S_mo_278993

theorem OMA.solution : type_of% @OMA.S_mo_278993.main := by
  intro G S _ _ π hsurj hcent hcomm hmetab
  have hmap_comm : ∀ x : S, x ∈ commutator S → π x ∈ commutator G := by
    have hle : commutator S ≤ (commutator G).comap π := by
      rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (π a)) (Subgroup.mem_top (π b))
    intro x hx
    exact hle hx
  have hcomm_le_map : commutator G ≤ Subgroup.map π (commutator S) := by
    rw [commutator, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rcases hsurj g₁ with ⟨s₁, rfl⟩
    rcases hsurj g₂ with ⟨s₂, rfl⟩
    refine ⟨s₁ * s₂ * s₁⁻¹ * s₂⁻¹,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top s₁) (Subgroup.mem_top s₂), ?_⟩
    simp [commutatorElement_def]
  have h2 : ∀ a b : commutator S, (a : S) * (b : S) * (a : S)⁻¹ * (b : S)⁻¹ ∈ π.ker := by
    intro a b
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    have ha : π a ∈ commutator G := hmap_comm a.1 a.2
    have hb : π b ∈ commutator G := hmap_comm b.1 b.2
    have hmul := congrArg Subtype.val (hmetab ⟨π a, ha⟩ ⟨π b, hb⟩)
    simp only [Subgroup.coe_mul] at hmul
    rw [hmul]
    group
  have h3 : ∀ a b c : commutator S,
      let ab : S := (a : S) * (b : S) * (a : S)⁻¹ * (b : S)⁻¹
      ab * (c : S) * ab⁻¹ * (c : S)⁻¹ = 1 := by
    intro a b c
    dsimp only
    have hab : (a : S) * (b : S) * (a : S)⁻¹ * (b : S)⁻¹ ∈ Subgroup.center S := hcent (h2 a b)
    rw [Subgroup.mem_center_iff] at hab
    rw [← hab c.1]
    group
  have h1 : Nonempty (Abelianization S ≃* Abelianization G) := by
    have hsurj_ab : Function.Surjective (Abelianization.map π) := by
      intro y
      rcases QuotientGroup.mk'_surjective (commutator G) y with ⟨g, rfl⟩
      rcases hsurj g with ⟨s, rfl⟩
      exact ⟨Abelianization.of s, rfl⟩
    have hinj_ab : Function.Injective (Abelianization.map π) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      rcases QuotientGroup.mk'_surjective (commutator S) x with ⟨s, rfl⟩
      change Abelianization.map π (Abelianization.of s) = 1 at hx
      rw [Abelianization.map_of] at hx
      have hxs : π s ∈ commutator G := (QuotientGroup.eq_one_iff (π s)).mp hx
      rcases hcomm_le_map hxs with ⟨t, ht, hts⟩
      have hst : s * t⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hts, mul_inv_cancel]
      have hs_comm : s ∈ commutator S := by
        have := mul_mem (hcomm hst) ht
        simpa [mul_assoc] using this
      change Abelianization.of s = 1
      exact (QuotientGroup.eq_one_iff s).mpr hs_comm
    exact ⟨MulEquiv.ofBijective (Abelianization.map π) ⟨hinj_ab, hsurj_ab⟩⟩
  exact ⟨h1, h2, h3⟩
