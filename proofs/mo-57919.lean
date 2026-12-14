import OMAStatements.S_mo_57919

open OMA.S_mo_57919

theorem OMA.solution : type_of% @OMA.S_mo_57919.main := by
  intro E₁ E₂ _ _ P₁ P₂ hord₁ hord₂ hEnd₁ hEnd₂ hfaith₁ hfaith₂ hHom₁₂ hHom₂₁
  constructor
  · let raw : E₁ × E₂ →+ E₁ × E₂ :=
      { toFun := fun p => (p.1, (2 : ℤ) • p.2)
        map_zero' := by
          apply Prod.ext
          · rfl
          · exact zsmul_zero (2 : ℤ)
        map_add' := fun p q => by
          apply Prod.ext
          · rfl
          · exact zsmul_add p.2 q.2 (2 : ℤ) }
    have hker : ∀ p ∈ kerP P₁ P₂, QuotientAddGroup.mk (s := kerP' P₁ P₂) (raw p) = 0 := by
      rintro _ ⟨k, rfl⟩
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨k, ?_⟩
      apply Prod.ext
      · rfl
      · change (2 : ℤ) • -(k • P₂) = -(k • ((2 : ℤ) • P₂))
        rw [zsmul_neg, ← mul_zsmul, ← mul_zsmul, Int.mul_comm]
    refine ⟨QuotientAddGroup.lift (kerP P₁ P₂)
      ((QuotientAddGroup.mk' (kerP' P₁ P₂)).comp raw) hker, ?_, ?_⟩
    · intro x
      change QuotientAddGroup.mk (x, (2 : ℤ) • (0 : E₂)) = QuotientAddGroup.mk (x, (0 : E₂))
      rw [zsmul_zero]
    · intro x y
      rfl
  · rintro ⟨Φ, hΦ⟩
    let φ₁₁ : E₁ →+ E₁ :=
      { toFun := fun x => (Φ (x, 0)).1
        map_zero' := by change (Φ 0).1 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ (x + y, 0) = Φ (x, 0) + Φ (y, 0) := by
            have : ((x + y, (0 : E₂)) : E₁ × E₂) = (x, 0) + (y, 0) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.fst h }
    let φ₂₂ : E₂ →+ E₂ :=
      { toFun := fun y => (Φ (0, y)).2
        map_zero' := by change (Φ 0).2 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ (0, x + y) = Φ (0, x) + Φ (0, y) := by
            have : (((0 : E₁), x + y) : E₁ × E₂) = (0, x) + (0, y) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.snd h }
    let φ₁₂ : E₁ →+ E₂ :=
      { toFun := fun x => (Φ (x, 0)).2
        map_zero' := by change (Φ 0).2 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ (x + y, 0) = Φ (x, 0) + Φ (y, 0) := by
            have : ((x + y, (0 : E₂)) : E₁ × E₂) = (x, 0) + (y, 0) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.snd h }
    let φ₂₁ : E₂ →+ E₁ :=
      { toFun := fun y => (Φ (0, y)).1
        map_zero' := by change (Φ 0).1 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ (0, x + y) = Φ (0, x) + Φ (0, y) := by
            have : (((0 : E₁), x + y) : E₁ × E₂) = (0, x) + (0, y) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.fst h }
    let ψ₁₁ : E₁ →+ E₁ :=
      { toFun := fun x => (Φ.symm (x, 0)).1
        map_zero' := by change (Φ.symm 0).1 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ.symm (x + y, 0) = Φ.symm (x, 0) + Φ.symm (y, 0) := by
            have : ((x + y, (0 : E₂)) : E₁ × E₂) = (x, 0) + (y, 0) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.fst h }
    let ψ₂₂ : E₂ →+ E₂ :=
      { toFun := fun y => (Φ.symm (0, y)).2
        map_zero' := by change (Φ.symm 0).2 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ.symm (0, x + y) = Φ.symm (0, x) + Φ.symm (0, y) := by
            have : (((0 : E₁), x + y) : E₁ × E₂) = (0, x) + (0, y) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.snd h }
    let ψ₁₂ : E₁ →+ E₂ :=
      { toFun := fun x => (Φ.symm (x, 0)).2
        map_zero' := by change (Φ.symm 0).2 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ.symm (x + y, 0) = Φ.symm (x, 0) + Φ.symm (y, 0) := by
            have : ((x + y, (0 : E₂)) : E₁ × E₂) = (x, 0) + (y, 0) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.snd h }
    let ψ₂₁ : E₂ →+ E₁ :=
      { toFun := fun y => (Φ.symm (0, y)).1
        map_zero' := by change (Φ.symm 0).1 = 0; rw [map_zero]; rfl
        map_add' := fun x y => by
          have h : Φ.symm (0, x + y) = Φ.symm (0, x) + Φ.symm (0, y) := by
            have : (((0 : E₁), x + y) : E₁ × E₂) = (0, x) + (0, y) := by
              apply Prod.ext <;> simp
            rw [this, map_add]
          exact congrArg Prod.fst h }
    obtain ⟨m₁, hm₁⟩ := hEnd₁ φ₁₁
    obtain ⟨m₂, hm₂⟩ := hEnd₂ φ₂₂
    obtain ⟨n₁, hn₁⟩ := hEnd₁ ψ₁₁
    obtain ⟨n₂, hn₂⟩ := hEnd₂ ψ₂₂
    have hΦ_eq : ∀ p : E₁ × E₂, Φ p = (m₁ • p.1, m₂ • p.2) := by
      intro ⟨x, y⟩
      have hsplit : ((x, y) : E₁ × E₂) = (x, 0) + (0, y) := by
        apply Prod.ext <;> simp
      conv_lhs => rw [hsplit, map_add]
      apply Prod.ext
      · change φ₁₁ x + φ₂₁ y = m₁ • x
        rw [hm₁ x, hHom₂₁ φ₂₁ y, add_zero]
      · change φ₁₂ x + φ₂₂ y = m₂ • y
        rw [hHom₁₂ φ₁₂ x, hm₂ y, zero_add]
    have hΨ_eq : ∀ p : E₁ × E₂, Φ.symm p = (n₁ • p.1, n₂ • p.2) := by
      intro ⟨x, y⟩
      have hsplit : ((x, y) : E₁ × E₂) = (x, 0) + (0, y) := by
        apply Prod.ext <;> simp
      conv_lhs => rw [hsplit, map_add]
      apply Prod.ext
      · change ψ₁₁ x + ψ₂₁ y = n₁ • x
        rw [hn₁ x, hHom₂₁ ψ₂₁ y, add_zero]
      · change ψ₁₂ x + ψ₂₂ y = n₂ • y
        rw [hHom₁₂ ψ₁₂ x, hn₂ y, zero_add]
    have hm1n1 : n₁ * m₁ = 1 := by
      have h0 : n₁ * m₁ - 1 = 0 := hfaith₁ (n₁ * m₁ - 1) fun x => by
        have h := congrArg Prod.fst (Φ.symm_apply_apply (x, 0))
        rw [hΦ_eq, hΨ_eq] at h
        dsimp only at h
        rw [← mul_zsmul] at h
        rw [sub_zsmul, one_zsmul, h, add_neg_cancel]
      omega
    have hm2n2 : n₂ * m₂ = 1 := by
      have h0 : n₂ * m₂ - 1 = 0 := hfaith₂ (n₂ * m₂ - 1) fun y => by
        have h := congrArg Prod.snd (Φ.symm_apply_apply (0, y))
        rw [hΦ_eq, hΨ_eq] at h
        dsimp only at h
        rw [← mul_zsmul] at h
        rw [sub_zsmul, one_zsmul, h, add_neg_cancel]
      omega
    have hm1_unit : m₁ = 1 ∨ m₁ = -1 := by
      have h := congrArg Int.natAbs hm1n1
      rw [Int.natAbs_mul] at h
      have h1 : m₁.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left h
      omega
    have hm2_unit : m₂ = 1 ∨ m₂ = -1 := by
      have h := congrArg Int.natAbs hm2n2
      rw [Int.natAbs_mul] at h
      have h2 : m₂.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left h
      omega
    have hmemP : (P₁, -P₂) ∈ kerP P₁ P₂ := ⟨1, by simp⟩
    obtain ⟨k, hk⟩ := hΦ (P₁, -P₂) hmemP
    rw [hΦ_eq] at hk
    have hk1 : (m₁ - k) • P₁ = 0 := by
      have h := congrArg Prod.fst hk
      dsimp only at h
      rw [sub_zsmul, h, add_neg_cancel]
    have hk2 : (2 * k - m₂) • P₂ = 0 := by
      have h := congrArg Prod.snd hk
      dsimp only at h
      rw [zsmul_neg, ← mul_zsmul] at h
      have h' : m₂ • P₂ = (k * 2) • P₂ := neg_inj.mp h
      rw [sub_zsmul, Int.mul_comm 2 k, ← h', add_neg_cancel]
    obtain ⟨q₁, hq₁⟩ := (hord₁ (m₁ - k)).mp hk1
    obtain ⟨q₂, hq₂⟩ := (hord₂ (2 * k - m₂)).mp hk2
    rcases hm1_unit with rfl | rfl <;> rcases hm2_unit with rfl | rfl <;> omega
