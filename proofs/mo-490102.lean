import OMAStatements.S_mo_490102

theorem OMA.solution : type_of% @OMA.S_mo_490102.main := by
  intro r B _ θ R _ hker
  set S := Subgroup.closure
          (Set.range (fun i : Fin r => (FreeGroup.of i, FreeGroup.of i)) ∪
            (fun w : FreeGroup (Fin r) => ((1 : FreeGroup (Fin r)), w)) '' R) with hS
  apply le_antisymm
  · have hdiag : ∀ u : FreeGroup (Fin r), (u, u) ∈ S := by
      intro u
      let Δ : FreeGroup (Fin r) →* FreeGroup (Fin r) × FreeGroup (Fin r) :=
        MonoidHom.prod (MonoidHom.id _) (MonoidHom.id _)
      have hle : (⊤ : Subgroup (FreeGroup (Fin r))) ≤ S.comap Δ := by
        rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
      exact hle (Subgroup.mem_top u)
    let N : Subgroup (FreeGroup (Fin r)) := S.comap (MonoidHom.inr _ _)
    have hNn : N.Normal := by
      constructor
      intro k hk g
      rw [Subgroup.mem_comap, MonoidHom.inr_apply] at hk ⊢
      have e : ((1 : FreeGroup (Fin r)), g * k * g⁻¹) = (g, g) * (1, k) * (g, g)⁻¹ := by
        ext <;> simp
      rw [e]
      exact S.mul_mem (S.mul_mem (hdiag g) hk) (S.inv_mem (hdiag g))
    have hRN : R ⊆ N := by
      intro w hw
      rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.inr_apply]
      exact Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)
    have hkerN : θ.ker ≤ N := by
      rw [hker]
      exact Subgroup.normalClosure_le_normal hRN
    rintro ⟨u, v⟩ huv
    have huv' : θ u = θ v := huv
    have hk : u⁻¹ * v ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, huv', inv_mul_cancel]
    have h1 : ((1 : FreeGroup (Fin r)), u⁻¹ * v) ∈ S := by
      have := hkerN hk
      rwa [Subgroup.mem_comap, MonoidHom.inr_apply] at this
    have e : (u, v) = (u, u) * (1, u⁻¹ * v) := by ext <;> simp
    rw [e]
    exact S.mul_mem (hdiag u) h1
  · rw [Subgroup.closure_le]
    rintro p (⟨i, rfl⟩ | ⟨w, hw, rfl⟩)
    · show θ (FreeGroup.of i) = θ (FreeGroup.of i)
      rfl
    · show θ 1 = θ w
      have hw' : w ∈ θ.ker := by rw [hker]; exact Subgroup.subset_normalClosure hw
      rw [MonoidHom.mem_ker] at hw'
      rw [hw', map_one]
