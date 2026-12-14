import OMAStatements.S_mo_49335

open UniformSpace

private noncomputable def extendEquiv {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗᵢ[ℝ] V) : Completion V ≃ₗᵢ[ℝ] Completion V where
  toFun := Completion.map e
  invFun := Completion.map e.symm
  left_inv x := by
    refine Completion.induction_on x
      (isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id) ?_
    intro v
    rw [Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.symm.isometry.uniformContinuous]
    simp
  right_inv x := by
    refine Completion.induction_on x
      (isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id) ?_
    intro v
    rw [Completion.map_coe e.symm.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous]
    simp
  map_add' x y := by
    refine Completion.induction_on₂ x y
      (isClosed_eq (Completion.continuous_map.comp continuous_add) (by fun_prop)) ?_
    intro u v
    rw [← Completion.coe_add, Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous,
        map_add, Completion.coe_add]
  map_smul' c x := by
    refine Completion.induction_on x
      (isClosed_eq (Completion.continuous_map.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp Completion.continuous_map)) ?_
    intro v
    simp only [RingHom.id_apply]
    rw [← Completion.coe_smul, Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous, map_smul, Completion.coe_smul]
  norm_map' x := by
    refine Completion.induction_on x
      (isClosed_eq (continuous_norm.comp Completion.continuous_map) continuous_norm) ?_
    intro v
    change ‖Completion.map e (v : Completion V)‖ = ‖(v : Completion V)‖
    rw [Completion.map_coe e.isometry.uniformContinuous, Completion.norm_coe, Completion.norm_coe,
        e.norm_map]

theorem OMA.solution : type_of% @OMA.S_mo_49335.main := by
  intro G V _ _ _ ρ
  let ρHat : G →* (Completion V ≃ₗᵢ[ℝ] Completion V) :=
    { toFun := fun g => extendEquiv (ρ g)
      map_one' := by
        ext x
        refine Completion.induction_on x
          (isClosed_eq Completion.continuous_map continuous_id) ?_
        intro v
        change Completion.map (ρ 1) (v : Completion V) = (v : Completion V)
        rw [Completion.map_coe (ρ 1).isometry.uniformContinuous, map_one]
        rfl
      map_mul' := fun g h => by
        ext x
        refine Completion.induction_on x
          (isClosed_eq Completion.continuous_map
            (Completion.continuous_map.comp Completion.continuous_map)) ?_
        intro v
        change Completion.map (ρ (g * h)) (v : Completion V) =
          Completion.map (ρ g) (Completion.map (ρ h) (v : Completion V))
        rw [Completion.map_coe (ρ (g * h)).isometry.uniformContinuous,
            Completion.map_coe (ρ h).isometry.uniformContinuous,
            Completion.map_coe (ρ g).isometry.uniformContinuous, map_mul]
        rfl }
  refine ⟨ρHat, ?_, ?_⟩
  · intro g v
    exact Completion.map_coe (ρ g).isometry.uniformContinuous v
  · intro ψ hψ
    ext g x
    refine Completion.induction_on x
      (isClosed_eq (ψ g).continuous (ρHat g).continuous) ?_
    intro v
    rw [hψ g v]
    exact (Completion.map_coe (ρ g).isometry.uniformContinuous v).symm
