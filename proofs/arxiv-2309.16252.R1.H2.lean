import OMAReductions.R_arxiv_2309_16252_R1

-- Step arxiv-2309.16252.R1.H2: hypothesis H2 of reduction arxiv-2309.16252.R1
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1.H2 := by
  intro n w
  dsimp only
  set R : Set (FreeGroup (Fin n)) := Set.range fun i => FreeGroup.of i * (w i).val⁻¹
  constructor
  · rw [eq_top_iff]
    intro x _
    refine PresentedGroup.generated_by R (commutator (PresentedGroup R)) (fun i => ?_) x
    have hmem : FreeGroup.of i * (w i).val⁻¹ ∈ R := ⟨i, rfl⟩
    have heq : (PresentedGroup.of i : PresentedGroup R) = PresentedGroup.mk R (w i).val :=
      PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
    rw [heq]
    have hmap : Subgroup.map (PresentedGroup.mk R) (commutator (FreeGroup (Fin n))) ≤
        commutator (PresentedGroup R) := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hmap ⟨(w i).val, (w i).prop, rfl⟩
  · intro H _ f hf hfw
    have hker : ∀ x ∈ Subgroup.normalClosure R, f x = 1 := by
      have hle : Subgroup.normalClosure R ≤ f.ker := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨i, rfl⟩
        change f (FreeGroup.of i * (w i).val⁻¹) = 1
        rw [map_mul, map_inv, hfw i, mul_inv_cancel]
      exact fun x hx => MonoidHom.mem_ker.mp (hle hx)
    refine ⟨QuotientGroup.lift (Subgroup.normalClosure R) f hker, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨PresentedGroup.mk R x, rfl⟩
