import OMAStatements.S_mo_455414

open Function FreeGroup Subgroup QuotientGroup

theorem OMA.solution : type_of% @OMA.S_mo_455414.main := by
  refine ⟨fun _ _ N _ _ => Group.fg_of_surjective (mk'_surjective N), fun G _ N _ hG =>
    ⟨fun hQ => ?_, Group.IsFinitelyPresented.quotient N⟩⟩
  classical
  obtain ⟨n, φ, hφ, -⟩ := hG.out
  obtain ⟨m, ψ, hψ, S, hSf, hS⟩ := hQ.out
  let α := (mk' N).comp φ
  have hα : Surjective α := (mk'_surjective N).comp hφ
  let θ := lift fun i : Fin n => surjInv hψ (α (of i))
  let η := lift fun j : Fin m => surjInv hα (ψ (of j))
  have hθ : ψ.comp θ = α := ext_hom _ _ fun i => by simp [θ, surjInv_eq hψ]
  have hη : α.comp η = ψ := ext_hom _ _ fun j => by simp [η, surjInv_eq hα]
  let T := η '' S ∪ Set.range fun i : Fin n => (of i)⁻¹ * η (θ (of i))
  have hker : α.ker = normalClosure T := le_antisymm ?_ (normalClosure_le_normal ?_)
  · have hk : (N.comap φ).IsFinitelyNormallyGenerated :=
      ⟨T, (hSf.image _).union (Set.finite_range _), by
        rw [← ker_mk' N, MonoidHom.comap_ker]; exact hker.symm⟩
    simpa [map_comap_eq_self_of_surjective hφ] using hk.map hφ
  · intro w hw
    have h1 : θ w ∈ normalClosure S := hS.symm ▸ (by simpa [← MonoidHom.comp_apply, hθ] using hw)
    have h2 : η (θ w) ∈ normalClosure T := normalClosure_mono Set.subset_union_left
      ((normalClosure_le_normal fun s hs => subset_normalClosure ⟨s, hs, rfl⟩ :
        normalClosure S ≤ (normalClosure (η '' S)).comap η) h1)
    have h3 : (mk' (normalClosure T)).comp (η.comp θ) = mk' (normalClosure T) :=
      ext_hom _ _ fun i => by
        simp [eq_comm, QuotientGroup.eq]; exact subset_normalClosure (Or.inr ⟨i, rfl⟩)
    exact (eq_one_iff _).1 ((DFunLike.congr_fun h3 w).symm.trans ((eq_one_iff _).2 h2))
  · rintro _ (⟨s, hs, rfl⟩ | ⟨i, rfl⟩)
    · have : s ∈ ψ.ker := hS ▸ subset_normalClosure hs
      simpa [← MonoidHom.comp_apply α η, hη] using this
    · simp [MonoidHom.mem_ker, ← MonoidHom.comp_apply α η, hη, ← MonoidHom.comp_apply ψ θ, hθ]
