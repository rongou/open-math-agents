import OMAStatements.S_mo_215026
open OMA.S_mo_215026
open MeasureTheory Set
open scoped ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215026.main) := by
  intro h
  let D : ℝ → Submodule ℝ ℝ := fun _ => ⊥
  let F : ℝ × ℝ → ℝ := Prod.snd
  have hp : ∀ y : ℝ, ∃ (U : Set ℝ) (p : ℝ → ℝ), IsOpen U ∧ y ∈ U ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ p U ∧
        ∀ z ∈ U, Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z) ∧
          LinearMap.ker (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z).toLinearMap = D z := by
    intro y
    refine ⟨univ, id, isOpen_univ, mem_univ _, contMDiff_id.contMDiffOn, ?_⟩
    intro z hz
    simp [D, Function.Surjective]
    rfl
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F := contMDiff_snd
  have hr : ∀ x : ℝ × ℝ, LinearMap.range
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F x).toLinearMap ⊔ D (F x) = ⊤ := by
    intro x
    have hsurj : Function.Surjective
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd x) := by
      rw [mfderiv_snd]
      intro s
      exact ⟨(0, s), rfl⟩
    have hrange : LinearMap.range
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F x).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    calc
      _ = ⊤ ⊔ D (F x) := congrArg (fun q : Submodule ℝ ℝ => q ⊔ D (F x)) hrange
      _ = ⊤ := top_sup_eq _
  have he := h ℝ ℝ ℝ ℝ ℝ ℝ ℝ D F hp hF hr 0
  have hb : ∀ s : ℝ, ¬ ∀ m : ℝ, LinearMap.range
       (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => F (x, s)) m).toLinearMap ⊔
            D (F (m, s)) = ⊤ := by
    intro s hs
    have ht := hs 0
    simp only [F, D, mfderiv_const, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.range_zero] at ht
    have hbot : (⊥ : Submodule ℝ ℝ) ⊔ ⊥ = ⊤ := ht
    have hne : (⊥ : Submodule ℝ ℝ) ≠ ⊤ := bot_ne_top
    exact hne (by simpa only [sup_idem] using hbot)
  have hset : {s : ℝ | ¬ ∀ m : ℝ, LinearMap.range
       (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => F (x, s)) m).toLinearMap ⊔
            D (F (m, s)) = ⊤} = univ := eq_univ_of_forall hb
  rw [hset, inter_univ] at he
  change volume ((id : ℝ → ℝ) '' univ) = 0 at he
  rw [image_id] at he
  have hI : volume (Icc (0 : ℝ) 1) ≤ volume (univ : Set ℝ) :=
    measure_mono (subset_univ _)
  rw [Real.volume_Icc, he] at hI
  norm_num at hI
