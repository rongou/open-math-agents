import OMAStatements.S_mo_299416
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Complex.Basic

open OMA.S_mo_299416

theorem OMA.solution : type_of% @OMA.S_mo_299416.main := by
  intro X _ _ Y
  have hclosed : IsClosed (annihilator Y : Set (StrongDual ℂ X)) := by
    have heq : (annihilator Y : Set (StrongDual ℂ X)) =
        ⋂ y : Y, {f : StrongDual ℂ X | f y = 0} := by
      ext f
      simp [annihilator]
    rw [heq]
    refine isClosed_iInter (fun y => ?_)
    exact isClosed_eq (ContinuousLinearMap.apply ℂ ℂ (y : X)).continuous continuous_const
  have hsurj : Function.Surjective (restrictDual Y) := by
    intro g
    obtain ⟨f, hf, _⟩ := exists_extension_norm_eq Y g
    refine ⟨f, ?_⟩
    ext y
    exact hf y
  have hker : LinearMap.ker (restrictDual Y) = annihilator Y := by
    ext f
    simp only [LinearMap.mem_ker, restrictDual, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, zero_apply]
    rfl
  refine ⟨hclosed, hsurj, hker, ?_⟩
  let e : (StrongDual ℂ X ⧸ annihilator Y) ≃ₗ[ℂ] StrongDual ℂ Y :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((restrictDual Y).quotKerEquivOfSurjective hsurj)
  have he_mk : ∀ f : StrongDual ℂ X, e (Submodule.Quotient.mk f) = restrictDual Y f := by
    intro f
    rfl
  have hres_le : ∀ f : StrongDual ℂ X, ‖restrictDual Y f‖ ≤ ‖f‖ := by
    intro f
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (fun y => ?_)
    change ‖f (y : X)‖ ≤ ‖f‖ * ‖(y : X)‖
    exact f.le_opNorm (y : X)
  have hnorm : ∀ q : StrongDual ℂ X ⧸ annihilator Y, ‖e q‖ = ‖q‖ := by
    intro q
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add (fun ε hε => ?_)
      obtain ⟨f, rfl, hf⟩ := Submodule.Quotient.norm_mk_lt q hε
      rw [he_mk]
      exact le_trans (hres_le f) (le_of_lt hf)
    · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (annihilator Y) q
      rw [he_mk]
      obtain ⟨F, hF_ext, hF_norm⟩ := exists_extension_norm_eq Y (restrictDual Y f)
      have hdiff : F - f ∈ annihilator Y := by
        intro y
        simp only [ContinuousLinearMap.sub_apply, sub_eq_zero]
        exact hF_ext y
      have hmk_eq : (Submodule.Quotient.mk f : StrongDual ℂ X ⧸ annihilator Y) =
          Submodule.Quotient.mk F := by
        rw [Submodule.Quotient.eq]
        simpa [neg_sub] using (annihilator Y).neg_mem hdiff
      rw [hmk_eq, ← hF_norm]
      exact Submodule.Quotient.norm_mk_le (annihilator Y) F
  refine ⟨{ e with norm_map' := hnorm }, he_mk⟩
