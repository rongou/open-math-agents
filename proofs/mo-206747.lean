import OMAStatements.S_mo_206747
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Algebra.Group.Equiv.Basic

open OMA.S_mo_206747

theorem OMA.solution : type_of% @OMA.S_mo_206747.main := by
  constructor
  · intro N ν hν
    let E := EuclideanSpace ℝ (Fin (N + 1))
    let H : Submodule ℝ E := (Submodule.span ℝ {ν})ᗮ
    have hinner_ν : inner ℝ ν ν = 1 := by
      rw [real_inner_self_eq_norm_sq, hν, one_pow]
    let toFun : (H × ℝ) →ₗ[ℝ] E :=
      { toFun := fun p => (p.1 : E) + p.2 • ν
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
          abel
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul,
            RingHom.id_apply, smul_add, mul_smul] }
    let invFun : E → H × ℝ := fun x =>
      (⟨x - (inner ℝ x ν) • ν, by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨a, rfl⟩ := hu
        rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
          real_inner_comm ν x, hinner_ν]
        simp only [conj_trivial]
        ring⟩, inner ℝ x ν)
    have hleft : Function.LeftInverse invFun toFun := by
      intro ⟨v, t⟩
      have hv_orth : inner ℝ (v : E) ν = 0 := by
        have hmem : (v : E) ∈ (Submodule.span ℝ {ν})ᗮ := v.2
        rw [Submodule.mem_orthogonal] at hmem
        rw [real_inner_comm]
        exact hmem ν (Submodule.subset_span rfl)
      have hinner_val : inner ℝ ((v : E) + t • ν) ν = t := by
        rw [inner_add_left, inner_smul_left, hv_orth, hinner_ν]
        simp
      refine Prod.ext (Subtype.ext ?_) hinner_val
      change ((v : E) + t • ν - inner ℝ ((v : E) + t • ν) ν • ν) = (v : E)
      rw [hinner_val, add_sub_cancel_right]
    have hright : Function.RightInverse invFun toFun := by
      intro x
      change (x - (inner ℝ x ν) • ν) + (inner ℝ x ν) • ν = x
      exact sub_add_cancel x _
    let Φ : (H × ℝ) ≃ₗ[ℝ] E :=
      { toFun := toFun
        map_add' := toFun.map_add
        map_smul' := toFun.map_smul
        invFun := invFun
        left_inv := hleft
        right_inv := hright }
    refine ⟨Φ, fun v t => rfl, fun x => ⟨rfl, rfl⟩⟩
  · intro B G P _ _ _ ι i₁ i₂ hcomm huniv
    have hi_eq : i₁ = i₂ := by
      ext g
      have h := congrArg (fun f => f (ι.symm g)) hcomm
      simpa using h
    have hid_comm : (MonoidHom.id G).comp ι.toMonoidHom = (MonoidHom.id G).comp ι.toMonoidHom := rfl
    obtain ⟨φ, ⟨hφ1, _⟩, _⟩ := huniv G (MonoidHom.id G) (MonoidHom.id G) hid_comm
    have hcomp_eq : (i₁.comp φ).comp i₁ = i₁ ∧ (i₁.comp φ).comp i₂ = i₂ := by
      constructor
      · rw [MonoidHom.comp_assoc, hφ1, MonoidHom.comp_id]
      · rw [← hi_eq, MonoidHom.comp_assoc, hφ1, MonoidHom.comp_id]
    have hid_eq : (MonoidHom.id P).comp i₁ = i₁ ∧ (MonoidHom.id P).comp i₂ = i₂ :=
      ⟨MonoidHom.id_comp i₁, MonoidHom.id_comp i₂⟩
    obtain ⟨_, _, huniqP⟩ := huniv P i₁ i₂ hcomm
    have hiφ : i₁.comp φ = MonoidHom.id P :=
      (huniqP (i₁.comp φ) hcomp_eq).trans (huniqP (MonoidHom.id P) hid_eq).symm
    let e : P ≃* G :=
      { toFun := φ
        invFun := i₁
        left_inv := fun p => congrArg (fun f => f p) hiφ
        right_inv := fun g => congrArg (fun f => f g) hφ1
        map_mul' := φ.map_mul }
    exact ⟨hi_eq, e, rfl⟩
