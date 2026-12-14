import OMAStatements.S_mo_347975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347975.main := by
  intro V J E _ _ _ _ _ q hq onto _ _ _ r hr f hf det_tensor b
  obtain ⟨v, rfl⟩ := onto b
  obtain ⟨e, hv, he⟩ := hq v
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hqe : ∀ w, q w = e w := fun w => congrFun he w
  -- local section of multiplication by r on J
  let σ : e.target → J := fun u => q ((r : ℂ)⁻¹ • e.symm (u : J))
  have hσc : Continuous σ := by
    refine hq.continuous.comp ?_
    refine Continuous.const_smul ?_ _
    exact e.continuousOn_symm.restrict
  have hσ : ∀ u : e.target, r • σ u = (u : J) := by
    intro u
    show r • q ((r : ℂ)⁻¹ • e.symm (u : J)) = (u : J)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hrC, one_smul,
      hqe, e.right_inv u.2]
  have h1 : ∀ x : f ⁻¹' e.target, f (-σ ⟨f x, x.2⟩ +ᵥ (x : E)) = 0 := by
    intro x
    rw [det_tensor, smul_neg, hσ]
    simp
  have h2 : ∀ p : e.target × {y : E // f y = 0}, f (σ p.1 +ᵥ (p.2 : E)) = (p.1 : J) := by
    intro p
    rw [det_tensor, hσ, p.2.2, add_zero]
  have hfc : Continuous (fun x : f ⁻¹' e.target => (⟨f x, x.2⟩ : e.target)) :=
    Continuous.subtype_mk (hf.comp continuous_subtype_val) _
  refine ⟨e.target, e.open_target, ?_, ?_⟩
  · rw [hqe]
    exact e.map_source hv
  · refine ⟨{ toFun := fun x => (⟨f x, x.2⟩, ⟨-σ ⟨f x, x.2⟩ +ᵥ (x : E), h1 x⟩)
              invFun := fun p => ⟨σ p.1 +ᵥ (p.2 : E), by
                show f (σ p.1 +ᵥ (p.2 : E)) ∈ e.target
                rw [h2]
                exact p.1.2⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, ?_⟩
    · intro x
      apply Subtype.ext
      show σ ⟨f x, x.2⟩ +ᵥ (-σ ⟨f x, x.2⟩ +ᵥ (x : E)) = (x : E)
      rw [vadd_vadd, add_neg_cancel, zero_vadd]
    · intro p
      have hp : (⟨f (σ p.1 +ᵥ (p.2 : E)), by
          show f (σ p.1 +ᵥ (p.2 : E)) ∈ e.target
          rw [h2]
          exact p.1.2⟩ : e.target) = p.1 := Subtype.ext (h2 p)
      refine Prod.ext ?_ ?_
      · exact hp
      · apply Subtype.ext
        show -σ ⟨f (σ p.1 +ᵥ (p.2 : E)), _⟩ +ᵥ (σ p.1 +ᵥ (p.2 : E)) = (p.2 : E)
        rw [hp, vadd_vadd, neg_add_cancel, zero_vadd]
    · exact hfc.prodMk
        (Continuous.subtype_mk ((hσc.comp hfc).neg.vadd continuous_subtype_val) _)
    · exact Continuous.subtype_mk
        ((hσc.comp continuous_fst).vadd (continuous_subtype_val.comp continuous_snd)) _
    · intro x
      rfl
