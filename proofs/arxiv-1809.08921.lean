import OMAStatements.S_arxiv_1809_08921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, f', u, u', h1, h2, h3, h4, h5, h6⟩
    let U : G ≃ₜ* H :=
      { toFun := u'
        invFun := u
        left_inv := h3
        right_inv := h4
        map_mul' := map_mul u'
        continuous_toFun := map_continuous u'
        continuous_invFun := map_continuous u }
    refine ⟨U, LinearIsometryEquiv.ofSurjective f h2.surjective, fun g v => ?_⟩
    have h := h5 (u' g) v
    rw [h3 g] at h
    exact h
  · rintro ⟨U, F, h⟩
    let u : H →ₜ* G :=
      { toMonoidHom := U.symm.toMulEquiv.toMonoidHom
        continuous_toFun := U.symm.continuous_toFun }
    let u' : G →ₜ* H :=
      { toMonoidHom := U.toMulEquiv.toMonoidHom
        continuous_toFun := U.continuous_toFun }
    refine ⟨F.toLinearIsometry, F.symm.toLinearIsometry, u, u', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun v => F.symm_apply_apply v
    · exact fun w => F.apply_symm_apply w
    · exact fun g => U.symm_apply_apply g
    · exact fun x => U.apply_symm_apply x
    · intro x v
      have h' := h (U.symm x) v
      rw [U.apply_symm_apply] at h'
      exact h'
    · intro g w
      have h' := h g (F.symm w)
      rw [F.apply_symm_apply] at h'
      show F.symm (τ (U g) w) = ρ g (F.symm w)
      rw [← h', F.symm_apply_apply]
