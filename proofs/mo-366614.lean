import OMAStatements.S_mo_366614
open OMA.S_mo_366614

def omaLiftTranslation {A : Type} [CommRing A] [Algebra ℂ A]
    (ε : A →ₐ[ℂ] ℂ) (z w : ℂ) : Lift ε z ≃ Lift ε w where
  toFun a := ⟨a.val + algebraMap ℂ A (w - z), by
    rw [map_add, ε.commutes, a.property]
    change z + (w - z) = w
    abel⟩
  invFun a := ⟨a.val - algebraMap ℂ A (w - z), by
    rw [map_sub, ε.commutes, a.property]
    change w - (w - z) = z
    abel⟩
  left_inv a := Subtype.ext (add_sub_cancel_right _ _)
  right_inv a := Subtype.ext (sub_add_cancel _ _)

theorem OMA.solution : type_of% @OMA.S_mo_366614.main := by
  refine ⟨starRingEnd ℂ, Complex.continuous_conj, ?_, ?_⟩
  · intro h
    let D := fderiv ℂ (starRingEnd ℂ) (0 : ℂ)
    have hD : HasFDerivAt (starRingEnd ℂ) (D.restrictScalars ℝ) (0 : ℂ) :=
      (h 0).hasFDerivAt.restrictScalars ℝ
    have hc : HasFDerivAt (starRingEnd ℂ) Complex.conjCLE.toContinuousLinearMap (0 : ℂ) :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
    have he := hD.unique hc
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) he
    have hi := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) he
    change D 1 = starRingEnd ℂ 1 at h1
    change D Complex.I = starRingEnd ℂ Complex.I at hi
    rw [map_one (starRingEnd ℂ)] at h1
    have hDi : D Complex.I = Complex.I := by
      calc
        D Complex.I = D (Complex.I • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
        _ = Complex.I • D 1 := D.map_smul _ _
        _ = Complex.I := by rw [h1, smul_eq_mul, mul_one]
    rw [hDi] at hi
    have him := congrArg Complex.im hi
    norm_num at him
  · refine ⟨fun A _ _ _ ε _ z => omaLiftTranslation ε z (starRingEnd ℂ z), ?_, ?_⟩
    · intro A B _ _ _ _ _ _ ε δ hε hδ g hg z a
      change g a.val + algebraMap ℂ B (starRingEnd ℂ z - z) =
        g (a.val + algebraMap ℂ A (starRingEnd ℂ z - z))
      rw [map_add, g.commutes]
    · intro ε hε z a
      change a.val.snd + 0 = a.val.snd
      exact add_zero _
