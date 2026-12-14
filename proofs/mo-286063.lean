import OMAStatements.S_mo_286063

open OMA.S_mo_286063

open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_286063

instance instEtRC : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

lemma noHom (φ : ℂ →+* ℝ) : False := by
  have h : φ Complex.I * φ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (φ Complex.I)]

end OMA.P_mo_286063

theorem OMA.solution : type_of% @OMA.S_mo_286063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsFinite.SpecMap_iff]
    change (algebraMap ℝ ℂ).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    change RingHom.Etale (algebraMap ℝ ℂ)
    rw [RingHom.Etale, toAlgebra_algebraMap]
    exact OMA.P_mo_286063.instEtRC
  · infer_instance
  · exact ⟨fun f => OMA.P_mo_286063.noHom (Spec.preimage f).hom⟩
