import OMAStatements.S_mo_469005

open scoped TensorProduct
open OMA.S_mo_469005

theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e z
  let _ : Algebra (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L) :=
    (integerTensorMap p K L).toRingHom.toAlgebra
  have : IsScalarTower ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
      (K ⊗[ℚ_[p]] L) :=
    IsScalarTower.of_algebraMap_eq fun r => ((integerTensorMap p K L).commutes r).symm
  have : Algebra.IsIntegral ℤ_[p]
      (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) := by
    refine ⟨fun x => ?_⟩
    induction x using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul a b =>
      have ha : IsIntegral ℤ_[p] (a ⊗ₜ[ℤ_[p]] (1 : integralClosure ℤ_[p] L)) := by
        have ha' : IsIntegral ℤ_[p] a := (integralClosure.isIntegral (R := ℤ_[p]) (A := K) a)
        exact ha'.map (Algebra.TensorProduct.includeLeft :
          integralClosure ℤ_[p] K →ₐ[ℤ_[p]]
            integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
      have hb : IsIntegral ℤ_[p] ((1 : integralClosure ℤ_[p] K) ⊗ₜ[ℤ_[p]] b) := by
        have hb' : IsIntegral ℤ_[p] b := (integralClosure.isIntegral (R := ℤ_[p]) (A := L) b)
        exact hb'.map (Algebra.TensorProduct.includeRight :
          integralClosure ℤ_[p] L →ₐ[ℤ_[p]]
            integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
      simpa using ha.mul hb
    | add x y hx hy => exact hx.add hy
  constructor
  · intro hz i
    have hzZ : IsIntegral ℤ_[p] z :=
      isIntegral_trans (R := ℤ_[p]) z hz
    have hmap := hzZ.map ((Pi.evalAlgHom ℚ_[p] E i).restrictScalars ℤ_[p] |>.comp
      (e.toAlgHom.restrictScalars ℤ_[p]))
    simpa using hmap
  · intro hzi
    let _ : Fintype ι := Fintype.ofFinite ι
    choose P hPm hPe using hzi
    let Q : Polynomial ℤ_[p] := ∏ i : ι, P i
    have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => hPm i
    have hQe : Polynomial.aeval (e z) Q = 0 := by
      ext i
      simp only [Q, map_prod, Finset.prod_apply, Pi.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      change (Pi.evalAlgHom ℤ_[p] E i) (Polynomial.aeval (e z) (P i)) = 0
      rw [← Polynomial.aeval_algHom_apply]
      simpa [Polynomial.aeval_def] using hPe i
    have hQz : Polynomial.aeval z Q = 0 := by
      apply e.injective
      rw [map_zero]
      change (e.toAlgHom.restrictScalars ℤ_[p]) (Polynomial.aeval z Q) = 0
      rw [← Polynomial.aeval_algHom_apply]
      simpa using hQe
    have hzZ : IsIntegral ℤ_[p] z := ⟨Q, hQm, by simpa [Polynomial.aeval_def] using hQz⟩
    exact hzZ.tower_top
