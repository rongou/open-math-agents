import OMAStatements.S_mo_507456
import Mathlib

-- Problem: mo-507456
-- Upstream: https://mathoverflow.net/questions/507456
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_507456

open scoped TensorProduct

universe u

theorem smooth_model {R A : Type u} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra (FractionRing R) A] [Algebra.Smooth (FractionRing R) A] :
    OMA.S_mo_507456.HasSmoothAffineModel R A := by
  classical
  let K := FractionRing R
  obtain ⟨S, B, hB, hAlg, hfg, hsm, ⟨e⟩⟩ :=
    Algebra.Smooth.exists_subalgebra_fg R K A
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) s
  have hle : Submonoid.powers (d : R) ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr d.property
  let T := Localization.subalgebra.ofField K (Submonoid.powers (d : R)) hle
  have hST : S ≤ T := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨a, ha⟩ := hd x hx
    change algebraMap R K a = (d : R) • x at ha
    have hdn : algebraMap R K (d : R) ≠ 0 :=
      fun h => nonZeroDivisors.ne_zero d.property ((IsFractionRing.to_map_eq_zero_iff).mp h)
    change ∃ (a r : R) (_ : r ∈ Submonoid.powers (d : R)),
      x = algebraMap R K a * (algebraMap R K r)⁻¹
    refine ⟨a, d, Submonoid.mem_powers _, ?_⟩
    rw [← div_eq_mul_inv, eq_div_iff hdn, mul_comm, ← Algebra.smul_def, ← ha]
  let : Algebra S T := (Subalgebra.inclusion hST).toRingHom.toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower S T K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsLocalization.Away (d : R) T :=
    Localization.subalgebra.isLocalization_ofField K _ hle
  let : Algebra.Smooth R T := Algebra.Smooth.of_isLocalization_Away (d : R)
  let : SMulCommClass S R T := SMulCommClass.of_commMonoid S R T
  let C := T ⊗[S] B
  let : Algebra T C := Algebra.TensorProduct.leftAlgebra
  let : Algebra R C := Algebra.TensorProduct.leftAlgebra
  let : IsScalarTower R T C := TensorProduct.isScalarTower_left
  let : Algebra.Smooth T C := inferInstance
  let : Algebra.Smooth R C := Algebra.Smooth.comp R T C
  refine ⟨C, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let : TensorProduct.CompatibleSMul R T K C :=
    IsLocalization.tensorProduct_compatibleSMul (Submonoid.powers (d : R)) T K C
  exact (Algebra.TensorProduct.equivOfCompatibleSMul R T K K C).symm.trans
    ((Algebra.TensorProduct.cancelBaseChange S T K K B).trans e.symm)

end OMA.Aux_mo_507456

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507456.main) := by
  rintro ⟨R, hR, hD, hReg, A, hA, hHopf, hTor, hNo⟩
  let : Algebra.Smooth (FractionRing R) A := hTor.1
  exact hNo OMA.Aux_mo_507456.smooth_model
