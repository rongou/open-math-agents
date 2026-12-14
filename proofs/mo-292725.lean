import OMAStatements.S_mo_292725

-- Credit: @Aranduil
open Polynomial

private noncomputable def mirrorEquiv (R : Type) [CommRing R] [IsDomain R] : R[X] ≃* R[X] where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_involutive
  right_inv := mirror_involutive
  map_mul' x y := mirror_mul_of_domain x y

theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  classical
  intro R K _ _ _ _ _ _ f a hf ha
  let φ := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let p := taylor a f
  have hp : Irreducible p := (MulEquiv.irreducible_iff (taylorEquiv a).toRingEquiv.toMulEquiv).mpr hf
  have hp0 : IsUnit (p.coeff 0) := by simpa [p, taylor_coeff_zero] using ha
  have hq : Irreducible p.mirror := (MulEquiv.irreducible_iff (mirrorEquiv R)).mpr hp
  have hlead : IsUnit p.mirror.leadingCoeff := by
    rwa [mirror_leadingCoeff, trailingCoeff_eq_coeff_zero hp0.ne_zero]
  obtain ⟨v, hv⟩ := hlead
  let b := ((v⁻¹ : Rˣ) : R)
  have hb : IsUnit (C b : R[X]) := v⁻¹.isUnit.map C
  have hm : (C b * p.mirror).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [← hv]
    exact v.inv_mul)
  have hnorm := (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    ((irreducible_isUnit_mul hb).mpr hq)
  rw [Polynomial.map_mul] at hnorm
  have hmap : Irreducible (p.mirror.map φ) :=
    (irreducible_isUnit_mul (hb.map (Polynomial.mapRingHom φ))).mp hnorm
  have hp0' : (p.map φ).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact fun h => hp0.ne_zero (hφ (h.trans φ.map_zero.symm))
  have hcomm : p.mirror.map φ = (p.map φ).mirror := by
    ext i
    rw [coeff_map, coeff_mirror, coeff_mirror, coeff_map,
      natDegree_map_eq_of_injective hφ, natTrailingDegree_eq_zero.mpr (Or.inr hp0.ne_zero),
      natTrailingDegree_eq_zero.mpr (Or.inr hp0')]
  rw [hcomm] at hmap
  have ht : Irreducible (p.map φ) := (MulEquiv.irreducible_iff (mirrorEquiv K)).mp hmap
  rw [show p = taylor a f from rfl, map_taylor] at ht
  exact (MulEquiv.irreducible_iff (taylorEquiv (φ a)).toRingEquiv.toMulEquiv).mp ht
