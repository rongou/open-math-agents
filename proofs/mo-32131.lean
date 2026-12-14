import OMAStatements.S_mo_32131
import Mathlib

-- Problem: mo-32131
-- Upstream: https://mathoverflow.net/questions/32131
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_32131

open OMA.S_mo_32131
open MvPowerSeries

theorem const_zeta : constantCoeff zeta = 1 := rfl

theorem sqrt_exists : ∃ f : Series, constantCoeff f = 1 ∧ f ^ 2 = zeta := by
  have h0 : constantCoeff (zeta - 1) = 0 := by simp [const_zeta]
  have hs : PowerSeries.HasSubst (zeta - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero h0
  let E : PowerSeries ℚ →ₐ[ℚ] Series := PowerSeries.substAlgHom hs
  let b := PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
  have hb : b ^ 2 = 1 + PowerSeries.X := by
    rw [pow_two]
    change PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) *
      PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) = _
    rw [← PowerSeries.binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
    simpa using (PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1)
  refine ⟨E b, ?_, ?_⟩
  · change constantCoeff (PowerSeries.substAlgHom hs b) = 1
    rw [PowerSeries.coe_substAlgHom, PowerSeries.constantCoeff_subst hs]
    rw [finsum_eq_single _ 0]
    · simp [b]
    · intro n hn
      simp [h0, hn]
  · rw [← map_pow, hb, map_add, map_one]
    change 1 + PowerSeries.substAlgHom hs PowerSeries.X = zeta
    rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs]
    ring

end OMA.Aux_mo_32131

theorem OMA.solution : type_of% @OMA.S_mo_32131.main := by
  open OMA.S_mo_32131 OMA.Aux_mo_32131 MvPowerSeries in
  let p : Prime := ⟨2, Nat.prime_two⟩
  let d : Derivation ℚ Series Series := MvPowerSeries.pderiv ℚ p
  have hd : MvPowerSeries.constantCoeff (d zeta) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.coeff 0 (MvPowerSeries.pderiv ℚ p zeta) = 1
    rw [MvPowerSeries.coeff_pderiv]
    change (1 : ℚ) * ((0 : ℕ) + 1) = 1
    norm_num
  let D : Derivation ℚ Series Series := (d zeta)⁻¹ • d
  have hD : D zeta = 1 := by
    change ((d zeta)⁻¹ • d) zeta = 1
    rw [Derivation.smul_apply, smul_eq_mul]
    exact MvPowerSeries.inv_mul_cancel _ (by rw [hd]; norm_num)
  obtain ⟨f, hf, hfs⟩ := sqrt_exists
  refine ⟨D, f, ?_, hf, hfs, ?_⟩
  · intro k
    rw [Derivation.leibniz_pow, hD, smul_eq_mul, mul_one, nsmul_eq_mul]
  · have hh := congrArg D hfs
    rw [Derivation.leibniz_pow, hD] at hh
    simpa [smul_eq_mul, nsmul_eq_mul, mul_assoc] using hh
