import OMAStatements.S_mo_319950

open OMA.S_mo_319950

theorem OMA.solution : type_of% @OMA.S_mo_319950.main := by
  intro K L _ _ _ _ _ _ _ _ ψ ν f x
  have hL : ∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) * (ν y : ℂ) *
        f (Units.map (Algebra.norm K) y) =
      (ν x : ℂ)⁻¹ * ∑ t : Lˣ, ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) *
        f ((Units.map (Algebra.norm K) x)⁻¹ * Units.map (Algebra.norm K) t) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft x⁻¹), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_mulLeft, map_mul, map_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ (Units.ne_zero x)]
    ring
  have hR : ∀ t : Lˣ, ∑ u : Kˣ, (if Units.map (Algebra.norm K) t =
        Units.map (Algebra.norm K) x * u then
        ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0) * f u =
      ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) *
        f ((Units.map (Algebra.norm K) x)⁻¹ * Units.map (Algebra.norm K) t) := by
    intro t
    simp_rw [ite_mul, zero_mul, eq_comm (a := Units.map (Algebra.norm K) t),
      ← eq_inv_mul_iff_mul_eq]
    rw [Finset.sum_ite_eq']
    simp
  have hR2 : ∑ u : Kˣ, j ψ ν (Units.map (Algebra.norm K) x * u) * f u =
      (Fintype.card K : ℂ)⁻¹ * ∑ t : Lˣ, ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) *
        f ((Units.map (Algebra.norm K) x)⁻¹ * Units.map (Algebra.norm K) t) := by
    calc ∑ u : Kˣ, j ψ ν (Units.map (Algebra.norm K) x * u) * f u
        = ∑ u : Kˣ, (Fintype.card K : ℂ)⁻¹ * ∑ t : Lˣ, (if Units.map (Algebra.norm K) t =
            Units.map (Algebra.norm K) x * u then
            ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0) * f u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold j
          rw [mul_assoc, Finset.sum_mul]
      _ = (Fintype.card K : ℂ)⁻¹ * ∑ t : Lˣ, ∑ u : Kˣ, (if Units.map (Algebra.norm K) t =
            Units.map (Algebra.norm K) x * u then
            ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0) * f u := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by simp_rw [hR]

  rw [hL, hR2]
  ring
