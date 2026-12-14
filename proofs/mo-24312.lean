import OMAStatements.S_mo_24312

open MvPowerSeries

-- Credit: @faddat

/-- The `ZMod 4`-algebra homomorphism `f ↦ f(2)`, i.e. `a_0 + 2 a_1` (as `2 ^ 2 = 0`). -/
noncomputable def OMA.evalTwo : MvPowerSeries (Fin 1) (ZMod 4) →ₐ[ZMod 4] ZMod 4 where
  toFun f := constantCoeff f + 2 * coeff (Finsupp.single 0 1) f
  map_one' := by
    have h : (Finsupp.single 0 1 : Fin 1 →₀ ℕ) ≠ 0 := by simp
    simp [coeff_one, h]
  map_mul' f g := by
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hc : coeff (Finsupp.single 0 1) (f * g)
        = constantCoeff f * coeff (Finsupp.single 0 1) g
          + coeff (Finsupp.single 0 1) f * constantCoeff g := by
      classical
      rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
      have : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
      rw [this]
      simp [coeff_zero_eq_constantCoeff_apply]
    rw [hc, map_mul]
    linear_combination
      (-(coeff (Finsupp.single 0 1) f * coeff (Finsupp.single 0 1) g))
        * h4
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add]
    ring
  commutes' r := by
    have h : (Finsupp.single 0 1 : Fin 1 →₀ ℕ) ≠ 0 := by simp
    simp [MvPowerSeries.algebraMap_apply, coeff_C, h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24312.main) := by
  intro hmain
  have key := hmain (ZMod 4) 1 1
    ((Algebra.ofId (ZMod 4) (MvPowerSeries (Fin 1) (ZMod 4))).comp OMA.evalTwo) ?_ 0
  · have hX : OMA.evalTwo (X (0 : Fin 1)) = 2 := by
      simp [OMA.evalTwo, coeff_X]
    rw [AlgHom.comp_apply, hX] at key
    simp [Algebra.ofId_apply, MvPowerSeries.algebraMap_apply] at key
    revert key
    decide
  · intro k
    refine ⟨2, fun f hf => ?_⟩
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hf 0 (by simp)
    have h1 : coeff (Finsupp.single 0 1) f = 0 :=
      hf _ (by simp)
    have hz : OMA.evalTwo f = 0 := by
      simp [OMA.evalTwo, h0, h1]
    intro d _
    rw [AlgHom.comp_apply, hz]
    simp
