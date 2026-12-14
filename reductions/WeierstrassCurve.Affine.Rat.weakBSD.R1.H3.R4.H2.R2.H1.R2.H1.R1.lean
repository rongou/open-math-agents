import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
An entire continuation and absolute convergence at one real point suffice to give
finite natural order at the center. The Euler product has first coefficient one,
so the continuation tends to one along the real axis and cannot vanish identically.

The Euler-factor normalization follows @Deathtr0yer (PR #116964) as adapted
by @perturbedmuffin in the merged reduction PR #123310 (Apache-2.0).
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1
-- Credit: @Max-Henning-Junghans

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1

open Filter
open scoped Topology

private lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  classical
  unfold WeierstrassCurve.localEulerFactor
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  by_cases hfinite : Finite (IsLocalRing.ResidueField R)
  · let : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hprimePower : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hprimePower _ hconst
  · let : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfinite
    rw [Nat.card_eq_zero_of_infinite]
    have hunit : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hconst]
    rw [hunit]
    exact ArithmeticFunction.isMultiplicative_one

private lemma lFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 := by
  have hmul : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
      localEulerFactor_isMultiplicative (p.adicCompletionIntegers ℚ)
        (W.baseChange (p.adicCompletion ℚ))
  exact hmul.1

theorem finite_central_order (W : WeierstrassCurve ℚ) (L : ℂ → ℂ)
    (hL : HasseWeil.HasAnalyticContinuation W L)
    (hconv : LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) 3) :
    ∃ d : ℕ, meromorphicOrderAt L 1 = d := by
  let a : ℕ → ℂ := fun n ↦ (W.LFunction n : ℂ)
  have habs : LSeries.abscissaOfAbsConv a < ⊤ :=
    lt_of_le_of_lt hconv.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have hone : a 1 = 1 := by simp [a, lFunction_one W]
  have hlimit : Tendsto (fun x : ℝ ↦ LSeries a x) atTop (𝓝 1) := by
    simpa only [hone] using LSeries.tendsto_atTop habs
  have hmatch : (fun x : ℝ ↦ LSeries a x) =ᶠ[atTop] (fun x : ℝ ↦ L (x : ℂ)) := by
    filter_upwards [eventually_gt_atTop (3/2 : ℝ)] with x hx
    exact (hL.2 (x : ℂ) (by simpa using hx)).symm
  have hz : analyticOrderAt L 1 ≠ ⊤ := by
    intro hz
    have hEntire : AnalyticOnNhd ℂ L Set.univ := fun z _ ↦ hL.1 z
    have hZero : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun _ _ ↦ analyticAt_const
    have heq : L = 0 := hEntire.eq_of_eventuallyEq hZero (analyticOrderAt_eq_top.mp hz)
    have hlimitZero : Tendsto (fun x : ℝ ↦ LSeries a x) atTop (𝓝 0) := by
      apply (tendsto_const_nhds (x := (0 : ℂ))).congr'
      simpa only [heq, Pi.zero_apply] using hmatch.symm
    exact one_ne_zero (tendsto_nhds_unique hlimit hlimitZero)
  refine ⟨analyticOrderNatAt L 1, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hz]
  simp

/-- Entire continuation for the given family of short integral models. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ)^4 ∣ A ∧ (m : ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation W L

/-- Absolute convergence at the single point 3, with no continuation assumption. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ)^4 ∣ A ∧ (m : ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) 3

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.H1 := by
  intro hEntire hSummable A B hdisc hprimitive hroot
  obtain ⟨L, hL⟩ := hEntire A B hdisc hprimitive hroot
  obtain ⟨d, hd⟩ := finite_central_order _ L hL (hSummable A B hdisc hprimitive hroot)
  exact ⟨L, d, hL.hasMeromorphicContinuation, hd⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1
