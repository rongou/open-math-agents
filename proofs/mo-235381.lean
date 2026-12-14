import OMAStatements.S_mo_235381

open MeasureTheory
open scoped BoundedContinuousFunction

namespace OMA.Aux
open OMA.S_mo_235381

lemma intV_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : u ∈ tests n)
    (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    (∫ x, V x * u x ^ 2) ≤ (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
  obtain ⟨h1, h2, h3⟩ := hu
  have hc : Continuous u := h1.continuous
  have hsq : HasCompactSupport (fun x => u x ^ 2) := by
    have := h2.mul_left (f := u)
    simp only [pow_two]
    exact this
  have iV : Integrable (fun x => V x * u x ^ 2) :=
    (V.continuous.mul (hc.pow 2)).integrable_of_hasCompactSupport (hsq.mul_left)
  have iW : Integrable (fun x => W x * u x ^ 2) :=
    (W.continuous.mul (hc.pow 2)).integrable_of_hasCompactSupport (hsq.mul_left)
  have iu : Integrable (fun x => u x ^ 2) :=
    (hc.pow 2).integrable_of_hasCompactSupport hsq
  have : (∫ x, W x * u x ^ 2 + ‖V - W‖ * u x ^ 2) = (∫ x, W x * u x ^ 2) + ‖V - W‖ := by
    rw [integral_add iW (iu.const_mul _), integral_const_mul, h3, mul_one]
  rw [← this]
  apply integral_mono iV (iW.add (iu.const_mul _))
  intro x
  have h := (V - W).norm_coe_le_norm x
  have h' : V x - W x ≤ ‖V - W‖ := by
    have := le_abs_self ((V - W) x)
    rw [Real.norm_eq_abs] at h
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply] at this h
    linarith
  have : 0 ≤ u x ^ 2 := sq_nonneg _
  simp only [Pi.add_apply]
  nlinarith

lemma half {n : ℕ} (hne : (tests n).Nonempty) (V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    ground n V ≤ ground n W + ‖V - W‖ := by
  have hbdd : BddBelow ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n) := by
    refine ⟨-‖(0 : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) - V‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have a := intV_le u hu 0 V
    have b : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg (fun x => by positivity)
    simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_mul,
      integral_zero] at a
    simp only
    linarith
  have : ground n V - ‖V - W‖ ≤ ground n W := by
    apply le_csInf (hne.image _)
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ground n V ≤ (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2 :=
      csInf_le hbdd ⟨u, hu, rfl⟩
    have h2 := intV_le u hu V W
    simp only
    linarith
  linarith

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hne V W
  rw [abs_sub_le_iff]
  constructor
  · linarith [OMA.Aux.half hne V W]
  · have := OMA.Aux.half hne W V
    rw [norm_sub_rev] at this
    linarith
