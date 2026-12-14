import OMAReductions.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1

/-!
The map `f x = t • (x - c)` has derivative `t • id`, whose determinant is `t ^ n`. The change of
variables formula gives `volume (f '' P) = t ^ n * volume P` and
`∫ x in f '' P, x = t ^ n • t • (∫ x in P, x - volume P • c) = 0` for the center of mass `c` of `P`.
-/

namespace OMA.P_ehrhartH2F1h

open Set MeasureTheory OMA.S_wp_ehrhart_s_volume_conjecture

lemma det_eq (n : ℕ) (t : ℝ) :
    (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = t ^ n := by
  change LinearMap.det (((t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = t ^ n
  rw [ContinuousLinearMap.coe_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
    LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]

theorem sol : OMA.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1.H2 := by
  intro n P t hP hint ht Q
  set c := centerOfMass P with hc
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => t • (x - c)
  have hQ : Q = f '' P := rfl
  have hmeas : MeasurableSet P := hP.isClosed.measurableSet
  have hf' : ∀ x ∈ P, HasFDerivWithinAt f
      (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) P x := by
    intro x _
    exact (((hasFDerivAt_id x).sub_const c).const_smul t).hasFDerivWithinAt
  have hinj : InjOn f P := by
    intro x _ y _ hxy
    have h1 : x - c = y - c := smul_right_injective _ ht.ne' hxy
    exact sub_left_inj.mp h1
  have hdet := det_eq n t
  have habs : |t ^ n| = t ^ n := abs_of_pos (pow_pos ht n)
  refine ⟨?_, ?_⟩
  · have hI : ∫ x in Q, x = 0 := by
      rw [hQ, integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hf' hinj
        (fun x => x)]
      simp only [hdet, habs]
      show ∫ x in P, t ^ n • (t • (x - c)) = 0
      rw [integral_smul, integral_smul]
      have hfin : volume P < ⊤ := hP.measure_lt_top
      have hpos : 0 < volume P := Measure.measure_pos_of_nonempty_interior volume hint
      have hint1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => x) P volume :=
        continuous_id.continuousOn.integrableOn_compact hP
      have hint2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => c) P volume :=
        integrableOn_const hfin.ne
      rw [integral_sub hint1 hint2, setIntegral_const]
      have hr : volume.real P ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hfin.ne⟩
      have hcm : volume.real P • c = ∫ x in P, x := by
        rw [hc, centerOfMass, smul_smul, ← measureReal_def, mul_inv_cancel₀ hr, one_smul]
      rw [hcm, sub_self, smul_zero, smul_zero]
    show centerOfMass Q = 0
    rw [centerOfMass, hI, smul_zero]
  · show volume Q = _
    rw [hQ, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hmeas hf' hinj]
    simp only [hdet, habs]
    rw [setLIntegral_const]

end OMA.P_ehrhartH2F1h

theorem OMA.solution : OMA.R_wp_ehrhart_s_volume_conjecture_R1_H3_R1.H2 := OMA.P_ehrhartH2F1h.sol
