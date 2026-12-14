import OMAStatements.S_mo_291365

open OMA.S_mo_291365

namespace OMA.P_mo_291365

open Filter Topology

lemma key {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ) (J : X → X →L[ℝ] ℝ)
    (hsub : ∀ x y, energy p x + J x (y-x) ≤ energy p y)
    (hsmooth : ∀ x h : X, DifferentiableAt ℝ (fun t : ℝ => energy p (x + t • h)) 0)
    (x h : X) (a : ℝ) :
    (∃ t : ℝ, 0 < t ∧ energy p (x + t • h) < energy p x + t * a) ↔ J x h < a := by
  constructor
  · rintro ⟨t, ht, hlt⟩
    have h1 := hsub x (x + t • h)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc ht.le]
  · intro hJ
    have hd := (hsmooth x h).hasDerivAt
    have hle : deriv (fun t : ℝ => energy p (x + t • h)) 0 ≤ J x h := by
      refine le_of_tendsto hd.tendsto_slope_zero_left ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 0 := ht
      have h1 := hsub x (x + t • h)
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      have h2 : t⁻¹ * (energy p (x + t • h) - energy p x) ≤ t⁻¹ * (t * J x h) :=
        mul_le_mul_of_nonpos_left (by linarith) (inv_nonpos.2 ht'.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ht'.ne, one_mul] at h2
    have hev := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (lt_of_le_of_lt hle hJ))
    obtain ⟨t, hlt, ht⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht' : 0 < t := ht
    refine ⟨t, ht', ?_⟩
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hlt
    rw [inv_mul_lt_iff₀ ht'] at hlt
    linarith

end OMA.P_mo_291365

theorem OMA.solution : type_of% @OMA.S_mo_291365.main := by
  intro X _ _ _ p _hp J hsub hsmooth
  have hS : ∀ (h : X) (a : ℝ), {w : WeakSpace ℝ X | ∃ t : ℝ, 0 < t ∧
      energy p ((toWeakSpace ℝ X).symm w + t • h) < energy p ((toWeakSpace ℝ X).symm w) + t * a}
      = (fun w : WeakSpace ℝ X => J ((toWeakSpace ℝ X).symm w) h) ⁻¹' Set.Iio a := by
    intro h a
    ext w
    simp only [Set.mem_preimage, Set.mem_Iio]
    exact OMA.P_mo_291365.key p J hsub hsmooth _ h a
  constructor
  · intro hc h a
    rw [hS]
    exact isOpen_Iio.preimage (hc h)
  · intro ho h
    rw [continuous_iff_lower_upperSemicontinuous, lowerSemicontinuous_iff_isOpen_preimage,
      upperSemicontinuous_iff_isOpen_preimage]
    refine ⟨fun y => ?_, fun y => by rw [← hS]; exact ho h y⟩
    have := ho (-h) (-y)
    rw [hS] at this
    convert this using 1
    ext w
    simp [neg_lt_neg_iff]
