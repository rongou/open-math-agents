import OMAStatements.S_mo_489076
import Mathlib

-- Problem: mo-489076
-- Upstream: https://mathoverflow.net/questions/489076
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_489076

open scoped ComplexConjugate

lemma rotate_to_norm {w : ℂ} (hw : w ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c * w = (‖w‖ : ℂ) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨conj w / (‖w‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hn.le, div_self hn.ne']
  · have hc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hc]

end OMA.Aux_mo_489076

theorem OMA.solution : type_of% @OMA.S_mo_489076.main := by
  intro A _ _ _ sep I _
  let Q := A ⧸ I
  let q : A →L[ℂ] Q := (I.restrictScalars ℂ).mkQL
  have hq (a : A) : q a = Ideal.Quotient.mk I a := rfl
  constructor
  · rintro ⟨S, e, he⟩
    let f : Q →L[ℂ] ℂ :=
      (ContinuousLinearMap.apply ℂ ℂ (1 : A)).comp (S.subtypeL.comp e.toContinuousLinearMap)
    let g : Q →L[ℝ] ℝ := Complex.reCLM.comp (f.restrictScalars ℝ)
    have hbound : ∃ K : ℝ, 0 < K ∧ ∀ s : S, ‖e.symm s‖ ≤ K * ‖s‖ :=
      letI : NormedSpace ℂ (A →L[ℂ] ℂ) := ContinuousLinearMap.toNormedSpace
      letI : IsScalarTower ℂ ℂ (A →L[ℂ] ℂ) := ⟨fun a b w => mul_smul a b w⟩
      letI : NormedSpace ℂ S := Submodule.normedSpace S
      SemilinearMapClass.bound_of_continuous (σ₁₂ := RingHom.id ℂ)
        e.symm.toContinuousLinearMap e.symm.continuous
    obtain ⟨K, hK, hbound⟩ := hbound
    let d : ℝ := 1 / (2 * (K + 1))
    have hd : 0 < d := by dsimp [d]; positivity
    refine ⟨{z | d ≤ g z}, isClosed_le continuous_const g.continuous,
      convex_halfSpace_ge g.toLinearMap.isLinear d, ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, map_zero, not_le] using hd
    intro x hx
    let z : Q := q x
    have hz : ‖z‖ = 1 := hx
    have hez : 1 ≤ K * ‖e z‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, hz] using
        hbound (e z)
    have hlt : d < ‖(e z).val‖ := by
      change d < ‖e z‖
      have hpos : 0 < ‖e z‖ := by
        by_contra! h
        have hzero := le_antisymm h (norm_nonneg (e z))
        have : (1 : ℝ) ≤ 0 := by simpa [hzero] using hez
        linarith
      have hd' : 0 < 2 * (K + 1) := by positivity
      apply (div_lt_iff₀ hd').2
      nlinarith
    obtain ⟨b, hb, hfb⟩ := (e z).val.exists_lt_apply_of_lt_opNorm hlt
    obtain ⟨c, hc, hcw⟩ := OMA.Aux_mo_489076.rotate_to_norm
      (norm_pos_iff.mp (hd.trans hfb))
    refine ⟨c • b, x * (c • b), ?_, fun χ => map_mul χ _ _, ?_⟩
    · simpa [norm_smul, hc] using hb.le
    change d ≤ (f (q (x * (c • b)))).re
    have hprod : q (x * (c • b)) = Ideal.Quotient.mk I (c • b) * z := by
      rw [hq, mul_comm x, map_mul]
      rfl
    rw [hprod]
    change d ≤ ((e (Ideal.Quotient.mk I (c • b) * z)).val 1).re
    rw [he, mul_one, map_smul]
    change d ≤ (c * (e z).val b).re
    rw [hcw, Complex.ofReal_re]
    exact hfb.le
  · rintro ⟨C, hC, hconv, hC0, hmeet⟩
    obtain ⟨f, d, hd, hf⟩ :=
      RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hconv hC hC0
    have hd' : 0 < d := by simpa using hd
    let T : Q →L[ℂ] (A →L[ℂ] ℂ) :=
      (q.precomp ℂ).comp ((f.postcomp Q).comp (ContinuousLinearMap.mul ℂ Q))
    have hT (z : Q) (b : A) : T z b = f (z * q b) := rfl
    have hunit (z : Q) (hz : ‖z‖ = 1) : d ≤ ‖T z‖ := by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨b, y, hb, hy, hyC⟩ := hmeet x (hx.symm ▸ hz)
      have hxy : y = x * b := sep _ _ (fun χ => (hy χ).trans (map_mul χ _ _).symm)
      have hprod : Ideal.Quotient.mk I y = z * q b := by rw [hxy, map_mul, hx, hq]
      have hsep : d < (f (z * q b)).re := by
        have hsep := hf (Ideal.Quotient.mk I y) hyC
        rw [hprod] at hsep
        exact hsep
      exact hsep.le.trans <| (Complex.re_le_norm _).trans <|
        (hT z b ▸ (T z).le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
    have hlower (z : Q) : ‖z‖ ≤ d⁻¹ * ‖T z‖ := by
      by_cases hz : z = 0
      · simp [hz]
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hs : ‖((‖z‖⁻¹ : ℝ) : ℂ) • z‖ = 1 := by
        rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      have h := hunit _ hs
      rw [map_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hn.le),
        ← div_eq_inv_mul] at h
      rw [← div_eq_inv_mul, le_div_iff₀ hd', mul_comm]
      exact (le_div_iff₀ hn).mp h
    let k : NNReal := ⟨d⁻¹, inv_nonneg.mpr hd'.le⟩
    have hanti : AntilipschitzWith k T := T.antilipschitz_of_bound hlower
    refine ⟨T.range, T.equivRange hanti.injective (hanti.isClosed_range T.uniformContinuous), ?_⟩
    intro a z b
    change T (Ideal.Quotient.mk I a * z) b = T z (a * b)
    rw [hT, hT, hq, hq, map_mul (Ideal.Quotient.mk I)]
    congr 1
    ac_rfl
