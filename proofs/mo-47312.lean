import OMAStatements.S_mo_47312
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped Matrix Topology
open Filter

namespace OMA.S_mo_47312

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private noncomputable def threshold (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  unfold threshold
  positivity

private noncomputable def regularizer (n : ℕ) (t : ℝ) : ℝ :=
  (max (threshold n) (Real.sqrt t))⁻¹

private theorem continuous_regularizer (n : ℕ) : Continuous (regularizer n) := by
  refine (continuous_const.max Real.continuous_sqrt).inv₀ fun t ↦ ?_
  exact (lt_of_lt_of_le (threshold_pos n) (le_max_left _ _)).ne'

private theorem regularizer_error (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖t * regularizer n t - Real.sqrt t‖ ≤ threshold n := by
  let m := max (threshold n) (Real.sqrt t)
  have hm : 0 < m := (threshold_pos n).trans_le (le_max_left _ _)
  have hm' : Real.sqrt t ≤ m := le_max_right _ _
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
  have hle : t * m⁻¹ ≤ Real.sqrt t := by
    rw [← div_eq_mul_inv, div_le_iff₀ hm]
    calc
      t = Real.sqrt t * Real.sqrt t := hsq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg _)
  change ‖t * m⁻¹ - Real.sqrt t‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
  by_cases h : threshold n ≤ Real.sqrt t
  · have hme : m = Real.sqrt t := max_eq_right h
    rw [hme] at hm
    have hdiv : t / Real.sqrt t = Real.sqrt t := by
      apply (div_eq_iff hm.ne').2
      exact hsq.symm
    rw [hme, ← div_eq_mul_inv, hdiv, sub_self, neg_zero]
    exact (threshold_pos n).le
  · have hterm : 0 ≤ t * m⁻¹ := mul_nonneg ht (inv_nonneg.mpr hm.le)
    have hlt := lt_of_not_ge h
    linarith

private theorem regularizer_cap (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    regularizer n t * t * regularizer n t ≤ 1 := by
  let m := max (threshold n) (Real.sqrt t)
  have hm : 0 < m := (threshold_pos n).trans_le (le_max_left _ _)
  have hm' : Real.sqrt t ≤ m := le_max_right _ _
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
  have h : t ≤ m * m := hsq ▸ mul_self_le_mul_self (Real.sqrt_nonneg _) hm'
  change m⁻¹ * t * m⁻¹ ≤ 1
  calc
    _ ≤ m⁻¹ * (m * m) * m⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm.le))
        (inv_nonneg.mpr hm.le)
    _ = 1 := by field_simp [hm.ne']

private theorem norm_mul_mono {a p h : B} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hle : a ≤ p) (hc : Commute a p) : ‖a * h‖ ≤ ‖p * h‖ := by
  have hdiff : 0 ≤ (p - a) * (p + a) :=
    (((Commute.refl p).sub_left hc).add_right
      (hc.symm.sub_left (Commute.refl a))).mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hp ha)
  have hsq : a * a ≤ p * p := by
    apply sub_nonneg.mp
    convert hdiff using 1
    simp only [sub_mul, mul_add, hc.eq]
    abel
  have hgram : star (a * h) * (a * h) ≤ star (p * h) * (p * h) := by
    simpa only [star_mul, ha.star_eq, hp.star_eq, mul_assoc] using
      (star_left_conjugate_le_conjugate hsq h)
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg (a * h)) hgram
  simp only [CStarRing.norm_star_mul_self] at hn
  apply (sq_le_sq₀ (norm_nonneg (a * h)) (norm_nonneg (p * h))).mp
  simpa only [pow_two] using hn

private theorem regularized_form_bound (a c k : B) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hk : IsSelfAdjoint k) (hcap : k * (a + c) * k ≤ 1) (u v : B) :
    star (k * (a * u + c * v)) * (k * (a * u + c * v)) ≤
      star u * a * u + star v * c * v := by
  let z := k * (a * u + c * v)
  let w := k * z
  have h₀ := star_left_conjugate_nonneg ha (u - w)
  have h₁ := star_left_conjugate_nonneg hc (v - w)
  have h₂ := star_left_conjugate_nonneg (sub_nonneg.mpr hcap) z
  apply sub_nonneg.mp
  convert add_nonneg (add_nonneg h₀ h₁) h₂ using 1
  simp only [z, w, star_sub, star_mul, star_add, ha.star_eq, hc.star_eq, hk.star_eq]
  noncomm_ring


private theorem split_roots (a c : B) (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : Commute a c) :
    ∃ r s : B, IsSelfAdjoint r ∧ IsSelfAdjoint s ∧ r + s = CFC.sqrt (a + c) ∧
      ∀ u v : B, star (r * u + s * v) * (r * u + s * v) ≤
        star u * a * u + star v * c * v := by
  let p := a + c
  have hp : 0 ≤ p := add_nonneg ha hc
  let k (n : ℕ) : B := cfc (regularizer n) p
  have hk (n : ℕ) : IsSelfAdjoint (k n) := cfc_predicate _ p
  have hcont (n : ℕ) : ContinuousOn (regularizer n) (spectrum ℝ p) :=
    (continuous_regularizer n).continuousOn
  have hsqrt : CFC.sqrt p = cfc Real.sqrt p := by
    rw [CFC.sqrt_eq_real_sqrt p hp,
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn (by simp)]
  have hcont_id : ContinuousOn (fun t : ℝ ↦ t) (spectrum ℝ p) :=
    continuous_id.continuousOn
  have herr (n : ℕ) : ‖p * k n - CFC.sqrt p‖ ≤ threshold n := by
    have hprod : p * k n = cfc (fun t : ℝ ↦ t * regularizer n t) p := by
      rw [cfc_mul (fun t : ℝ ↦ t) (regularizer n) p hcont_id (hcont n),
        cfc_id' ℝ p hp.isSelfAdjoint]
    rw [hprod, hsqrt, ← cfc_sub (fun t : ℝ ↦ t * regularizer n t) Real.sqrt p
      (hcont_id.mul (hcont n)) Real.continuous_sqrt.continuousOn]
    exact norm_cfc_le (threshold_pos n).le fun t ht ↦
      regularizer_error n (spectrum_nonneg_of_nonneg hp ht)
  have hcap (n : ℕ) : k n * p * k n ≤ 1 := by
    have hprod : k n * p * k n =
        cfc (fun t : ℝ ↦ regularizer n t * t * regularizer n t) p := by
      rw [cfc_mul (fun t : ℝ ↦ regularizer n t * t) (regularizer n) p
        ((hcont n).mul hcont_id) (hcont n),
        cfc_mul (regularizer n) (fun t : ℝ ↦ t) p (hcont n) hcont_id,
        cfc_id' ℝ p hp.isSelfAdjoint]
    rw [hprod, ← cfc_const_one ℝ p hp.isSelfAdjoint]
    exact (cfc_le_iff (fun t : ℝ ↦ regularizer n t * t * regularizer n t) (fun _ ↦ 1) p
      ((hcont n).mul hcont_id |>.mul (hcont n)) continuousOn_const
      hp.isSelfAdjoint).2 fun t ht ↦ regularizer_cap n (spectrum_nonneg_of_nonneg hp ht)
  have hthreshold : Tendsto threshold atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htotal : Tendsto (fun n ↦ p * k n) atTop (𝓝 (CFC.sqrt p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) herr hthreshold
  have hlimit (e : B) (he : 0 ≤ e) (hle : e ≤ p) (hep : Commute e p) :
      ∃ f : B, Tendsto (fun n ↦ e * k n) atTop (𝓝 f) ∧ IsSelfAdjoint f := by
    have hCauchy : CauchySeq (fun n ↦ e * k n) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp htotal.cauchySeq) δ hδ
      refine ⟨N, fun n hn m hm ↦ ?_⟩
      have hdist := hN n hn m hm
      simp only [dist_eq_norm, ← mul_sub] at hdist ⊢
      exact (norm_mul_mono he hp hle hep).trans_lt hdist
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hCauchy
    refine ⟨f, hf, ?_⟩
    have hstar (n : ℕ) : star (e * k n) = e * k n := by
      rw [star_mul, (hk n).star_eq, he.star_eq, (hep.symm.cfc_real (regularizer n)).eq]
    exact tendsto_nhds_unique (hf.star) (hf.congr (fun n ↦ (hstar n).symm))
  have hap : Commute a p := (Commute.refl a).add_right hac
  have hcp : Commute c p := hac.symm.add_right (Commute.refl c)
  obtain ⟨r, hr, hrself⟩ := hlimit a ha (le_add_of_nonneg_right hc) hap
  obtain ⟨s, hs, hsself⟩ := hlimit c hc (le_add_of_nonneg_left ha) hcp
  have hsum : Tendsto (fun n ↦ p * k n) atTop (𝓝 (r + s)) := by
    simpa only [p, add_mul] using hr.add hs
  refine ⟨r, s, hrself, hsself, tendsto_nhds_unique hsum htotal, fun u v ↦ ?_⟩
  have hvec : Tendsto (fun n ↦ k n * (a * u + c * v)) atTop (𝓝 (r * u + s * v)) := by
    apply ((hr.mul tendsto_const_nhds).add (hs.mul tendsto_const_nhds)).congr
    intro n
    have hka : k n * a = a * k n := (hap.symm.cfc_real (regularizer n)).eq
    have hkc : k n * c = c * k n := (hcp.symm.cfc_real (regularizer n)).eq
    rw [mul_add, ← mul_assoc (k n) a, ← mul_assoc (k n) c, hka, hkc]
  exact le_of_tendsto (hvec.star.mul hvec)
    (Eventually.of_forall fun n ↦ regularized_form_bound a c (k n) ha hc (hk n) (hcap n) u v)


private theorem contraction_form (x u v : B) (hx : ‖x‖ ≤ 1) :
    0 ≤ star u * u + star v * v + (star u * x * v + star v * star x * u) := by
  have hxx : star x * x ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg x)).mp
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg x]
  have h := add_nonneg (star_mul_self_nonneg (u + x * v))
    (star_left_conjugate_nonneg (sub_nonneg.mpr hxx) v)
  convert h using 1
  simp only [star_add, star_mul]
  noncomm_ring

private theorem lift_of_commuting (p r q s x : B) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hpr : Commute p r) (hqs : Commute q s) (hx : ‖x‖ ≤ 1) :
    ∃ y₀₀ y₀₁ y₁₀ y₁₁ : B, isPositive (liftMatrix p r q s y₀₀ y₀₁ y₁₀ y₁₁) ∧
      y₀₀ + y₀₁ + y₁₀ + y₁₁ = CFC.sqrt (p + r) * x * CFC.sqrt (q + s) := by
  obtain ⟨e, f, he, hf, hef, hlef⟩ := split_roots p r hp hr hpr
  obtain ⟨g, h, hg, hh, hgh, hlgh⟩ := split_roots q s hq hs hqs
  refine ⟨e * x * g, e * x * h, f * x * g, f * x * h, ?_, ?_⟩
  · constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [liftMatrix, hp.star_eq, hr.star_eq, hq.star_eq, hs.star_eq]
    · intro v
      let u₁ := e * v 0 + f * v 1
      let u₂ := g * v 2 + h * v 3
      have hu₁ := hlef (v 0) (v 1)
      have hu₂ := hlgh (v 2) (v 3)
      have hform := (contraction_form x u₁ u₂ hx).trans <|
        add_le_add (add_le_add hu₁ hu₂) (le_refl (star u₁ * x * u₂ + star u₂ * star x * u₁))
      convert hform using 1
      simp only [liftMatrix, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, u₁, u₂, star_add, star_mul, he.star_eq, hf.star_eq, hg.star_eq, hh.star_eq,
        zero_mul]
      noncomm_ring
  · rw [← hef, ← hgh]
    noncomm_ring

end OMA.S_mo_47312

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_47312.main := by
  intro A B _ _ _ _ _ _ ι a b c d x ha hb hc hd hx
  dsimp only
  intro _hT
  have left_nonneg (e : A) (he : 0 ≤ e) : 0 ≤ ι (e ⊗ₜ[ℂ] (1 : A)) := by
    simpa only [← map_star, ← map_mul, TensorProduct.star_tmul, star_one,
      (CFC.sqrt_nonneg e).star_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      CFC.sqrt_mul_sqrt_self e he] using
      star_mul_self_nonneg (ι (CFC.sqrt e ⊗ₜ[ℂ] (1 : A)))
  have right_nonneg (e : A) (he : 0 ≤ e) : 0 ≤ ι ((1 : A) ⊗ₜ[ℂ] e) := by
    simpa only [← map_star, ← map_mul, TensorProduct.star_tmul, star_one,
      (CFC.sqrt_nonneg e).star_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      CFC.sqrt_mul_sqrt_self e he] using
      star_mul_self_nonneg (ι ((1 : A) ⊗ₜ[ℂ] CFC.sqrt e))
  have commute_images (e f : A) : Commute (ι (e ⊗ₜ[ℂ] (1 : A))) (ι ((1 : A) ⊗ₜ[ℂ] f)) := by
    show ι (e ⊗ₜ[ℂ] (1 : A)) * ι ((1 : A) ⊗ₜ[ℂ] f) =
      ι ((1 : A) ⊗ₜ[ℂ] f) * ι (e ⊗ₜ[ℂ] (1 : A))
    simp only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  obtain ⟨y₀₀, y₀₁, y₁₀, y₁₁, hpos, hy⟩ := OMA.S_mo_47312.lift_of_commuting _ _ _ _
    x (left_nonneg a ha) (right_nonneg c hc) (left_nonneg b hb) (right_nonneg d hd)
    (commute_images a c) (commute_images b d) hx
  refine ⟨y₀₀, y₀₁, y₁₀, y₁₁, hpos, ?_⟩
  let p := ι (a ⊗ₜ[ℂ] 1)
  let r := ι (1 ⊗ₜ[ℂ] c)
  let q := ι (b ⊗ₜ[ℂ] 1)
  let s := ι (1 ⊗ₜ[ℂ] d)
  apply Matrix.ext
  intro i j
  change _ = OMA.S_mo_47312.blockMatrix p q y₀₀ i j +
    OMA.S_mo_47312.blockMatrix p s y₀₁ i j +
    OMA.S_mo_47312.blockMatrix r q y₁₀ i j +
    OMA.S_mo_47312.blockMatrix r s y₁₁ i j -
    OMA.S_mo_47312.blockMatrix (p + r) (q + s) 0 i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_47312.blockMatrix, p, r, q, s, ← hy, star_add]
  all_goals abel
