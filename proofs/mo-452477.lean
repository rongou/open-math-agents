import OMAStatements.S_mo_452477
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation of the sextic area `|L₁ L₂ F²| ≤ 1`

Proof for MathOverflow 452477 (`mo-452477`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
open OMA.S_mo_452477

namespace MO452477Proof

/-! ## Part 1. Algebra of the quadratic form and linear reduction -/

private lemma qf_coords (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (F : QuadraticForm ℝ (ℝ × ℝ)) :
    let a := F (L.symm (1, 0))
    let c := F (L.symm (0, 1))
    let b := (F (L.symm (1, 1)) - a - c) / 2
    ∀ u v : ℝ, F (L.symm (u, v)) = a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by
  intro a c b u v
  obtain ⟨B, hB⟩ := F.exists_companion
  have hB12 : B (L.symm (1, 0)) (L.symm (0, 1)) = 2 * b := by
    have hsum : F (L.symm (1, 1)) = F (L.symm (1, 0)) + F (L.symm (0, 1)) +
        B (L.symm (1, 0)) (L.symm (0, 1)) := by
      have harg : L.symm (1, 1) = L.symm (1, 0) + L.symm (0, 1) := by
        rw [← map_add]
        exact congr_arg L.symm (by ext <;> norm_num)
      rw [harg, hB]
    dsimp [a, c, b]
    linarith
  have huv : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
  have harg : L.symm (u, v) = u • L.symm (1, 0) + v • L.symm (0, 1) := by
    rw [huv, map_add, map_smul, map_smul]
  rw [harg, hB, F.map_smul, F.map_smul, LinearMap.map_smul₂, map_smul, hB12]
  dsimp [a, c]
  ring

private lemma posDef_params {L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)} {F : QuadraticForm ℝ (ℝ × ℝ)}
    (hF : F.PosDef) :
    let a := F (L.symm (1, 0))
    let c := F (L.symm (0, 1))
    let b := (F (L.symm (1, 1)) - a - c) / 2
    let D := Real.sqrt a * Real.sqrt c
    let ρ := b / D
    0 < a ∧ 0 < c ∧ 0 < D ∧ D ^ 2 = a * c ∧ |ρ| < 1 := by
  intro a c b D ρ
  have ha : 0 < a := by
    apply hF
    intro h0
    have := congr_arg L h0
    simp at this
  have hc : 0 < c := by
    apply hF
    intro h0
    have := congr_arg L h0
    simp at this
  have hD : 0 < D := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hc)
  have hDsq : D ^ 2 = a * c := by
    dsimp [D]
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have hdisc : b ^ 2 < a * c := by
    have hne : (-b, a) ≠ (0 : ℝ × ℝ) := by
      intro h0
      have ha0 : a = 0 := congr_arg Prod.snd h0
      linarith
    have hval : 0 < F (L.symm (-b, a)) := by
      apply hF
      intro h0
      have h00 : (-b, a) = (0 : ℝ × ℝ) := by
        have := congr_arg L h0
        simpa using this
      exact hne h00
    rw [qf_coords L F (-b) a] at hval
    have hfac : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [hfac] at hval
    have hsub : 0 < a * c - b ^ 2 := (mul_pos_iff_of_pos_left ha).mp hval
    linarith
  have hρsq : ρ ^ 2 < 1 := by
    dsimp [ρ]
    rw [div_pow, hDsq, div_lt_one (mul_pos ha hc)]
    exact hdisc
  have hρ : |ρ| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    exact hρsq
  exact ⟨ha, hc, hD, hDsq, hρ⟩

private lemma det_diag_finTwoProd (α γ : ℝ) :
    LinearMap.det
      ({ toFun := fun p : ℝ × ℝ => (α * p.1, γ * p.2)
         map_add' := fun p q => by ext <;> simp [mul_add]
         map_smul' := fun r p => by ext <;> simp [mul_left_comm] } :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = α * γ := by
  set S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p : ℝ × ℝ => (α * p.1, γ * p.2)
      map_add' := fun p q => by ext <;> simp [mul_add]
      map_smul' := fun r p => by ext <;> simp [mul_left_comm] }
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) S]
  have hm : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) S =
      !![α, 0; 0, γ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
        Module.Basis.coe_finTwoProd_repr, S]
  rw [hm, Matrix.det_fin_two_of]
  ring

private lemma linear_reduce (L₁ L₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ) (F : QuadraticForm ℝ (ℝ × ℝ))
    (hL : Function.Bijective (L₁.prod L₂)) (hF : F.PosDef) :
    let L := LinearEquiv.ofBijective (L₁.prod L₂) hL
    let a := F (L.symm (1, 0))
    let c := F (L.symm (0, 1))
    let b := (F (L.symm (1, 1)) - a - c) / 2
    let D := Real.sqrt a * Real.sqrt c
    let ρ := b / D
    volume {p : ℝ × ℝ | |L₁ p * L₂ p * (F p) ^ 2| ≤ 1} =
      ENNReal.ofReal (|(L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| * D ^ (-2 / 3 : ℝ)) *
        volume {q : ℝ × ℝ | |q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2| ≤ 1} := by
  intro L a c b D ρ
  obtain ⟨ha, hc, hD, hDsq, _⟩ := posDef_params hF
  change 0 < a at ha
  change 0 < c at hc
  change 0 < D at hD
  set α : ℝ := D ^ (1 / 6 : ℝ) / Real.sqrt a
  set γ : ℝ := D ^ (1 / 6 : ℝ) / Real.sqrt c
  have hα_pos : 0 < α := div_pos (Real.rpow_pos_of_pos hD _) (Real.sqrt_pos.mpr ha)
  have hγ_pos : 0 < γ := div_pos (Real.rpow_pos_of_pos hD _) (Real.sqrt_pos.mpr hc)
  set S : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (α * q.1, γ * q.2)
      map_add' := fun p q => by ext <;> simp [mul_add]
      map_smul' := fun r q => by ext <;> simp [mul_left_comm]
      invFun := fun q => (α⁻¹ * q.1, γ⁻¹ * q.2)
      left_inv := fun q => by ext <;> simp [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', inv_mul_cancel₀ hγ_pos.ne']
      right_inv := fun q => by ext <;> simp [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', mul_inv_cancel₀ hγ_pos.ne'] }
  set Φ : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := S.trans L.symm
  have hpre : {p : ℝ × ℝ | |L₁ p * L₂ p * (F p) ^ 2| ≤ 1} =
      Φ.symm ⁻¹' {q : ℝ × ℝ | |q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2| ≤ 1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hp : p = Φ (Φ.symm p) := (Φ.apply_symm_apply p).symm
    set q := Φ.symm p
    have hΦq : Φ q = L.symm (α * q.1, γ * q.2) := rfl
    have hLΦ : L (Φ q) = (α * q.1, γ * q.2) := by
      rw [hΦq]
      exact L.apply_symm_apply _
    have hL₁ : L₁ p = α * q.1 := by
      calc
        L₁ p = (L p).1 := rfl
        _ = (L (Φ q)).1 := by rw [hp]
        _ = (α * q.1, γ * q.2).1 := by rw [hLΦ]
        _ = α * q.1 := rfl
    have hL₂ : L₂ p = γ * q.2 := by
      calc
        L₂ p = (L p).2 := rfl
        _ = (L (Φ q)).2 := by rw [hp]
        _ = (α * q.1, γ * q.2).2 := by rw [hLΦ]
        _ = γ * q.2 := rfl
    have hFp : F p = D ^ (1 / 3 : ℝ) * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) := by
      rw [hp, hΦq, qf_coords L F (α * q.1) (γ * q.2)]
      have haα : a * α ^ 2 = D ^ (1 / 3 : ℝ) := by
        have hpow : (D ^ (1 / 6 : ℝ)) ^ 2 = D ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul_natCast hD.le]; norm_num
        calc
          a * α ^ 2 = a * ((D ^ (1 / 6 : ℝ)) ^ 2 / (Real.sqrt a) ^ 2) := by
            dsimp only [α]; rw [div_pow]
          _ = a * (D ^ (1 / 3 : ℝ) / a) := by rw [hpow, Real.sq_sqrt ha.le]
          _ = D ^ (1 / 3 : ℝ) := mul_div_cancel₀ _ ha.ne'
      have hcγ : c * γ ^ 2 = D ^ (1 / 3 : ℝ) := by
        have hpow : (D ^ (1 / 6 : ℝ)) ^ 2 = D ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul_natCast hD.le]; norm_num
        calc
          c * γ ^ 2 = c * ((D ^ (1 / 6 : ℝ)) ^ 2 / (Real.sqrt c) ^ 2) := by
            dsimp only [γ]; rw [div_pow]
          _ = c * (D ^ (1 / 3 : ℝ) / c) := by rw [hpow, Real.sq_sqrt hc.le]
          _ = D ^ (1 / 3 : ℝ) := mul_div_cancel₀ _ hc.ne'
      have hbαγ : b * (α * γ) = ρ * D ^ (1 / 3 : ℝ) := by
        have h1 : D ^ (1 / 6 : ℝ) * D ^ (1 / 6 : ℝ) = D ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hD]; norm_num
        calc
          b * (α * γ) = (b / (Real.sqrt a * Real.sqrt c)) * (D ^ (1 / 6 : ℝ) * D ^ (1 / 6 : ℝ)) := by
            dsimp only [α, γ]; ring
          _ = ρ * D ^ (1 / 3 : ℝ) := by rw [h1]
      calc
        a * (α * q.1) ^ 2 + 2 * b * (α * q.1) * (γ * q.2) + c * (γ * q.2) ^ 2
            = (a * α ^ 2) * q.1 ^ 2 + 2 * (b * (α * γ)) * q.1 * q.2 + (c * γ ^ 2) * q.2 ^ 2 := by ring
        _ = D ^ (1 / 3 : ℝ) * q.1 ^ 2 + 2 * (ρ * D ^ (1 / 3 : ℝ)) * q.1 * q.2 +
              D ^ (1 / 3 : ℝ) * q.2 ^ 2 := by rw [haα, hcγ, hbαγ]
        _ = D ^ (1 / 3 : ℝ) * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) := by ring
    have hαγ : α * γ = D ^ (-2 / 3 : ℝ) := by
      have h1 : D ^ (1 / 6 : ℝ) * D ^ (1 / 6 : ℝ) = D ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hD]; norm_num
      have h2 : D ^ (1 / 3 : ℝ) * D⁻¹ = D ^ (-2 / 3 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hD]; norm_num
      calc
        α * γ = (D ^ (1 / 6 : ℝ) * D ^ (1 / 6 : ℝ)) / D := by
          dsimp only [α, γ, D]; ring
        _ = D ^ (1 / 3 : ℝ) * D⁻¹ := by rw [h1, div_eq_mul_inv]
        _ = D ^ (-2 / 3 : ℝ) := h2
    have hDpow : D ^ (-2 / 3 : ℝ) * (D ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_mul_natCast hD.le, ← Real.rpow_add hD]
      norm_num
    have hval : L₁ p * L₂ p * (F p) ^ 2 =
        q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2 := by
      rw [hL₁, hL₂, hFp]
      calc
        α * q.1 * (γ * q.2) * (D ^ (1 / 3 : ℝ) * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2)) ^ 2
            = (α * γ) * (D ^ (1 / 3 : ℝ)) ^ 2 *
                (q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2) := by ring
        _ = 1 * (q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2) := by rw [hαγ, hDpow]
        _ = q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2 := one_mul _
    rw [hval]
  rw [hpre, volume.addHaar_preimage_linearEquiv Φ.symm]
  have hdetΦ : ((Φ.symm.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).det =
      (L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det * (α * γ) := by
    have hcomp : (Φ.symm.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
        (L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp (S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := rfl
    rw [hcomp, LinearMap.det_comp]
    congr 1
    exact det_diag_finTwoProd α γ
  have hαγ' : α * γ = D ^ (-2 / 3 : ℝ) := by
    have h1 : D ^ (1 / 6 : ℝ) * D ^ (1 / 6 : ℝ) = D ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hD]; norm_num
    have h2 : D ^ (1 / 3 : ℝ) * D⁻¹ = D ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hD]; norm_num
    calc
      α * γ = (D ^ (1 / 6 : ℝ) * D ^ (1 / 6 : ℝ)) / D := by dsimp only [α, γ, D]; ring
      _ = D ^ (1 / 3 : ℝ) * D⁻¹ := by rw [h1, div_eq_mul_inv]
      _ = D ^ (-2 / 3 : ℝ) := h2
  rw [hdetΦ, hαγ', abs_mul, abs_of_pos (Real.rpow_pos_of_pos hD _)]

/-! ## Part 2. Fubini / projective coordinates `y = x * t` -/

private lemma lintegral_abs_indicator_Icc {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x : ℝ, (Set.Icc (-R) R).indicator (fun x => ENNReal.ofReal |x|) x =
      ENNReal.ofReal (R ^ 2) := by
  rw [lintegral_indicator measurableSet_Icc]
  rw [← Set.Icc_union_Ioc_eq_Icc (neg_nonpos.mpr hR) hR,
    lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun x h1 h2 => lt_irrefl (0 : ℝ) (h2.1.trans_le h1.2))]
  have hright : ∫⁻ x in Set.Ioc 0 R, ENNReal.ofReal |x| = ENNReal.ofReal (R ^ 2 / 2) := by
    have hcongr : ∫⁻ x in Set.Ioc 0 R, ENNReal.ofReal |x| =
        ∫⁻ x in Set.Ioc 0 R, ENNReal.ofReal x := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [abs_of_pos hx.1]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hR, integral_id, zero_pow two_ne_zero,
        sub_zero]
    · exact continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hx.1.le
  have hleft : ∫⁻ x in Set.Icc (-R) 0, ENNReal.ofReal |x| = ENNReal.ofReal (R ^ 2 / 2) := by
    have hae : Set.Icc (-R) 0 =ᵐ[volume] Set.Ico (-R) 0 := Ico_ae_eq_Icc.symm
    rw [setLIntegral_congr hae]
    have himg : (fun x : ℝ => -x) '' Set.Ico (-R) 0 = Set.Ioc 0 R := by
      ext y
      simp only [Set.mem_image, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨by linarith, by linarith⟩
      · intro hy
        exact ⟨-y, ⟨by linarith, by linarith⟩, by ring⟩
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ico (-R) 0)
      (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ)) measurableSet_Ico
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt)
      (fun x _ y _ hxy => neg_inj.mp hxy)
      (fun y => ENNReal.ofReal |y|)
    rw [himg] at hchg
    have hcongr : ∫⁻ x in Set.Ico (-R) 0, ENNReal.ofReal |(-1 : ℝ)| * ENNReal.ofReal |-x| =
        ∫⁻ x in Set.Ico (-R) 0, ENNReal.ofReal |x| := by
      refine setLIntegral_congr_fun measurableSet_Ico fun x _ => ?_
      simp [abs_neg]
    rw [← hcongr, ← hchg, hright]
  rw [hleft, hright, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private noncomputable def J (ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (t ^ (-1 / 3 : ℝ) * (1 + 2 * ρ * t + t ^ 2) ^ (-2 / 3 : ℝ))

private lemma area_unit_eq_split {ρ : ℝ} (hρ : |ρ| < 1) :
    volume {q : ℝ × ℝ | |q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2| ≤ 1} =
      J ρ + J (-ρ) := by
  let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1 * q.2 * (q.1 ^ 2 + 2 * ρ * q.1 * q.2 + q.2 ^ 2) ^ 2| ≤ 1}
  have hA_meas : MeasurableSet A := by
    refine measurableSet_le ?_ measurable_const
    fun_prop
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hA_meas]
  let g : ℝ → ℝ → ℝ≥0∞ := fun x t =>
    if x ^ 6 * |t * (1 + 2 * ρ * t + t ^ 2) ^ 2| ≤ 1 then ENNReal.ofReal |x| else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · refine measurableSet_le ?_ measurable_const
      fun_prop
    · fun_prop
  have hstep1 : (∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' A)) =
      ∫⁻ x : ℝ, ∫⁻ t : ℝ, g x t := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    let B : Set ℝ := {t : ℝ | x ^ 6 * |t * (1 + 2 * ρ * t + t ^ 2) ^ 2| ≤ 1}
    have hB_meas : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
    have hpre : Prod.mk x ⁻¹' A = (x⁻¹ * ·) ⁻¹' B := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, B]
      have hy : y = x * (x⁻¹ * y) := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      set t := x⁻¹ * y
      have hpoly : x * y * (x ^ 2 + 2 * ρ * x * y + y ^ 2) ^ 2 =
          x ^ 6 * (t * (1 + 2 * ρ * t + t ^ 2) ^ 2) := by
        rw [hy]
        ring
      have hx6_nn : 0 ≤ x ^ 6 := by positivity
      rw [hpoly, abs_mul, abs_of_nonneg hx6_nn]
    rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero hx), inv_inv,
      ← lintegral_indicator_one hB_meas, ← lintegral_const_mul]
    · refine lintegral_congr fun t => ?_
      dsimp only [g]
      by_cases ht : t ∈ B
      · have hcond : x ^ 6 * |t * (1 + 2 * ρ * t + t ^ 2) ^ 2| ≤ 1 := ht
        rw [if_pos hcond, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
      · have hcond : ¬ (x ^ 6 * |t * (1 + 2 * ρ * t + t ^ 2) ^ 2| ≤ 1) := ht
        rw [if_neg hcond, Set.indicator_of_notMem ht, mul_zero]
    · exact measurable_const.indicator hB_meas
  have hswap : (∫⁻ x : ℝ, ∫⁻ t : ℝ, g x t) = ∫⁻ t : ℝ, ∫⁻ x : ℝ, g x t := by
    rw [lintegral_lintegral hg_meas.aemeasurable]
    exact lintegral_prod_symm (fun z => g z.1 z.2) hg_meas.aemeasurable
  rw [hstep1, hswap]
  have hstep2 : (∫⁻ t : ℝ, ∫⁻ x : ℝ, g x t) =
      ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ (-1 / 3 : ℝ) * (1 + 2 * ρ * t + t ^ 2) ^ (-2 / 3 : ℝ)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
    have hquad_pos : 0 < 1 + 2 * ρ * t + t ^ 2 := by
      have h1 : 1 - ρ ^ 2 > 0 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
      have h2 : 1 + 2 * ρ * t + t ^ 2 = (t + ρ) ^ 2 + (1 - ρ ^ 2) := by ring
      linarith [sq_nonneg (t + ρ)]
    set q : ℝ := |t * (1 + 2 * ρ * t + t ^ 2) ^ 2|
    have hq_pos : 0 < q := by
      dsimp [q]
      exact abs_pos.mpr (mul_ne_zero ht (pow_ne_zero 2 hquad_pos.ne'))
    set R : ℝ := q ^ (-1 / 6 : ℝ)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hq_pos _
    have hR6 : R ^ 6 = q⁻¹ := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast hq_pos.le]
      norm_num
      exact Real.rpow_neg_one q
    have hR6q : R ^ 6 * q = 1 := by rw [hR6, inv_mul_cancel₀ hq_pos.ne']
    have hg_eq : (fun x => g x t) = (Set.Icc (-R) R).indicator (fun x => ENNReal.ofReal |x|) := by
      ext x
      have hiff : x ^ 6 * q ≤ 1 ↔ x ∈ Set.Icc (-R) R := by
        have hx6 : x ^ 6 = |x| ^ 6 := by
          rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, ← sq_abs x]
          ring
        rw [hx6, Set.mem_Icc, ← abs_le]
        constructor
        · intro h
          have hle : |x| ^ 6 ≤ R ^ 6 := by
            rw [← mul_le_mul_iff_left₀ hq_pos]
            linarith [hR6q]
          by_contra hgt
          push Not at hgt
          have hpow : R ^ 6 < |x| ^ 6 := pow_lt_pow_left₀ hgt hR_pos.le (by norm_num)
          linarith
        · intro h
          have hpow : |x| ^ 6 ≤ R ^ 6 := pow_le_pow_left₀ (abs_nonneg x) h 6
          calc
            |x| ^ 6 * q ≤ R ^ 6 * q := mul_le_mul_of_nonneg_right hpow hq_pos.le
            _ = 1 := hR6q
      dsimp [g, q]
      by_cases hmem : x ∈ Set.Icc (-R) R
      · rw [if_pos (hiff.mpr hmem), Set.indicator_of_mem hmem]
      · rw [if_neg (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
    rw [hg_eq, lintegral_abs_indicator_Icc hR_pos.le]
    have hR2 : R ^ 2 = |t| ^ (-1 / 3 : ℝ) * (1 + 2 * ρ * t + t ^ 2) ^ (-2 / 3 : ℝ) := by
      dsimp [R, q]
      rw [abs_mul, abs_pow, abs_of_pos hquad_pos, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
      rw [Real.mul_rpow (abs_nonneg t) (sq_nonneg _)]
      congr 1
      rw [← Real.rpow_natCast (1 + 2 * ρ * t + t ^ 2) 2,
        ← Real.rpow_mul hquad_pos.le]
      norm_num
    rw [hR2]
  rw [hstep2]
  rw [← lintegral_add_compl (μ := volume)
    (fun t : ℝ => ENNReal.ofReal (|t| ^ (-1 / 3 : ℝ) * (1 + 2 * ρ * t + t ^ 2) ^ (-2 / 3 : ℝ)))
    (measurableSet_Ioi (a := (0 : ℝ)))]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [abs_of_pos ht]
  · have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [hcompl, ← setLIntegral_congr Iio_ae_eq_Iic]
    have himg : (fun t : ℝ => -t) '' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨t, ht, h⟩ => by linarith, fun hy => ⟨-y, by linarith, by ring⟩⟩
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
      (f := fun t : ℝ => -t) (f' := fun _ => (-1 : ℝ)) measurableSet_Ioi
      (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt)
      (fun t _ s _ h => neg_inj.mp h)
      (fun t => ENNReal.ofReal (|t| ^ (-1 / 3 : ℝ) * (1 + 2 * ρ * t + t ^ 2) ^ (-2 / 3 : ℝ)))
    rw [himg] at hchg
    rw [hchg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    rw [show 1 + 2 * ρ * -t + (-t) ^ 2 = 1 + 2 * -ρ * t + t ^ 2 by ring]

/-! ## Part 3. Beta integral and hypergeometric series evaluation of `J(ρ)` -/

private lemma beta_eval (k : ℕ) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3))) =
        ENNReal.ofReal (Real.Gamma ((k : ℝ) + 2 / 3) ^ 2 / Real.Gamma (2 * (k : ℝ) + 4 / 3)) := by
  let φ : ℝ → ℝ := fun u => u / (1 - u)
  let φ' : ℝ → ℝ := fun u => ((1 - u) ^ 2)⁻¹
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (sub_pos.mpr hu1)
    · intro ht
      refine ⟨t / (1 + t), ⟨div_pos ht (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
      field_simp
      ring
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' u) (Set.Ioo 0 1) u := by
    intro u hu
    have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    have hdiv := (h1.div h2 (sub_ne_zero.mpr hu.2.ne')).hasDerivWithinAt (s := Set.Ioo 0 1)
    have hder_eq : (1 * (1 - u) - u * (0 - 1)) / (1 - u) ^ 2 = φ' u := by
      dsimp only [φ']
      rw [← one_div]
      ring
    rw [hder_eq] at hdiv
    exact hdiv
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hne1 : 1 - u₁ ≠ 0 := sub_ne_zero.mpr hu₁.2.ne'
    have hne2 : 1 - u₂ ≠ 0 := sub_ne_zero.mpr hu₂.2.ne'
    dsimp [φ] at heq
    rw [div_eq_div_iff hne1 hne2] at heq
    linarith
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun t => ENNReal.ofReal (t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3))))
  rw [himg] at hchg
  rw [hchg]
  have hcongr : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |φ' u| *
      ENNReal.ofReal (φ u ^ ((k : ℝ) - 1 / 3) * (1 + φ u) ^ (-(2 * (k : ℝ) + 4 / 3)))) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (u ^ ((k : ℝ) + 2 / 3 - 1) * (1 - u) ^ ((k : ℝ) + 2 / 3 - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1u)), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1φ : 1 + φ u = (1 - u)⁻¹ := by
      dsimp [φ]
      field_simp
      ring
    have hpow_u : φ u ^ ((k : ℝ) - 1 / 3) =
        u ^ ((k : ℝ) - 1 / 3) * (1 - u) ^ (-( (k : ℝ) - 1 / 3)) := by
      dsimp [φ]
      rw [div_eq_mul_inv, Real.mul_rpow hu0.le (inv_nonneg.mpr h1u.le),
        ← Real.rpow_neg_one, ← Real.rpow_mul h1u.le]
      ring_nf
    have hpow_1φ : (1 + φ u) ^ (-(2 * (k : ℝ) + 4 / 3)) = (1 - u) ^ (2 * (k : ℝ) + 4 / 3) := by
      rw [h1φ, ← Real.rpow_neg_one, ← Real.rpow_mul h1u.le]
      ring_nf
    have hpow_jac : ((1 - u) ^ 2)⁻¹ = (1 - u) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (1 - u) 2, ← Real.rpow_neg h1u.le]
      norm_num
    rw [hpow_u, hpow_1φ, hpow_jac]
    calc
      (1 - u) ^ (-2 : ℝ) * (u ^ ((k : ℝ) - 1 / 3) * (1 - u) ^ (-((k : ℝ) - 1 / 3)) *
          (1 - u) ^ (2 * (k : ℝ) + 4 / 3))
          = u ^ ((k : ℝ) - 1 / 3) * ((1 - u) ^ (-2 : ℝ) *
              ((1 - u) ^ (-((k : ℝ) - 1 / 3)) * (1 - u) ^ (2 * (k : ℝ) + 4 / 3))) := by ring
      _ = u ^ ((k : ℝ) + 2 / 3 - 1) * (1 - u) ^ ((k : ℝ) + 2 / 3 - 1) := by
        rw [← Real.rpow_add h1u, ← Real.rpow_add h1u]
        ring_nf
  rw [hcongr]
  have hpos_r : 0 < (k : ℝ) + 2 / 3 := by positivity
  have hconv := Complex.betaIntegral_convergent (u := ((k : ℝ) + 2 / 3 : ℂ))
    (v := ((k : ℝ) + 2 / 3 : ℂ)) (by simpa using hpos_r) (by simpa using hpos_r)
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div ((k : ℝ) + 2 / 3 : ℂ) ((k : ℝ) + 2 / 3 : ℂ)
    (by simpa using hpos_r) (by simpa using hpos_r)
  have hre := congr_arg Complex.re hbeta
  have hre_lhs : (Complex.betaIntegral ((k : ℝ) + 2 / 3 : ℂ) ((k : ℝ) + 2 / 3 : ℂ)).re =
      ∫ x in Set.Ioo (0 : ℝ) 1, x ^ ((k : ℝ) + 2 / 3 - 1) * (1 - x) ^ ((k : ℝ) + 2 / 3 - 1) := by
    rw [Complex.betaIntegral, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hconv,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hc1 : (x : ℂ) ^ (((k : ℝ) + 2 / 3 : ℂ) - 1) = ↑(x ^ ((k : ℝ) + 2 / 3 - 1)) := by
      rw [Complex.ofReal_cpow hx.1.le]
      push_cast
      ring_nf
    have hc2 : (1 - (x : ℂ)) ^ (((k : ℝ) + 2 / 3 : ℂ) - 1) = ↑((1 - x) ^ ((k : ℝ) + 2 / 3 - 1)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (sub_pos.mpr hx.2).le]
      push_cast
      ring_nf
    simp only [Complex.reCLM_apply]
    rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre_rhs : (Complex.Gamma ((k : ℝ) + 2 / 3 : ℂ) * Complex.Gamma ((k : ℝ) + 2 / 3 : ℂ) /
      Complex.Gamma (((k : ℝ) + 2 / 3 : ℂ) + ((k : ℝ) + 2 / 3 : ℂ))).re =
      Real.Gamma ((k : ℝ) + 2 / 3) ^ 2 / Real.Gamma (2 * (k : ℝ) + 4 / 3) := by
    have hgamma1 : Complex.Gamma ((k : ℝ) + 2 / 3 : ℂ) = ↑(Real.Gamma ((k : ℝ) + 2 / 3)) := by
      rw [← Complex.Gamma_ofReal]
      push_cast
      rfl
    have hgamma2 : Complex.Gamma (((k : ℝ) + 2 / 3 : ℂ) + ((k : ℝ) + 2 / 3 : ℂ)) =
        ↑(Real.Gamma (2 * (k : ℝ) + 4 / 3)) := by
      rw [← Complex.Gamma_ofReal]
      congr 1
      push_cast
      ring
    rw [hgamma1, hgamma2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, sq]
  rw [hre_lhs, hre_rhs] at hre
  have hint_real : IntegrableOn (fun x : ℝ => x ^ ((k : ℝ) + 2 / 3 - 1) * (1 - x) ^ ((k : ℝ) + 2 / 3 - 1))
      (Set.Ioo 0 1) := by
    have hre_int : IntegrableOn (fun x : ℝ => Complex.reCLM ((x : ℂ) ^ (((k : ℝ) + 2 / 3 : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((k : ℝ) + 2 / 3 : ℂ) - 1))) (Set.Ioc 0 1) :=
      Complex.reCLM.integrable_comp hconv.1
    refine (hre_int.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun x hx => ?_) measurableSet_Ioo
    have hc1 : (x : ℂ) ^ (((k : ℝ) + 2 / 3 : ℂ) - 1) = ↑(x ^ ((k : ℝ) + 2 / 3 - 1)) := by
      rw [Complex.ofReal_cpow hx.1.le]; push_cast; ring_nf
    have hc2 : (1 - (x : ℂ)) ^ (((k : ℝ) + 2 / 3 : ℂ) - 1) = ↑((1 - x) ^ ((k : ℝ) + 2 / 3 - 1)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (sub_pos.mpr hx.2).le]
      push_cast; ring_nf
    simp only [Complex.reCLM_apply]
    rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre, ofReal_integral_eq_lintegral_ofReal hint_real]
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma choose_eq_inv_factorial_ascPochhammer (k : ℕ) :
    Ring.choose ((2 / 3 : ℝ) + (k : ℝ) - 1) k =
      ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ)) := by
  rw [← Ring.multichoose_eq]
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (2 / 3 : ℝ) k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1
  have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_inv_mul_iff_mul_eq₀ hfact, h1]

private lemma term_coeff_eq (k : ℕ) :
    (4 : ℝ) ^ k * (Real.Gamma ((k : ℝ) + 2 / 3) ^ 2 / Real.Gamma (2 * (k : ℝ) + 4 / 3)) =
      (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
        ((ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (7 / 6 : ℝ))⁻¹) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hg1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 / 3) =
        ((k : ℝ) + 2 / 3) * Real.Gamma ((k : ℝ) + 2 / 3) := by
      have harg : ((k + 1 : ℕ) : ℝ) + 2 / 3 = ((k : ℝ) + 2 / 3) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one (by positivity)]
    have hg2 : Real.Gamma (2 * ((k + 1 : ℕ) : ℝ) + 4 / 3) =
        (2 * (k : ℝ) + 7 / 3) * (2 * (k : ℝ) + 4 / 3) * Real.Gamma (2 * (k : ℝ) + 4 / 3) := by
      have harg1 : 2 * ((k + 1 : ℕ) : ℝ) + 4 / 3 = (2 * (k : ℝ) + 7 / 3) + 1 := by push_cast; ring
      have harg2 : 2 * (k : ℝ) + 7 / 3 = (2 * (k : ℝ) + 4 / 3) + 1 := by ring
      rw [harg1, Real.Gamma_add_one (by positivity), harg2, Real.Gamma_add_one (by positivity)]
      ring
    have hpoch1 : (ascPochhammer ℝ (k + 1)).eval (2 / 3 : ℝ) =
        (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((2 / 3 : ℝ) + k) :=
      ascPochhammer_succ_eval k (2 / 3 : ℝ)
    have hpoch2 : (ascPochhammer ℝ (k + 1)).eval (7 / 6 : ℝ) =
        (ascPochhammer ℝ k).eval (7 / 6 : ℝ) * ((7 / 6 : ℝ) + k) :=
      ascPochhammer_succ_eval k (7 / 6 : ℝ)
    have hne1 : (2 * (k : ℝ) + 7 / 3) ≠ 0 := by positivity
    have hne2 : (2 * (k : ℝ) + 4 / 3) ≠ 0 := by positivity
    have hne3 : (7 / 6 : ℝ) + k ≠ 0 := by positivity
    have hne4 : Real.Gamma (2 * (k : ℝ) + 4 / 3) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hne5 : (ascPochhammer ℝ k).eval (7 / 6 : ℝ) ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      push Not
      intro m _
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [pow_succ, hg1, hg2, hpoch1, hpoch2]
    calc
      (4 : ℝ) ^ k * 4 * ((((k : ℝ) + 2 / 3) * Real.Gamma ((k : ℝ) + 2 / 3)) ^ 2 /
          ((2 * (k : ℝ) + 7 / 3) * (2 * (k : ℝ) + 4 / 3) * Real.Gamma (2 * (k : ℝ) + 4 / 3)))
          = ((4 : ℝ) ^ k * (Real.Gamma ((k : ℝ) + 2 / 3) ^ 2 / Real.Gamma (2 * (k : ℝ) + 4 / 3))) *
              (4 * ((k : ℝ) + 2 / 3) ^ 2 / ((2 * (k : ℝ) + 7 / 3) * (2 * (k : ℝ) + 4 / 3))) := by
            field_simp
      _ = (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
              ((ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (7 / 6 : ℝ))⁻¹) *
              (((2 / 3 : ℝ) + k) * ((7 / 6 : ℝ) + k)⁻¹) := by
          rw [ih]
          congr 1
          field_simp
          ring
      _ = (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
              ((ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((2 / 3 : ℝ) + k) *
                ((ascPochhammer ℝ k).eval (7 / 6 : ℝ) * ((7 / 6 : ℝ) + k))⁻¹) := by
          rw [mul_inv]
          ring

private lemma J_eval {ρ : ℝ} (hρ : |ρ| < 1) :
    J ρ = ENNReal.ofReal
      ((Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) * areaHypergeom ((1 - ρ) / 2)) := by
  set z : ℝ := (1 - ρ) / 2
  have hz_pos : 0 < z := by
    dsimp [z]
    linarith [(abs_lt.mp hρ).2]
  have hz_lt : z < 1 := by
    dsimp [z]
    linarith [(abs_lt.mp hρ).1]
  have hterm_nn : ∀ k : ℕ, 0 ≤ (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) *
      (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (7 / 6 : ℝ))⁻¹ * z ^ k := by
    intro k
    have hp1 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) k
    have hp2 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 6) k
    positivity
  have hser := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 / 3 : ℝ)
  have hJ_expand : J ρ = ∫⁻ t in Set.Ioi (0 : ℝ),
      ∑' k : ℕ, ENNReal.ofReal (Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k *
        t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have h1t : 0 < 1 + t := by linarith
    set w : ℝ := 4 * z * t / (1 + t) ^ 2
    have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
    have h4t : 4 * t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg (1 - t)]
    have hw_le : w ≤ z := by
      dsimp [w]
      rw [div_le_iff₀ (sq_pos_of_pos h1t)]
      nlinarith
    have hw_lt1 : w < 1 := lt_of_le_of_lt hw_le hz_lt
    have hquad_eq : 1 + 2 * ρ * t + t ^ 2 = (1 + t) ^ 2 * (1 - w) := by
      dsimp [w, z]
      field_simp [h1t.ne']
      ring
    have hquad_rpow : (1 + 2 * ρ * t + t ^ 2) ^ (-2 / 3 : ℝ) =
        (1 + t) ^ (-4 / 3 : ℝ) * (1 - w) ^ (-2 / 3 : ℝ) := by
      rw [hquad_eq, Real.mul_rpow (sq_nonneg _) (sub_pos.mpr hw_lt1).le]
      congr 1
      rw [← Real.rpow_natCast (1 + t) 2, ← Real.rpow_mul h1t.le]
      norm_num
    have hball : w ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs, abs_of_nonneg hw_nn,
        ENNReal.ofReal_lt_one]
      exact hw_lt1
    have hsum_w := hser.hasSum hball
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      one_div, ← Real.rpow_neg (sub_pos.mpr hw_lt1).le] at hsum_w
    have hsum_full := hsum_w.mul_left (t ^ (-1 / 3 : ℝ) * (1 + t) ^ (-4 / 3 : ℝ))
    have hsum_rw : (fun k : ℕ => t ^ (-1 / 3 : ℝ) * (1 + t) ^ (-4 / 3 : ℝ) *
        (Ring.choose ((2 / 3 : ℝ) + k - 1) k * w ^ k)) =
        fun k : ℕ => Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k *
          t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3)) := by
      ext k
      have hw_pow : w ^ k = (4 * z) ^ k * t ^ (k : ℝ) * (1 + t) ^ (-(2 * (k : ℝ))) := by
        dsimp [w]
        rw [div_pow, mul_pow, div_eq_mul_inv, Real.rpow_natCast t k,
          ← Real.rpow_natCast (1 + t) 2, ← Real.rpow_mul_natCast h1t.le,
          ← Real.rpow_neg h1t.le]
        ring_nf
      rw [hw_pow]
      calc
        t ^ (-1 / 3 : ℝ) * (1 + t) ^ (-4 / 3 : ℝ) *
            (Ring.choose ((2 / 3 : ℝ) + k - 1) k *
              ((4 * z) ^ k * t ^ (k : ℝ) * (1 + t) ^ (-(2 * (k : ℝ)))))
            = Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k *
                (t ^ (-1 / 3 : ℝ) * t ^ (k : ℝ)) *
                ((1 + t) ^ (-4 / 3 : ℝ) * (1 + t) ^ (-(2 * (k : ℝ)))) := by ring
        _ = Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k *
              t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3)) := by
          rw [← Real.rpow_add ht0, ← Real.rpow_add h1t]
          ring_nf
    rw [hsum_rw] at hsum_full
    have hneg_div : (-(2 / 3 : ℝ)) = (-2 / 3 : ℝ) := by norm_num
    rw [hneg_div] at hsum_full
    rw [hquad_rpow, ← mul_assoc, ← hsum_full.tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
    · intro k
      have hch : 0 ≤ Ring.choose ((2 / 3 : ℝ) + k - 1) k := by
        rw [choose_eq_inv_factorial_ascPochhammer]
        have hp1 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) k
        positivity
      positivity
    · exact hsum_full.summable
  rw [hJ_expand, lintegral_tsum]
  · have hterm_eval : ∀ k : ℕ,
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k *
            t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3)))) =
          ENNReal.ofReal ((Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
            ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) *
              (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (7 / 6 : ℝ))⁻¹ * z ^ k)) := by
      intro k
      have hch_nn : 0 ≤ Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k := by
        rw [choose_eq_inv_factorial_ascPochhammer]
        have hp1 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) k
        positivity
      have hpull : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k *
            t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3)))) =
          ENNReal.ofReal (Ring.choose ((2 / 3 : ℝ) + k - 1) k * (4 * z) ^ k) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1 / 3) * (1 + t) ^ (-(2 * (k : ℝ) + 4 / 3))) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [← ENNReal.ofReal_mul hch_nn]
        congr 1
        ring
      rw [hpull, beta_eval k, ← ENNReal.ofReal_mul hch_nn]
      congr 1
      rw [choose_eq_inv_factorial_ascPochhammer, mul_pow]
      calc
        (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((4 : ℝ) ^ k * z ^ k) *
            (Real.Gamma ((k : ℝ) + 2 / 3) ^ 2 / Real.Gamma (2 * (k : ℝ) + 4 / 3))
            = ((4 : ℝ) ^ k * (Real.Gamma ((k : ℝ) + 2 / 3) ^ 2 / Real.Gamma (2 * (k : ℝ) + 4 / 3))) *
                ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * z ^ k) := by ring
        _ = (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
              ((ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (7 / 6 : ℝ))⁻¹) *
              ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * z ^ k) := by rw [term_coeff_eq k]
        _ = (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
              ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) *
                (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (7 / 6 : ℝ))⁻¹ * z ^ k) := by
          ring
    simp_rw [hterm_eval]
    have hrad : (ordinaryHypergeometricSeries ℝ (2 / 3 : ℝ) (2 / 3) (7 / 6)).radius = 1 := by
      refine ordinaryHypergeometricSeries_radius_eq_one ℝ (2 / 3 : ℝ) (2 / 3) (7 / 6) fun k => ?_
      refine ⟨?_, ?_, ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    have hball_hg : z ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ (2 / 3 : ℝ) (2 / 3) (7 / 6)).radius := by
      rw [Metric.mem_eball, edist_zero_right, hrad, Real.enorm_eq_ofReal_abs, abs_of_pos hz_pos,
        ENNReal.ofReal_lt_one]
      exact hz_lt
    have hsumm : Summable fun k : ℕ =>
        (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) * (ascPochhammer ℝ k).eval (2 / 3 : ℝ) *
          ((ascPochhammer ℝ k).eval (7 / 6 : ℝ))⁻¹ * z ^ k := by
      have hs := (ordinaryHypergeometricSeries ℝ (2 / 3 : ℝ) (2 / 3) (7 / 6)).summable hball_hg
      simpa only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul] using hs
    have hsumm_mul := hsumm.mul_left (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3))
    have hgamma_nn : 0 ≤ Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3) :=
      div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos (by norm_num)).le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hgamma_nn (hterm_nn k)) hsumm_mul,
      tsum_mul_left]
    congr 1
    dsimp [OMA.S_mo_452477.areaHypergeom]
    rw [ordinaryHypergeometric_eq_tsum]
    simp only [smul_eq_mul]
  · intro k
    exact (Measurable.aemeasurable (by fun_prop)).restrict

/-! ## Part 4. Main proof and concrete specialization -/

private lemma general_area :
    ∀ (L₁ L₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ) (F : QuadraticForm ℝ (ℝ × ℝ))
      (hL : Function.Bijective (L₁.prod L₂)) (_ : F.PosDef),
    let L := LinearEquiv.ofBijective (L₁.prod L₂) hL
    let a := F (L.symm (1, 0))
    let c := F (L.symm (0, 1))
    let b := (F (L.symm (1, 1)) - a - c) / 2
    let D := Real.sqrt a * Real.sqrt c
    let ρ := b / D
    volume {p : ℝ × ℝ | |L₁ p * L₂ p * (F p) ^ 2| ≤ 1} =
      ENNReal.ofReal (|(L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| *
        D ^ (-2 / 3 : ℝ) * (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
        (OMA.S_mo_452477.areaHypergeom ((1 - ρ) / 2) +
         OMA.S_mo_452477.areaHypergeom ((1 + ρ) / 2))) := by
  intro L₁ L₂ F hL hF L a c b D ρ
  obtain ⟨_, _, hD, _, hρ⟩ := posDef_params hF
  rw [linear_reduce L₁ L₂ F hL hF, area_unit_eq_split hρ,
    J_eval hρ, J_eval (by rwa [abs_neg])]
  have h1 : (1 - -ρ) / 2 = (1 + ρ) / 2 := by ring
  rw [h1]
  have hgamma_nn : 0 ≤ Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3) :=
    div_nonneg (sq_nonneg _) (Real.Gamma_pos_of_pos (by norm_num)).le
  have hhg_nn : ∀ w : ℝ, 0 ≤ w → w < 1 → 0 ≤ OMA.S_mo_452477.areaHypergeom w := by
    intro w hw0 hw1
    dsimp [OMA.S_mo_452477.areaHypergeom]
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_nonneg fun k => ?_
    simp only [smul_eq_mul]
    have hp1 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) k
    have hp2 := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 6) k
    positivity
  have hw1_pos : 0 ≤ (1 - ρ) / 2 := by linarith [(abs_lt.mp hρ).2]
  have hw1_lt : (1 - ρ) / 2 < 1 := by linarith [(abs_lt.mp hρ).1]
  have hw2_pos : 0 ≤ (1 + ρ) / 2 := by linarith [(abs_lt.mp hρ).1]
  have hw2_lt : (1 + ρ) / 2 < 1 := by linarith [(abs_lt.mp hρ).2]
  have hJ1_nn : 0 ≤ (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
      OMA.S_mo_452477.areaHypergeom ((1 - ρ) / 2) :=
    mul_nonneg hgamma_nn (hhg_nn _ hw1_pos hw1_lt)
  have hJ2_nn : 0 ≤ (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
      OMA.S_mo_452477.areaHypergeom ((1 + ρ) / 2) :=
    mul_nonneg hgamma_nn (hhg_nn _ hw2_pos hw2_lt)
  rw [← ENNReal.ofReal_add hJ1_nn hJ2_nn,
    ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hD _).le)]
  congr 1
  ring

private lemma example_area :
    volume {p : ℝ × ℝ | |p.2 * (p.1 + 7 * p.2) *
        (p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2) ^ 2| ≤ 1} =
      ENNReal.ofReal ((7 : ℝ) ^ (-2 / 3 : ℝ) *
        (Real.Gamma (2 / 3) ^ 2 / Real.Gamma (4 / 3)) *
        (OMA.S_mo_452477.areaHypergeom (27 / 28) + OMA.S_mo_452477.areaHypergeom (1 / 28))) := by
  let L₁ : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  let L₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + (7 : ℝ) • LinearMap.snd ℝ ℝ ℝ
  let F : QuadraticForm ℝ (ℝ × ℝ) :=
    QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) +
    QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) +
    (7 : ℝ) • QuadraticMap.linMulLin (LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)
  have hF_eval : ∀ p : ℝ × ℝ, F p = p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2 := by
    intro p
    simp [F, QuadraticMap.linMulLin_apply, sq]
  have hL : Function.Bijective (L₁.prod L₂) := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨fun q : ℝ × ℝ => (q.2 - 7 * q.1, q.1), ?_, ?_⟩
    · intro p
      ext <;> simp [L₁, L₂]
    · intro q
      ext <;> simp [L₁, L₂]
  have hF : F.PosDef := by
    intro p hp
    rw [hF_eval]
    have h0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1 h.2)
    have hsq : p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2 = (p.1 + p.2 / 2) ^ 2 + 27 / 4 * p.2 ^ 2 := by
      ring
    rw [hsq]
    rcases h0 with h1 | h2
    · by_cases hp2 : p.2 = 0
      · simp only [hp2, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        positivity
      · have : 0 < 27 / 4 * p.2 ^ 2 := by positivity
        linarith [sq_nonneg (p.1 + p.2 / 2)]
    · have : 0 < 27 / 4 * p.2 ^ 2 := by positivity
      linarith [sq_nonneg (p.1 + p.2 / 2)]
  have hgen := general_area L₁ L₂ F hL hF
  set L := LinearEquiv.ofBijective (L₁.prod L₂) hL
  have hsymm : ∀ q : ℝ × ℝ, L.symm q = (q.2 - 7 * q.1, q.1) := by
    intro q
    apply L.injective
    rw [L.apply_symm_apply]
    ext <;> simp [L, L₁, L₂]
  have ha : F (L.symm (1, 0)) = 49 := by
    rw [hsymm, hF_eval]; norm_num
  have hc : F (L.symm (0, 1)) = 1 := by
    rw [hsymm, hF_eval]; norm_num
  have hb : (F (L.symm (1, 1)) - F (L.symm (1, 0)) - F (L.symm (0, 1))) / 2 = -13 / 2 := by
    rw [hsymm, hF_eval, ha, hc]; norm_num
  have hD : Real.sqrt (F (L.symm (1, 0))) * Real.sqrt (F (L.symm (0, 1))) = 7 := by
    rw [ha, hc, Real.sqrt_one, mul_one, show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdet : |(L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det| = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
    have hm : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (L.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = !![-7, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
          Module.Basis.coe_finTwoProd_repr, hsymm]
    rw [hm, Matrix.det_fin_two_of]
    norm_num
  have hset : {p : ℝ × ℝ | |L₁ p * L₂ p * (F p) ^ 2| ≤ 1} =
      {p : ℝ × ℝ | |p.2 * (p.1 + 7 * p.2) * (p.1 ^ 2 + p.1 * p.2 + 7 * p.2 ^ 2) ^ 2| ≤ 1} := by
    ext p
    simp [L₁, L₂, hF_eval]
  rw [hset] at hgen
  rw [hgen]
  rw [hb, hD, hdet]
  congr 1
  ring_nf

end MO452477Proof

theorem OMA.solution : type_of% @OMA.S_mo_452477.main :=
  ⟨MO452477Proof.general_area, MO452477Proof.example_area⟩
