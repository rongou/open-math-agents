/-
SPDX-License-Identifier: Apache-2.0
Formal statement by romechenko (upstream commit 3d9502dc291581a8c69a0e657e2112093c4fb2f3).
Proof from @jonradoff (PR #186710, commit c44d7814235ecff658f8ae2d1e1c18e4492c520c).
Source: https://github.com/lefttosolve2/open-math-agents/blob/c44d7814235ecff658f8ae2d1e1c18e4492c520c/proofs/mo-475486.lean
Changes: added source attribution and normalized line endings, and removed unused tactic steps and simp arguments.
-/

import OMAStatements.S_mo_475486

open Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace OMA.S_mo_475486

noncomputable instance instMSr : MeasurableSpace SL2 := borel SL2
instance instBSr : BorelSpace SL2 := ⟨rfl⟩

instance instLCM : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))

instance instLCr : LocallyCompactSpace SL2 :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ)).locallyCompactSpace

noncomputable def F0 (c d : ℝ) : ℝ := d / (c ^ 2 + d ^ 2)

noncomputable def psi0 (g : SL2) : ℂ :=
  ((F0 ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) : ℝ) : ℂ)

lemma row_pos (g : SL2) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 := by
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  by_contra hneg
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0), sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]
  have h2 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0), sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]
  rw [h1, h2] at hd
  simp at hd

lemma col_pos (g : SL2) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 := by
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  by_contra hneg
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0), sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
  have h2 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0), sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
  rw [h1, h2] at hd
  simp at hd

lemma smooth_psi0 : Smooth psi0 := by
  intro g
  refine ⟨fun M => ((M 1 1 / (M 1 0 ^ 2 + M 1 1 ^ 2 +
    (M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1) ^ 2) : ℝ) : ℂ), ?_, ?_⟩
  · have hc : ∀ i j : Fin 2,
        ContDiff ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) := by
      intro i j
      exact contDiff_apply_apply ℝ ℝ i j
    refine Complex.ofRealCLM.contDiff.comp ?_
    refine ContDiff.div (hc 1 1) ?_ ?_
    · exact (((hc 1 0).pow 2).add ((hc 1 1).pow 2)).add
        (((((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).sub contDiff_const).pow 2)
    · intro M h0
      have h1 : M 1 0 = 0 := by
        nlinarith [sq_nonneg (M 1 0), sq_nonneg (M 1 1),
          sq_nonneg (M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1)]
      have h2 : M 1 1 = 0 := by
        nlinarith [sq_nonneg (M 1 0), sq_nonneg (M 1 1),
          sq_nonneg (M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1)]
      rw [h1, h2] at h0
      norm_num at h0
  · refine Filter.Eventually.of_forall (fun h => ?_)
    have hd := h.2
    rw [Matrix.det_fin_two] at hd
    simp only [psi0, F0]
    rw [hd]
    simp


lemma coe_mul' (x y : SL2) :
    ((x * y : SL2) : Matrix (Fin 2) (Fin 2) ℝ) =
      (x : Matrix (Fin 2) (Fin 2) ℝ) * (y : Matrix (Fin 2) (Fin 2) ℝ) := rfl

lemma aCurve_add (s t : ℝ) : aCurve s * aCurve t = aCurve (s + t) := by
  apply Subtype.ext
  rw [coe_mul']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aCurve, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add,
    mul_comm]

lemma bCurve_add (s t : ℝ) : bCurve s * bCurve t = bCurve (s + t) := by
  apply Subtype.ext
  rw [coe_mul']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bCurve, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add,
    Real.sinh_add] <;> ring

lemma kCurve_add (s t : ℝ) : kCurve s * kCurve t = kCurve (s + t) := by
  apply Subtype.ext
  rw [coe_mul']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kCurve, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add,
    Real.sin_add] <;> ring

lemma along_along (γ : ℝ → SL2) (hγ : ∀ s t, γ s * γ t = γ (s + t)) (ψ : SL2 → ℂ) (g : SL2) :
    along γ (along γ ψ) g = deriv (deriv (fun t => ψ (g * γ t))) 0 := by
  unfold along
  congr 1
  funext t
  have key := deriv_comp_const_add (f := fun u => ψ (g * γ u)) (a := t) (x := 0)
  simp only [add_zero] at key
  rw [← key]
  congr 1
  funext s
  simp only [mul_assoc, hγ]

lemma quot2 (N N' N'' D D' D'' : ℝ → ℝ)
    (hN : ∀ t, HasDerivAt N (N' t) t) (hN' : ∀ t, HasDerivAt N' (N'' t) t)
    (hD : ∀ t, HasDerivAt D (D' t) t) (hD' : ∀ t, HasDerivAt D' (D'' t) t)
    (hD0 : ∀ t, D t ≠ 0) :
    deriv (deriv (fun t => ((N t / D t : ℝ) : ℂ))) 0 =
      ((((N'' 0 * D 0 - N 0 * D'' 0) * D 0 - 2 * D' 0 * (N' 0 * D 0 - N 0 * D' 0)) /
        D 0 ^ 3 : ℝ) : ℂ) := by
  have e1 : deriv (fun t => ((N t / D t : ℝ) : ℂ)) =
      fun t => (((N' t * D t - N t * D' t) / D t ^ 2 : ℝ) : ℂ) := by
    funext t; exact ((hN t).div (hD t) (hD0 t)).ofReal_comp.deriv
  rw [e1]
  have h2 : HasDerivAt (fun t => (N' t * D t - N t * D' t) / D t ^ 2)
      (((N'' 0 * D 0 + N' 0 * D' 0 - (N' 0 * D' 0 + N 0 * D'' 0)) * D 0 ^ 2 -
        (N' 0 * D 0 - N 0 * D' 0) * (2 * D 0 * D' 0)) / (D 0 ^ 2) ^ 2) 0 := by
    have h3 := ((((hN' 0).mul (hD 0)).sub ((hN 0).mul (hD' 0))).div ((hD 0).pow 2)
      (pow_ne_zero 2 (hD0 0)))
    refine h3.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    norm_num
  rw [h2.ofReal_comp.deriv]
  congr 1
  have := hD0 0
  field_simp
  ring

lemma row2 (P P' P'' Q Q' Q'' : ℝ → ℝ)
    (hP : ∀ t, HasDerivAt P (P' t) t) (hP' : ∀ t, HasDerivAt P' (P'' t) t)
    (hQ : ∀ t, HasDerivAt Q (Q' t) t) (hQ' : ∀ t, HasDerivAt Q' (Q'' t) t)
    (hD0 : ∀ t, P t ^ 2 + Q t ^ 2 ≠ 0) :
    deriv (deriv (fun t => ((Q t / (P t ^ 2 + Q t ^ 2) : ℝ) : ℂ))) 0 =
      ((((Q'' 0 * (P 0 ^ 2 + Q 0 ^ 2) - Q 0 * (2 * P' 0 ^ 2 + 2 * P 0 * P'' 0 + 2 * Q' 0 ^ 2 +
        2 * Q 0 * Q'' 0)) * (P 0 ^ 2 + Q 0 ^ 2) - 2 * (2 * P 0 * P' 0 + 2 * Q 0 * Q' 0) *
        (Q' 0 * (P 0 ^ 2 + Q 0 ^ 2) - Q 0 * (2 * P 0 * P' 0 + 2 * Q 0 * Q' 0))) /
        (P 0 ^ 2 + Q 0 ^ 2) ^ 3 : ℝ) : ℂ) := by
  refine quot2 Q Q' Q'' (fun t => P t ^ 2 + Q t ^ 2) (fun t => 2 * P t * P' t + 2 * Q t * Q' t)
    (fun t => 2 * P' t ^ 2 + 2 * P t * P'' t + 2 * Q' t ^ 2 + 2 * Q t * Q'' t) hQ hQ' ?_ ?_ hD0
  · intro t
    refine (((hP t).pow 2).add ((hQ t).pow 2)).congr_deriv ?_
    push_cast
    ring
  · intro t
    refine ((((hP t).const_mul 2).mul (hP' t))).add (((hQ t).const_mul 2).mul (hQ' t))
      |>.congr_deriv ?_
    ring

lemma mul_aCurve_ent (g : SL2) (t : ℝ) :
    ((g * aCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp t ∧
    ((g * aCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.exp (-t) := by
  rw [coe_mul']
  simp [aCurve, Matrix.mul_apply, Fin.sum_univ_two]

lemma mul_bCurve_ent (g : SL2) (t : ℝ) :
    ((g * bCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cosh t +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sinh t ∧
    ((g * bCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sinh t +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cosh t := by
  rw [coe_mul']
  simp [bCurve, Matrix.mul_apply, Fin.sum_univ_two]

lemma mul_kCurve_ent (g : SL2) (t : ℝ) :
    ((g * kCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cos t -
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sin t ∧
    ((g * kCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sin t +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cos t := by
  rw [coe_mul']
  simp [kCurve, Matrix.mul_apply, Fin.sum_univ_two]
  constructor

lemma casimir_psi0 (g : SL2) : casimir psi0 g = -((1 : ℝ) : ℂ) * psi0 g := by
  have hq : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 ≠ 0 :=
    (row_pos g).ne'
  unfold casimir
  rw [along_along aCurve aCurve_add, along_along bCurve bCurve_add,
    along_along kCurve kCurve_add]
  have ea : (fun t => psi0 (g * aCurve t)) = fun t =>
      ((((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.exp (-t)) /
        (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp t) ^ 2 +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.exp (-t)) ^ 2) : ℝ) : ℂ) := by
    funext t
    obtain ⟨h1, h2⟩ := mul_aCurve_ent g t
    simp only [psi0, F0, h1, h2]
  have eb : (fun t => psi0 (g * bCurve t)) = fun t =>
      ((((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sinh t +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cosh t) /
        (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cosh t +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sinh t) ^ 2 +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sinh t +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cosh t) ^ 2) : ℝ) : ℂ) := by
    funext t
    obtain ⟨h1, h2⟩ := mul_bCurve_ent g t
    simp only [psi0, F0, h1, h2]
  have ek : (fun t => psi0 (g * kCurve t)) = fun t =>
      ((((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sin t +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cos t) /
        (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cos t -
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sin t) ^ 2 +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sin t +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cos t) ^ 2) : ℝ) : ℂ) := by
    funext t
    obtain ⟨h1, h2⟩ := mul_kCurve_ent g t
    simp only [psi0, F0, h1, h2]
  have ha := row2 (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.exp (-t))
    (fun t => -((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.exp (-t)))
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.exp (-t))
    (fun t => (Real.hasDerivAt_exp t).const_mul _)
    (fun t => (Real.hasDerivAt_exp t).const_mul _)
    (fun t => ((hasDerivAt_id t).neg.exp.const_mul _).congr_deriv (by simp))
    (fun t => (((hasDerivAt_id t).neg.exp.const_mul _).neg).congr_deriv (by simp))
    (fun t => by
      have h := row_pos (g * aCurve t)
      obtain ⟨h1, h2⟩ := mul_aCurve_ent g t
      rw [h1, h2] at h
      exact h.ne')
  have hb := row2
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cosh t +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sinh t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sinh t +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cosh t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cosh t +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sinh t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sinh t +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cosh t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cosh t +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sinh t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sinh t +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cosh t)
    (fun t => ((Real.hasDerivAt_cosh t).const_mul _).add ((Real.hasDerivAt_sinh t).const_mul _))
    (fun t => ((Real.hasDerivAt_sinh t).const_mul _).add ((Real.hasDerivAt_cosh t).const_mul _))
    (fun t => ((Real.hasDerivAt_sinh t).const_mul _).add ((Real.hasDerivAt_cosh t).const_mul _))
    (fun t => ((Real.hasDerivAt_cosh t).const_mul _).add ((Real.hasDerivAt_sinh t).const_mul _))
    (fun t => by
      have h := row_pos (g * bCurve t)
      obtain ⟨h1, h2⟩ := mul_bCurve_ent g t
      rw [h1, h2] at h
      exact h.ne')
  have hk := row2
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cos t -
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sin t)
    (fun t => -((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sin t) -
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cos t)
    (fun t => -((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cos t) +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sin t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sin t +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cos t)
    (fun t => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.cos t -
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.sin t)
    (fun t => -((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.sin t) -
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * Real.cos t)
    (fun t => (((Real.hasDerivAt_cos t).const_mul _).sub
      ((Real.hasDerivAt_sin t).const_mul _)).congr_deriv (by ring))
    (fun t => ((((Real.hasDerivAt_sin t).const_mul _).neg).sub
      ((Real.hasDerivAt_cos t).const_mul _)).congr_deriv (by ring))
    (fun t => ((Real.hasDerivAt_sin t).const_mul _).add ((Real.hasDerivAt_cos t).const_mul _)
      |>.congr_deriv (by ring))
    (fun t => (((Real.hasDerivAt_cos t).const_mul _).sub
      ((Real.hasDerivAt_sin t).const_mul _)).congr_deriv (by ring))
    (fun t => by
      have h := row_pos (g * kCurve t)
      obtain ⟨h1, h2⟩ := mul_kCurve_ent g t
      rw [h1, h2] at h
      exact h.ne')
  rw [ea, ha, eb, hb, ek, hk]
  unfold psi0 F0
  rw [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  simp only [Real.exp_zero, Real.cosh_zero, Real.sinh_zero, Real.cos_zero, Real.sin_zero, neg_zero,
    mul_one, mul_zero, add_zero, zero_add, sub_zero]
  field_simp
  ring

lemma eigen_psi0 : Eigenfunction 1 psi0 := ⟨smooth_psi0, casimir_psi0⟩

lemma continuous_psi0 : Continuous psi0 := by
  unfold psi0 F0
  have hc : ∀ i j : Fin 2, Continuous (fun g : SL2 => (g : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    intro i j
    exact (continuous_apply j).comp
      (Matrix.SpecialLinearGroup.continuous_apply (fun g : SL2 => g) continuous_id i)
  refine Complex.continuous_ofReal.comp ?_
  refine Continuous.div (hc 1 1) (((hc 1 0).pow 2).add ((hc 1 1).pow 2)) ?_
  intro g
  exact (row_pos g).ne'

lemma null_B (μ : Measure SL2) [μ.IsHaarMeasure] [μ.Regular] (K : Set SL2) (hK : IsCompact K) :
    μ ({h : SL2 | (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} ∩ K) = 0 := by
  let B : Set SL2 := {h | (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}
  let E := B ∩ K
  have hc : Continuous (fun h : SL2 => (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0) :=
    (continuous_apply 0).comp ((continuous_apply 1).comp continuous_subtype_val)
  have hB : IsClosed B := isClosed_eq hc continuous_const
  have hE : IsCompact E := hK.inter_left hB
  change μ E = 0
  by_contra hpos
  have hN := Measure.div_mem_nhds_one_of_haar_pos_ne_top μ E hE.measurableSet
    (bot_lt_iff_ne_bot.mpr hpos) hE.measure_lt_top.ne
  have hBN : B ∈ 𝓝 (1 : SL2) := by
    apply Filter.mem_of_superset hN
    intro g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_div.mp hg
    have hx0 : (x : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := hx.1
    have hy0 : (y : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := hy.1
    change ((x / y : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    simp [div_eq_mul_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, hx0, hy0]
  let c : ℝ → SL2 := fun t => ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
  have hcont : Continuous c := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hc0 : c 0 = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [c]
  have hn : c ⁻¹' B ∈ 𝓝 (0 : ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa [hc0] using hBN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  have ht : ε / 2 ∈ c ⁻¹' B := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity : 0 < ε / 2)]
    linarith)
  change ε / 2 = 0 at ht
  linarith

lemma psi0_scaled (h : SL2) (t : ℝ) :
    (Real.exp (-t) : ℂ) * psi0 (h⁻¹ * aCurve t) =
      (((h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / ((h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 *
        Real.exp (4 * t) + (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2) : ℝ) : ℂ) := by
  have hc : ((h⁻¹ * aCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      -(h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp t := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, aCurve]
  have hd : ((h⁻¹ * aCurve t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * Real.exp (-t) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, aCurve]
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have he4 : Real.exp (4 * t) = Real.exp t ^ 4 := by
    simpa using Real.exp_nat_mul t 4
  have hden : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 * Real.exp (4 * t) +
      (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 =
      Real.exp t ^ 2 * ((-(h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp t) ^ 2 +
      ((h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * Real.exp (-t)) ^ 2) := by
    rw [he4, Real.exp_neg]
    field_simp
  simp only [psi0, F0, hc, hd]
  rw [← Complex.ofReal_mul]
  apply congrArg (fun x : ℝ => (x : ℂ))
  rw [hden, div_mul_eq_div_div, ← mul_div_assoc]
  congr 1
  rw [Real.exp_neg]
  field_simp

lemma psi0_aCurve (t : ℝ) : psi0 (aCurve t) = (Real.exp t : ℂ) := by
  unfold psi0 F0
  congr 1
  simp only [aCurve, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have he : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg] at he ⊢
  field_simp
  ring

lemma conv_tendsto (μ : Measure SL2) [μ.IsHaarMeasure] [μ.Regular] (W : SL2 → ℂ)
    (hW : Kernel W) :
    Tendsto (fun n : ℕ => (Real.exp (-(n : ℝ)) : ℂ) * convolve μ W psi0 (aCurve n))
      atTop (𝓝 0) := by
  classical
  let a : SL2 → ℝ := fun h => (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : SL2 → ℝ := fun h => (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have ca : Continuous a := by
    dsimp [a]
    fun_prop
  have cb : Continuous b := by
    dsimp [b]
    fun_prop
  have hp (h : SL2) : 0 < b h ^ 2 + a h ^ 2 := by
    simpa [a, b, add_comm] using col_pos h
  let q : SL2 → ℝ := fun h => |a h| / (b h ^ 2 + a h ^ 2)
  have cq : Continuous q := ca.abs.div ((cb.pow 2).add (ca.pow 2))
    (fun h => ne_of_gt (hp h))
  have hK : IsCompact (tsupport W) := hW.2.1
  obtain ⟨C, hC⟩ := hW.2.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn cq.continuousOn
  let bound : SL2 → ℝ := (tsupport W).indicator (fun _ => |C| * |M|)
  have hbound : Integrable bound μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  let F : ℕ → SL2 → ℂ := fun n h =>
    W h * ((a h / (b h ^ 2 * Real.exp (4 * (n : ℝ)) + a h ^ 2) : ℝ) : ℂ)
  have hd (n : ℕ) (h : SL2) :
      b h ^ 2 + a h ^ 2 ≤ b h ^ 2 * Real.exp (4 * (n : ℝ)) + a h ^ 2 := by
    have he : 1 ≤ Real.exp (4 * (n : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith [sq_nonneg (b h)]
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hc : Continuous (fun h => a h /
        (b h ^ 2 * Real.exp (4 * (n : ℝ)) + a h ^ 2)) :=
      ca.div (((cb.pow 2).mul continuous_const).add (ca.pow 2))
        (fun h => ne_of_gt ((hp h).trans_le (hd n h)))
    exact (hW.1.mul (Complex.continuous_ofReal.comp hc).measurable).aestronglyMeasurable
  have hnorm (n : ℕ) : ∀ᵐ h ∂μ, ‖F n h‖ ≤ bound h := by
    apply Filter.Eventually.of_forall
    intro h
    by_cases hh : h ∈ tsupport W
    · have hr : ‖((a h / (b h ^ 2 * Real.exp (4 * (n : ℝ)) + a h ^ 2) : ℝ) : ℂ)‖
          ≤ q h := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos ((hp h).trans_le (hd n h))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (hp h) (hd n h)
      have hm : q h ≤ |M| := (le_abs_self (q h)).trans
        ((hM h hh).trans (le_abs_self M))
      dsimp [F, bound]
      rw [Set.indicator_of_mem hh, norm_mul]
      exact mul_le_mul ((hC h).trans (le_abs_self C)) (hr.trans hm)
        (norm_nonneg _) (abs_nonneg C)
    · have hw : W h = 0 := by
        by_contra hn
        exact hh (subset_tsupport W hn)
      simp [F, bound, hw, hh]
  have hae : ∀ᵐ h ∂μ, h ∉
      ({h : SL2 | (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} ∩ tsupport W) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using null_B μ (tsupport W) hK
  have hlim : ∀ᵐ h ∂μ, Tendsto (fun n => F n h) atTop (𝓝 0) := by
    filter_upwards [hae] with h hh
    by_cases hk : h ∈ tsupport W
    · have hb : b h ≠ 0 := fun hz => hh ⟨hz, hk⟩
      have he : Tendsto (fun n : ℕ => Real.exp (4 * (n : ℝ))) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
      have hdlim : Tendsto (fun n : ℕ =>
          b h ^ 2 * Real.exp (4 * (n : ℝ)) + a h ^ 2) atTop atTop :=
        (he.const_mul_atTop (sq_pos_of_ne_zero hb)).atTop_add tendsto_const_nhds
      have hr : Tendsto (fun n : ℕ => a h /
          (b h ^ 2 * Real.exp (4 * (n : ℝ)) + a h ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hdlim
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      simpa [F] using hc.const_mul (W h)
    · have hw : W h = 0 := by
        by_contra hn
        exact hk (subset_tsupport W hn)
      simp [F, hw]
  have ht := tendsto_integral_of_dominated_convergence bound hmeas hbound hnorm hlim
  have heq (n : ℕ) :
      (Real.exp (-(n : ℝ)) : ℂ) * convolve μ W psi0 (aCurve n) = ∫ h, F n h ∂μ := by
    rw [convolve, ← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro h
    dsimp [F, a, b]
    rw [← psi0_scaled]
    ring
  simpa only [heq, integral_zero] using ht

lemma not_strong (μ : Measure SL2) [μ.IsHaarMeasure] [μ.Regular] : ¬ Strong μ := by
  rintro ⟨V, hV, hy⟩
  obtain ⟨β, hβ, hconv⟩ := hy 1 le_rfl
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hβ
  have hlim := conv_tendsto μ (V t) (hV t)
  have heq : ∀ n : ℕ, (Real.exp (-(n : ℝ)) : ℂ) * convolve μ (V t) psi0 (aCurve n) =
      ((β t : ℝ) : ℂ) := by
    intro n
    rw [hconv psi0 eigen_psi0 t (aCurve n), psi0_aCurve]
    have h1 : (Real.exp (-(n : ℝ)) : ℂ) * (Real.exp (n : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    calc (Real.exp (-(n : ℝ)) : ℂ) * ((β t : ℂ) * (Real.exp (n : ℝ) : ℂ))
        = (β t : ℂ) * ((Real.exp (-(n : ℝ)) : ℂ) * (Real.exp (n : ℝ) : ℂ)) := by ring
      _ = (β t : ℂ) := by rw [h1, mul_one]
  simp only [heq] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  exact ht (by exact_mod_cast this)

end OMA.S_mo_475486

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475486.main) := by
  intro h
  exact OMA.S_mo_475486.not_strong MeasureTheory.Measure.haar
    (h MeasureTheory.Measure.haar inferInstance).2
