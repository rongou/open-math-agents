import OMAStatements.S_mo_450695
import Mathlib

namespace OMA.MO450695

open OMA.S_mo_450695

open OMA.S_mo_450695

open scoped Matrix.Norms.Elementwise

theorem christoffel_self (x u : V) : christoffel x u u = 0 := by
  unfold christoffel
  rw [show u 0 * u 1 - u 1 * u 0 = 0 by ring, mul_zero, zero_smul]

def pos (i : Fin 2) : (V × Mat) →ₗ[ℝ] ℝ where
  toFun z := z.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ent (i j : Fin 2) : (V × Mat) →ₗ[ℝ] ℝ where
  toFun z := z.2 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem comp_deriv (l : (V × Mat) →ₗ[ℝ] ℝ) {γ : ℝ → V × Mat} {w : V × Mat} {t : ℝ}
    (h : HasDerivAt γ w t) : HasDerivAt (fun s => l (γ s)) (l w) t := by
  have h1 := (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt t h
  exact h1

theorem field_eqs (z : V × Mat) (t : ℝ) :
    (cartan exampleA exampleV t z).1 0 = z.2 0 0 ∧
    (cartan exampleA exampleV t z).2 0 0 = z.2 0 1 ∧
    (cartan exampleA exampleV t z).2 0 1 =
      3 * z.1 0 * (z.2 1 0 * z.2 0 1 - z.2 0 0 * z.2 1 1) ∧
    (cartan exampleA exampleV t z).2 1 0 = z.2 1 1 ∧
    (cartan exampleA exampleV t z).2 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cartan, exampleA, exampleV, christoffel, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct] <;> first | ring1 | (right; ring1)

theorem blowup (X P W B D : ℝ → ℝ)
    (hX : ∀ t, HasDerivAt X (P t) t) (hP : ∀ t, HasDerivAt P (W t) t)
    (hW : ∀ t, HasDerivAt W (3 * X t * (B t * W t - P t * D t)) t)
    (hB : ∀ t, HasDerivAt B (D t) t) (hD : ∀ t, HasDerivAt D 0 t)
    (X0 : X 0 = 1) (P0 : P 0 = 1) (W0 : W 0 = 2) (B0 : B 0 = 1) (D0 : D 0 = 0) : False := by
  have cX : Continuous X := continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt
  have cP : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have cW : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW t).continuousAt
  have cB : Continuous B := continuous_iff_continuousAt.mpr fun t => (hB t).continuousAt
  have cD : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hD0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, D t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) (f' := fun _ => (0 : ℝ))
      cD.continuousOn (fun t _ => (hD t).hasDerivWithinAt) D0 (fun t _ => by simp)
  have hB1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, B t - 1 = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
      (f := fun t => B t - 1) (f' := fun t => D t)
      (cB.sub continuous_const).continuousOn
      (fun t _ => ((hB t).sub_const 1).hasDerivWithinAt) (by simp [B0])
      (fun t ht => by simp [hD0 t ⟨ht.1, ht.2.le⟩])
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cX.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cP.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have huv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((P t - X t * X t, W t - 2 * X t * P t) : ℝ × ℝ) = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 1 + C1 + 2 * C2)
      (f := fun t => ((P t - X t * X t, W t - 2 * X t * P t) : ℝ × ℝ))
      (f' := fun t => ((W t - (P t * X t + X t * P t),
        3 * X t * (B t * W t - P t * D t) - (2 * P t * P t + 2 * X t * W t)) : ℝ × ℝ))
    · exact ((cP.sub (cX.mul cX)).prodMk
        (cW.sub ((continuous_const.mul cX).mul cP))).continuousOn
    · intro t _
      exact (((hP t).sub ((hX t).mul (hX t))).prodMk
        ((hW t).sub (((hX t).const_mul 2).mul (hP t)))).hasDerivWithinAt
    · simp [X0, P0, W0]
    · intro t ht
      have hDt : D t = 0 := hD0 t ⟨ht.1, ht.2.le⟩
      have hBt : B t = 1 := by
        have := hB1 t ⟨ht.1, ht.2.le⟩
        linarith
      have hXb : |X t| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 t ⟨ht.1, ht.2.le⟩
      have hPb : |P t| ≤ C2 := by simpa [Real.norm_eq_abs] using hC2 t ⟨ht.1, ht.2.le⟩
      have e1 : W t - (P t * X t + X t * P t) = W t - 2 * X t * P t := by ring
      have e2 : 3 * X t * (B t * W t - P t * D t) - (2 * P t * P t + 2 * X t * W t)
          = X t * (W t - 2 * X t * P t) - 2 * P t * (P t - X t * X t) := by
        rw [hDt, hBt]
        ring
      simp only [Prod.norm_def, Real.norm_eq_abs]
      rw [e1, e2]
      have hm1 : |P t - X t * X t| ≤ max |P t - X t * X t| |W t - 2 * X t * P t| :=
        le_max_left _ _
      have hm2 : |W t - 2 * X t * P t| ≤ max |P t - X t * X t| |W t - 2 * X t * P t| :=
        le_max_right _ _
      have hm0 : 0 ≤ max |P t - X t * X t| |W t - 2 * X t * P t| :=
        le_trans (abs_nonneg _) hm1
      have hC1' : 0 ≤ C1 := le_trans (abs_nonneg _) hXb
      have hC2' : 0 ≤ C2 := le_trans (abs_nonneg _) hPb
      apply max_le
      · nlinarith [mul_nonneg hC1' hm0, mul_nonneg hC2' hm0]
      · have h3 : |X t * (W t - 2 * X t * P t) - 2 * P t * (P t - X t * X t)| ≤
            |X t| * |W t - 2 * X t * P t| + 2 * |P t| * |P t - X t * X t| := by
          calc |X t * (W t - 2 * X t * P t) - 2 * P t * (P t - X t * X t)|
              ≤ |X t * (W t - 2 * X t * P t)| + |2 * P t * (P t - X t * X t)| := abs_sub _ _
            _ = |X t| * |W t - 2 * X t * P t| + 2 * |P t| * |P t - X t * X t| := by
                rw [abs_mul, abs_mul, abs_mul, abs_two]
        have h4 : |X t| * |W t - 2 * X t * P t| ≤
            C1 * max |P t - X t * X t| |W t - 2 * X t * P t| :=
          mul_le_mul hXb hm2 (abs_nonneg _) hC1'
        have h5 : |P t| * |P t - X t * X t| ≤
            C2 * max |P t - X t * X t| |W t - 2 * X t * P t| :=
          mul_le_mul hPb hm1 (abs_nonneg _) hC2'
        nlinarith [h3, h4, h5, hm0]
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t * (1 - t) - 1 = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C1)
      (f := fun t => X t * (1 - t) - 1)
      (f' := fun t => P t * (1 - t) + X t * (-1))
    · exact ((cX.mul (continuous_const.sub continuous_id)).sub continuous_const).continuousOn
    · intro t _
      exact (((hX t).mul ((hasDerivAt_id t).const_sub 1)).sub_const 1).hasDerivWithinAt
    · simp [X0]
    · intro t ht
      have hPt : P t = X t * X t := by
        have h := congrArg Prod.fst (huv t ⟨ht.1, ht.2.le⟩)
        simp at h
        linarith
      have hXb : |X t| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 t ⟨ht.1, ht.2.le⟩
      have e : P t * (1 - t) + X t * (-1) = X t * (X t * (1 - t) - 1) := by
        rw [hPt]
        ring
      simp only [Real.norm_eq_abs]
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_right hXb (abs_nonneg _)
  have h1 := hg 1 ⟨zero_le_one, le_rfl⟩
  norm_num at h1

theorem main' :
    (∀ z : V × V, ∃ γ : ℝ → V × V,
      γ 0 = z ∧ IsIntegralCurve γ geodesic) ∧
    Matrix.det initialFrame.2 ≠ 0 ∧
    (¬ ∃ γ : ℝ → V × Mat,
      γ 0 = initialFrame ∧
      IsIntegralCurve γ (cartan exampleA exampleV) ∧
      ∀ t, Matrix.det (γ t).2 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    refine ⟨fun s => (z.1 + s • z.2, z.2), by simp, ?_⟩
    intro t
    have h1 : HasDerivAt (fun s : ℝ => z.1 + s • z.2) z.2 t := by
      simpa using ((hasDerivAt_id t).smul_const z.2).const_add z.1
    have h2 : HasDerivAt (fun s : ℝ => ((z.1 + s • z.2, z.2) : V × V)) (z.2, 0) t :=
      h1.prodMk (hasDerivAt_const t z.2)
    have e : geodesic t (z.1 + t • z.2, z.2) = (z.2, 0) := by
      simp [geodesic, christoffel_self]
    show HasDerivAt (fun s : ℝ => ((z.1 + s • z.2, z.2) : V × V))
      (geodesic t (z.1 + t • z.2, z.2)) t
    rw [e]
    exact h2
  · simp [initialFrame, Matrix.det_fin_two]
  · rintro ⟨γ, h0, hγ, _⟩
    have hf := fun t => field_eqs (γ t) t
    refine blowup (fun s => (γ s).1 0) (fun s => (γ s).2 0 0) (fun s => (γ s).2 0 1)
      (fun s => (γ s).2 1 0) (fun s => (γ s).2 1 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t
      have h : HasDerivAt (fun s => (γ s).1 0) ((cartan exampleA exampleV t (γ t)).1 0) t :=
        comp_deriv (pos 0) (hγ t)
      rw [(hf t).1] at h
      exact h
    · intro t
      have h : HasDerivAt (fun s => (γ s).2 0 0) ((cartan exampleA exampleV t (γ t)).2 0 0) t :=
        comp_deriv (ent 0 0) (hγ t)
      rw [(hf t).2.1] at h
      exact h
    · intro t
      have h : HasDerivAt (fun s => (γ s).2 0 1) ((cartan exampleA exampleV t (γ t)).2 0 1) t :=
        comp_deriv (ent 0 1) (hγ t)
      rw [(hf t).2.2.1] at h
      exact h
    · intro t
      have h : HasDerivAt (fun s => (γ s).2 1 0) ((cartan exampleA exampleV t (γ t)).2 1 0) t :=
        comp_deriv (ent 1 0) (hγ t)
      rw [(hf t).2.2.2.1] at h
      exact h
    · intro t
      have h : HasDerivAt (fun s => (γ s).2 1 1) ((cartan exampleA exampleV t (γ t)).2 1 1) t :=
        comp_deriv (ent 1 1) (hγ t)
      rw [(hf t).2.2.2.2] at h
      exact h
    · simp [h0, initialFrame]
    · simp [h0, initialFrame]
    · simp [h0, initialFrame]
    · simp [h0, initialFrame]
    · simp [h0, initialFrame]

end OMA.MO450695

theorem OMA.solution : type_of% @OMA.S_mo_450695.main := by
  exact OMA.MO450695.main'
