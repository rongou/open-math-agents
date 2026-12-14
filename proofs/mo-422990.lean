import OMAStatements.S_mo_422990

namespace OMA.P_mo_422990

open OMA.S_mo_422990

section OrthonormalFrames

private lemma dotProduct_self_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ dotProduct w w := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

private lemma ne_zero_of_dotProduct_eq_one {n : ℕ} {e : Fin n → ℝ} (he : dotProduct e e = 1) :
    e ≠ 0 := by
  intro h
  rw [h, dotProduct_zero] at he
  exact zero_ne_one he

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) :
    0 < dotProduct u u := by
  have hle : 0 ≤ dotProduct u u := dotProduct_self_nonneg u
  refine lt_of_le_of_ne hle ?_
  intro h0
  apply hu
  ext i
  have hsum : (∑ j : Fin n, u j * u j) = 0 := h0.symm
  have hi : u i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp hsum i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma bessel_pair {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
  set a := dotProduct v e₁
  set b := dotProduct v e₂
  let w : Fin n → ℝ := v - a • e₁ - b • e₂
  have hw : 0 ≤ dotProduct w w := dotProduct_self_nonneg w
  have he₂₁ : dotProduct e₂ e₁ = 0 := by
    rw [dotProduct_comm]
    exact h.2.2
  have he₁v : dotProduct e₁ v = a := dotProduct_comm e₁ v
  have he₂v : dotProduct e₂ v = b := dotProduct_comm e₂ v
  have hexp : dotProduct w w = dotProduct v v - a ^ 2 - b ^ 2 := by
    simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, h.1, h.2.1, h.2.2, he₂₁, he₁v, he₂v]
    ring
  linarith

private lemma parseval_fin2 (v e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
  set a := e₁ 0
  set b := e₁ 1
  set c := e₂ 0
  set d := e₂ 1
  have h1 : a ^ 2 + b ^ 2 = 1 := by
    have := h.1
    simp only [dotProduct, Fin.sum_univ_two] at this
    linarith
  have h2 : c ^ 2 + d ^ 2 = 1 := by
    have := h.2.1
    simp only [dotProduct, Fin.sum_univ_two] at this
    linarith
  have h12 : a * c + b * d = 0 := by
    have := h.2.2
    simp only [dotProduct, Fin.sum_univ_two] at this
    linarith
  have hbd : b * d = -(a * c) := by linarith
  have hc2 : c ^ 2 = b ^ 2 := by
    calc
      c ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) := by rw [h1, mul_one]
      _ = (a * c) ^ 2 + c ^ 2 * b ^ 2 := by ring
      _ = (b * d) ^ 2 + c ^ 2 * b ^ 2 := by rw [hbd]; ring
      _ = b ^ 2 * (c ^ 2 + d ^ 2) := by ring
      _ = b ^ 2 := by rw [h2, mul_one]
  have hd2 : d ^ 2 = a ^ 2 := by linarith
  have habcd : a * b + c * d = 0 := by
    have hsq : (a * b + c * d) ^ 2 = 0 := by
      calc
        (a * b + c * d) ^ 2 = a ^ 2 * b ^ 2 + 2 * (a * c) * (b * d) + c ^ 2 * d ^ 2 := by ring
        _ = a ^ 2 * c ^ 2 + 2 * (a * c) * (b * d) + b ^ 2 * d ^ 2 := by rw [hc2, hd2]
        _ = (a * c + b * d) ^ 2 := by ring
        _ = 0 := by rw [h12]; ring
    exact sq_eq_zero_iff.mp hsq
  simp only [dotProduct, Fin.sum_univ_two]
  calc
    (v 0 * a + v 1 * b) ^ 2 + (v 0 * c + v 1 * d) ^ 2
        = v 0 ^ 2 * (a ^ 2 + c ^ 2) + 2 * v 0 * v 1 * (a * b + c * d) +
            v 1 ^ 2 * (b ^ 2 + d ^ 2) := by ring
    _ = v 0 ^ 2 * (a ^ 2 + b ^ 2) + 2 * v 0 * v 1 * 0 + v 1 ^ 2 * (b ^ 2 + a ^ 2) := by
          rw [hc2, hd2, habcd]
    _ = v 0 * v 0 + v 1 * v 1 := by
          rw [h1]
          have hba : b ^ 2 + a ^ 2 = 1 := by linarith
          rw [hba]
          ring

end OrthonormalFrames

section ConformalPerturbation

private lemma conformal_neg {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (hon : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ < 0 := by
  unfold conformalSectionalCurv
  have hH1 : 0 < dotProduct e₁ (H.mulVec e₁) := hH e₁ (ne_zero_of_dotProduct_eq_one hon.1)
  have hH2 : 0 < dotProduct e₂ (H.mulVec e₂) := hH e₂ (ne_zero_of_dotProduct_eq_one hon.2.1)
  have hbess : 0 ≤ dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 := by
    have := bessel_pair grad e₁ e₂ hon
    linarith
  have hquad : 0 ≤ ε ^ 2 *
      (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) :=
    mul_nonneg (sq_nonneg ε) hbess
  have hinner :
      K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
        ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) < 0 := by
    nlinarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hinner

private lemma conformal_bound {n : ℕ} (K f ε c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (hon : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, c * dotProduct u u ≤ dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f) := by
  unfold conformalSectionalCurv
  have hH1 : c ≤ dotProduct e₁ (H.mulVec e₁) := by
    simpa [hon.1] using hH e₁
  have hH2 : c ≤ dotProduct e₂ (H.mulVec e₂) := by
    simpa [hon.2.1] using hH e₂
  have hbess : 0 ≤ dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 := by
    have := bessel_pair grad e₁ e₂ hon
    linarith
  have hquad : 0 ≤ ε ^ 2 *
      (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) :=
    mul_nonneg (sq_nonneg ε) hbess
  have hinner :
      K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
        ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) ≤
        -2 * c * ε := by
    nlinarith
  calc
    Real.exp (-2 * ε * f) *
        (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
          ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2))
        ≤ Real.exp (-2 * ε * f) * (-2 * c * ε) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.exp_pos _))
    _ = -2 * c * ε * Real.exp (-2 * ε * f) := by ring

private lemma conformal_dim2 (K f ε : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (grad e₁ e₂ : Fin 2 → ℝ) (hon : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv K f ε H grad e₁ e₂ =
      Real.exp (-2 * ε * f) *
        (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂))) := by
  unfold conformalSectionalCurv
  have hpar := parseval_fin2 grad e₁ e₂ hon
  have hzero : dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 = 0 := by
    linarith
  rw [hzero]
  ring

private lemma conformal_factor_tendsto (f : ℝ) :
    Filter.Tendsto (fun ε : ℝ => Real.exp (2 * ε * f)) (nhds 0) (nhds 1) := by
  have hcont : Continuous (fun ε : ℝ => Real.exp (2 * ε * f)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)
  simpa using hcont.tendsto 0

end ConformalPerturbation

section ExplicitWitnesses

private lemma monkeySaddle_nonpos (x y : ℝ) : monkeySaddleCurv x y ≤ 0 := by
  unfold monkeySaddleCurv
  have hnum : -36 * (x ^ 2 + y ^ 2) ≤ 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hden : 0 ≤ (1 + 9 * (x ^ 2 + y ^ 2) ^ 2) ^ 2 := sq_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg hnum hden

private lemma monkeySaddle_origin : monkeySaddleCurv 0 0 = 0 := by
  unfold monkeySaddleCurv
  norm_num

private lemma monkeySaddle_perturbed_neg (x y ε : ℝ) (e₁ e₂ : Fin 2 → ℝ)
    (hε : 0 < ε) (hon : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv (monkeySaddleCurv x y) (x ^ 2 + y ^ 2) ε
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![2 * x, 2 * y] e₁ e₂ < 0 := by
  apply conformal_neg _ _ _ _ _ _ _ (monkeySaddle_nonpos x y) hε hon
  intro u hu
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos two_pos (dotProduct_self_pos_of_ne_zero hu)

private lemma monkeySaddle_perturbed_origin (ε : ℝ) (e₁ e₂ : Fin 2 → ℝ)
    (hon : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv (monkeySaddleCurv 0 0) 0 ε
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![0, 0] e₁ e₂ = -4 * ε := by
  rw [conformal_dim2 _ _ _ _ _ _ _ hon, monkeySaddle_origin]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hon.1]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hon.2.1]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma euclidean3_perturbed (ε : ℝ) (x e₁ e₂ : Fin 3 → ℝ)
    (hε : 0 < ε) (hon : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
      -2 * ε * Real.exp (-ε * dotProduct x x) ∧
    conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ < 0 := by
  have hb := conformal_bound 0 (dotProduct x x / 2) ε 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂
    (le_refl 0) hε hon (fun u => by rw [Matrix.one_mulVec, one_mul])
  have hexp : -2 * ε * (dotProduct x x / 2) = -ε * dotProduct x x := by ring
  have hrhs : -2 * 1 * ε * Real.exp (-2 * ε * (dotProduct x x / 2)) =
      -2 * ε * Real.exp (-ε * dotProduct x x) := by
    rw [hexp]
    ring
  have hle : conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
      -2 * ε * Real.exp (-ε * dotProduct x x) := by
    rwa [hrhs] at hb
  have hneg : -2 * ε * Real.exp (-ε * dotProduct x x) < 0 := by
    have hpos : 0 < Real.exp (-ε * dotProduct x x) := Real.exp_pos _
    nlinarith
  exact ⟨hle, lt_of_le_of_lt hle hneg⟩

end ExplicitWitnesses

end OMA.P_mo_422990

theorem OMA.solution : type_of% @OMA.S_mo_422990.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun {_} => OMA.P_mo_422990.bessel_pair
  · exact OMA.P_mo_422990.parseval_fin2
  · exact fun {_} => OMA.P_mo_422990.conformal_neg
  · exact fun {_} => OMA.P_mo_422990.conformal_bound
  · exact OMA.P_mo_422990.conformal_dim2
  · exact OMA.P_mo_422990.conformal_factor_tendsto
  · exact ⟨OMA.P_mo_422990.monkeySaddle_nonpos,
           OMA.P_mo_422990.monkeySaddle_origin,
           OMA.P_mo_422990.monkeySaddle_perturbed_neg,
           OMA.P_mo_422990.monkeySaddle_perturbed_origin⟩
  · exact OMA.P_mo_422990.euclidean3_perturbed
