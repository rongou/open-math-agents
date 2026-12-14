import OMAStatements.S_mo_116019

open Matrix
open scoped Matrix.Norms.L2Operator
namespace OMA.S_mo_116019

lemma vecSq {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, x.ofLp i ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

lemma opBound {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : κ → ℝ, ∑ i, (A *ᵥ x) i ^ 2 ≤ c ^ 2 * ∑ j, x j ^ 2) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  change ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ x.ofLp)‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, vecSq, vecSq]
  exact h x.ofLp

lemma vecBound {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    ∑ i, (A *ᵥ x) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, x j ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have h' := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [mul_pow, vecSq, vecSq] at h'
  exact h'

lemma singleSq {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    (∑ i : ι, ((Pi.single j 1 : ι → ℝ) i) ^ 2) = (1 : ℝ) := by
  simp [Pi.single_apply]

lemma byCol {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (j : κ) (c : ℝ) (hc : 0 ≤ c)
    (h : c ^ 2 ≤ ∑ i, A i j ^ 2) : c ≤ ‖A‖ := by
  have hx := vecBound A (Pi.single j 1)
  rw [Matrix.mulVec_single_one, singleSq, mul_one] at hx
  exact (sq_le_sq₀ hc (norm_nonneg _)).mp (h.trans hx)

lemma transNorm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa using l2_opNorm_conjTranspose A

lemma eyeNorm {ι : Type} [Fintype ι] [DecidableEq ι] : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  apply opBound _ _ zero_le_one
  simp

lemma orthoNorm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (h : Aᵀ * A = 1) : ‖A‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self A
  rw [conjTranspose_eq_transpose_of_trivial, h] at he
  have hh : ‖A‖ * ‖A‖ ≤ 1 := he ▸ eyeNorm
  nlinarith [norm_nonneg A]

lemma blockNorm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (c : ℝ) (h₁ : 1 ≤ c) (hA : ‖A‖ ≤ c) :
    ‖fromBlocks A 0 0 (1 : Matrix κ κ ℝ)‖ ≤ c := by
  have hc : 0 ≤ c := zero_le_one.trans h₁
  apply opBound _ _ hc
  intro x
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, one_mulVec,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have h := (vecBound A (x ∘ Sum.inl)).trans
    (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hc).mpr hA) (by positivity))
  have hh : (∑ j : κ, x (Sum.inr j) ^ 2) ≤ c ^ 2 * ∑ j : κ, x (Sum.inr j) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right ((sq_le_sq₀ zero_le_one hc).mpr h₁)
      (show 0 ≤ ∑ j : κ, x (Sum.inr j) ^ 2 by positivity)
  rw [mul_add]
  exact add_le_add h hh

lemma oneColumn {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (j : ι)
    (h : ∑ i, A i j ^ 2 = 1) (hu : IsUnit A.det) : 1 ≤ ‖A‖ ∧ 1 ≤ ‖A⁻¹‖ := by
  refine ⟨byCol A j 1 zero_le_one (by simp [h]), ?_⟩
  have hc : (∑ i, (A.col j i) ^ 2) = 1 := h
  have hy := vecBound A⁻¹ (A *ᵥ Pi.single j 1)
  rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, singleSq, Matrix.mulVec_single_one,
    hc, mul_one] at hy
  exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by simpa using hy)

lemma upper (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ)
    (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hm : 0 < m) (h : Setup A₀ A₁ Q R) :
    IsUnit (fromCols Q A₁).det ∧ cond (fromCols Q A₁) ≤ cond (fromCols A₀ A₁) ^ 2 := by
  classical
  obtain ⟨hu, hQ, _, hR, hdet⟩ := h
  let A := fromCols A₀ A₁
  let B := fromCols Q A₁
  let D := fromBlocks R 0 0 (1 : Matrix (Fin k) (Fin k) ℝ)
  let E : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ := fromRows 1 0
  have hD : B * D = A := by simp [A, B, D, fromCols_mul_fromBlocks, ← hR]
  have hprod : IsUnit (B.det * D.det) := by rwa [← det_mul, hD]
  have hB := isUnit_of_mul_isUnit_left hprod
  have hDt := isUnit_of_mul_isUnit_right hprod
  have hRd : IsUnit R.det := by simpa [D, det_fromBlocks_zero₂₁] using hDt
  have hAcol : A * E = A₀ := by simp [A, E, fromCols_mul_fromRows]
  have hEt : Eᵀ = fromCols (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin k) ℝ) := by
    ext i (j | j) <;> simp [E, Matrix.one_apply, eq_comm]
  have hE : Eᵀ * E = 1 := by simp [hEt, E, fromCols_mul_fromRows]
  have hEn := orthoNorm E hE
  have hQn := orthoNorm Q hQ
  have hR₁ : R = Qᵀ * (A * E) := by rw [hAcol, hR, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hR₂ : R⁻¹ = Eᵀ * (A⁻¹ * Q) := by
    have hh : A * (E * R⁻¹) = Q := by
      rw [← Matrix.mul_assoc, hAcol, hR, Matrix.mul_assoc, mul_nonsing_inv _ hRd, Matrix.mul_one]
    rw [← hh, ← Matrix.mul_assoc A⁻¹ A, nonsing_inv_mul _ hdet, Matrix.one_mul,
      ← Matrix.mul_assoc, hE, Matrix.one_mul]
  have hn {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
      [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
      (U : Matrix κ ι ℝ) (V : Matrix κ τ ℝ) (W : Matrix τ ι ℝ)
      (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 1) : ‖Uᵀ * (V * W)‖ ≤ ‖V‖ := by
    calc
      _ ≤ ‖Uᵀ‖ * ‖V * W‖ := l2_opNorm_mul _ _
      _ ≤ 1 * (‖V‖ * 1) := by
        rw [transNorm]
        exact mul_le_mul hU ((l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left hW (norm_nonneg _))) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  have hRn : ‖R‖ ≤ ‖A‖ := by
    rw [hR₁]
    exact hn Q A E hQn hEn
  have hRin : ‖R⁻¹‖ ≤ ‖A⁻¹‖ := by
    rw [hR₂]
    exact hn E A⁻¹ Q hEn hQn
  have hones := oneColumn A (Sum.inl ⟨0, hm⟩) (hu _) hdet
  have hDn : ‖D‖ ≤ ‖A‖ := blockNorm R _ hones.1 hRn
  have hDi : D⁻¹ = fromBlocks R⁻¹ 0 0 (1 : Matrix (Fin k) (Fin k) ℝ) := by
    apply inv_eq_right_inv
    simp [D, fromBlocks_multiply, mul_nonsing_inv _ hRd, fromBlocks_one]
  have hDin : ‖D⁻¹‖ ≤ ‖A⁻¹‖ := by rw [hDi]; exact blockNorm _ _ hones.2 hRin
  have hb : B = A * D⁻¹ := by rw [← hD, Matrix.mul_assoc, mul_nonsing_inv _ hDt, mul_one]
  have hbi : B⁻¹ = D * A⁻¹ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc, hD, mul_nonsing_inv _ hdet]
  refine ⟨hB, ?_⟩
  change ‖B‖ * ‖B⁻¹‖ ≤ (‖A‖ * ‖A⁻¹‖) ^ 2
  have hbn : ‖B‖ ≤ ‖A‖ * ‖A⁻¹‖ := hb ▸ (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hDin (norm_nonneg _))
  have hbin : ‖B⁻¹‖ ≤ ‖A‖ * ‖A⁻¹‖ := hbi ▸ (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hDn (norm_nonneg _))
  rw [pow_two]
  exact mul_le_mul hbn hbin (norm_nonneg _) (by positivity)

lemma byEntries {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : (∑ i, ∑ j, A i j ^ 2) ≤ c ^ 2) : ‖A‖ ≤ c := by
  apply opBound A c hc
  intro x
  calc
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

abbrev I3 := Fin 2 ⊕ Fin 1

noncomputable def exA₀ : Matrix I3 (Fin 2) ℝ := fromRows !![4/5, 4/5; 3/5, -3/5] 0
def exA₁ : Matrix I3 (Fin 1) ℝ := fromRows !![10; 0] !![1]
noncomputable def exQ : Matrix I3 (Fin 2) ℝ := fromRows !![4/5, 3/5; 3/5, -4/5] 0
noncomputable def exR : Matrix (Fin 2) (Fin 2) ℝ := !![1, 7/25; 0, 24/25]
noncomputable abbrev exA := fromCols exA₀ exA₁
noncomputable abbrev exB := fromCols exQ exA₁
noncomputable def exAI : Matrix I3 I3 ℝ := fromBlocks !![5/8, 5/6; 5/8, -5/6] !![-25/4; -25/4] 0 !![1]
noncomputable def exBI : Matrix I3 I3 ℝ := fromBlocks !![4/5, 3/5; 3/5, -4/5] !![-8; -6] 0 !![1]

lemma exAInv : exA * exAI = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [exA₀, exA₁, exAI, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.one_apply] <;> simp

lemma exBInv : exB * exBI = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [exQ, exA₁, exBI, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.one_apply] <;> simp

lemma exSetup : Setup exA₀ exA₁ exQ exR := by
  refine ⟨?_, ?_, ?_, ?_, isUnit_iff_ne_zero.mpr (det_ne_zero_of_right_inverse exAInv)⟩
  · intro j
    fin_cases j <;> norm_num [exA₀, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exQ, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.one_apply]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    norm_num [exR]
  · ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      norm_num [exA₀, exQ, exR, Matrix.mul_apply, Fin.sum_univ_two]

lemma exIncrease : cond exA < cond exB := by
  unfold cond
  rw [inv_eq_right_inv exAInv, inv_eq_right_inv exBInv]
  have ha : ‖exA‖ ≤ 21/2 := by
    apply byEntries _ _ (by norm_num)
    norm_num [exA₀, exA₁, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hai : ‖exAI‖ ≤ 19/2 := by
    apply byEntries _ _ (by norm_num)
    norm_num [exAI, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hb : 10 ≤ ‖exB‖ := by
    apply byCol _ (Sum.inr 0) _ (by norm_num)
    norm_num [exA₁, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  have hbi : 10 ≤ ‖exBI‖ := by
    apply byCol _ (Sum.inr 0) _ (by norm_num)
    norm_num [exBI, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  calc
    _ ≤ (21/2 : ℝ) * (19/2) := mul_le_mul ha hai (norm_nonneg _) (by norm_num)
    _ < (10 : ℝ) * 10 := by norm_num
    _ ≤ _ := mul_le_mul hb hbi (by norm_num) (norm_nonneg _)

end OMA.S_mo_116019

open OMA.S_mo_116019

theorem OMA.solution : type_of% @OMA.S_mo_116019.main := by
  exact ⟨⟨exA₀, exA₁, exQ, exR, exSetup, exIncrease⟩, upper⟩