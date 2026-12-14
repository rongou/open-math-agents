import OMAStatements.S_mo_162130

namespace OMA.MO162130
open Matrix InnerProductGeometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pos_sqrt (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ S : Matrix ι ι ℝ, S.PosDef ∧ S * S = A := by
  open scoped MatrixOrder in
  exact ⟨CFC.sqrt A, Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt A (Matrix.isStrictlyPositive_iff_posDef.mpr hA)),
    by simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg⟩

lemma riccati (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ D : Matrix ι ι ℝ, D.PosDef ∧ D * A * D = B := by
  obtain ⟨S, hS, hSS⟩ := pos_sqrt A hA
  have hC : (S * B * S).PosDef := by
    simpa only [show star S = S from hS.isHermitian] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hS.isUnit).mpr hB
  obtain ⟨T, hT, hTT⟩ := pos_sqrt _ hC
  have hSI : (S⁻¹).PosDef := hS.inv
  refine ⟨S⁻¹ * T * S⁻¹, ?_, ?_⟩
  · simpa only [show star S⁻¹ = S⁻¹ from hSI.isHermitian] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hSI.isUnit).mpr hT
  have hl := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have hr := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  calc
    (S⁻¹ * T * S⁻¹) * A * (S⁻¹ * T * S⁻¹) =
        S⁻¹ * T * (S⁻¹ * S) * (S * S⁻¹) * T * S⁻¹ := by rw [← hSS]; noncomm_ring
    _ = S⁻¹ * (T * T) * S⁻¹ := by simp only [hl, hr, mul_one, mul_assoc]
    _ = (S⁻¹ * S) * B * (S * S⁻¹) := by rw [hTT]; noncomm_ring
    _ = B := by simp only [hl, hr, mul_one, one_mul]

lemma diagonalize [Nonempty ι] (D : Matrix ι ι ℝ) (hD : D.PosDef) :
    ∃ O ∈ specialOrthogonalGroup ι ℝ, ∃ d : ι → ℝ,
      (∀ i, 0 < d i) ∧ O * D = diagonal d * O := by
  let U := hD.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℝ := (U : Matrix ι ι ℝ).transpose
  let d := hD.isHermitian.eigenvalues
  have hstar : star (U : Matrix ι ι ℝ) = V := by
    ext i j
    simp only [Matrix.star_apply, star_trivial, transpose_apply, V]
  have hV : V * V.transpose = 1 := by
    have h := Unitary.coe_star_mul_self U
    rw [hstar] at h
    simpa only [V, transpose_transpose] using h
  have hVD : V * D = diagonal d * V := by
    have h' : D = (U : Matrix ι ι ℝ) * diagonal (RCLike.ofReal ∘ d) *
        star (U : Matrix ι ι ℝ) := by
      simpa only [Unitary.conjStarAlgAut_apply] using hD.isHermitian.spectral_theorem
    have h : D = (U : Matrix ι ι ℝ) * diagonal d * V := by
      simpa only [hstar, RCLike.ofReal_real_eq_id, Function.id_comp] using h'
    calc
      V * D = (V * V.transpose) * diagonal d * V := by
        rw [h, show V.transpose = (U : Matrix ι ι ℝ) by simp [V]]
        simp only [mul_assoc]
      _ = _ := by rw [hV, one_mul]
  have hdet : V.det * V.det = 1 := by
    simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det hV
  let i₀ : ι := Classical.choice inferInstance
  let s : ι → ℝ := fun i => if i = i₀ then V.det else 1
  have hs : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = i₀ <;> simp [s, hi, hdet]
  have hsdet : (diagonal s).det = V.det := by
    rw [det_diagonal]
    simp [s]
  have hc : diagonal s * diagonal d = diagonal d * diagonal s := by
    simp only [diagonal_mul_diagonal, mul_comm]
  refine ⟨diagonal s * V, ?_, d, hD.eigenvalues_pos, ?_⟩
  · apply mem_specialOrthogonalGroup_iff.mpr
    refine ⟨(mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
    · rw [transpose_mul, diagonal_transpose]
      calc
        _ = diagonal s * (V * V.transpose) * diagonal s := by noncomm_ring
        _ = 1 := by rw [hV, mul_one, hs]
    · rw [det_mul, hsdet, hdet]
  · rw [mul_assoc, hVD, ← mul_assoc, hc, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma gram_rotate (O : Matrix ι ι ℝ) (a : ι → E) :
    gram ℝ (fun i => ∑ k, O i k • a k) = O * gram ℝ a * O.transpose := by
  ext i j
  simp only [gram_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_apply, transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

lemma angle_of_gram (a b : ι → E) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (h : gram ℝ b = diagonal d * gram ℝ a * diagonal d) (i j : ι) :
    angle (a i) (a j) = angle (b i) (b j) := by
  have hi (k l : ι) : inner ℝ (b k) (b l) = inner ℝ (d k • a k) (d l • a l) := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => M k l) h
    simpa only [gram_apply, diagonal_mul, mul_diagonal, real_inner_smul_left,
      real_inner_smul_right, mul_left_comm, mul_assoc, mul_comm] using hh
  have hn (k : ι) : ‖b k‖ = ‖d k • a k‖ := by
    rw [norm_eq_sqrt_real_inner (b k), norm_eq_sqrt_real_inner (d k • a k), hi]
  calc
    angle (a i) (a j) = angle (d i • a i) (d j • a j) := by
      rw [angle_smul_left_of_pos _ _ (hd i), angle_smul_right_of_pos _ _ (hd j)]
    _ = angle (b i) (b j) := by
      unfold angle
      rw [hi, hn, hn]

lemma angle_rotation [Nonempty ι] (a b : ι → E)
    (ha : LinearIndependent ℝ a) (hb : LinearIndependent ℝ b) :
    ∃ O ∈ specialOrthogonalGroup ι ℝ, ∀ i j : ι,
      angle (∑ k, O i k • a k) (∑ k, O j k • a k) =
        angle (∑ k, O i k • b k) (∑ k, O j k • b k) := by
  obtain ⟨D, hD, hEq⟩ := riccati _ _ (posDef_gram_of_linearIndependent ha)
    (posDef_gram_of_linearIndependent hb)
  obtain ⟨O, hO, d, hd, hOd⟩ := diagonalize D hD
  have hdO : D * O.transpose = O.transpose * diagonal d := by
    have hh := congrArg Matrix.transpose hOd
    have ht : D.transpose = D := hD.isHermitian
    simpa only [transpose_mul, diagonal_transpose, ht] using hh
  let aO : ι → E := fun i => ∑ k, O i k • a k
  let bO : ι → E := fun i => ∑ k, O i k • b k
  have hg : gram ℝ bO = diagonal d * gram ℝ aO * diagonal d := by
    dsimp only [aO, bO]
    rw [gram_rotate, gram_rotate, ← hEq]
    calc
      _ = (O * D) * gram ℝ a * (D * O.transpose) := by simp only [mul_assoc]
      _ = _ := by rw [hOd, hdO]; simp only [mul_assoc]
  exact ⟨O, hO, angle_of_gram aO bO d hd hg⟩
end OMA.MO162130

open OMA.MO162130 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_162130.main := by
  intro n a b ha hb
  cases n with
  | zero => exact ⟨1, (specialOrthogonalGroup _ _).one_mem, fun i => i.elim0⟩
  | succ n => exact angle_rotation a b ha hb
