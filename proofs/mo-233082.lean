import OMAStatements.S_mo_233082
import Mathlib

open Matrix
open OMA.S_mo_233082

private lemma scalarBest {d : ℝ} (h : 0 < d) : 0 < best d ∧ best d + (best d)⁻¹ * d - 1 = max 0 (2 * Real.sqrt d - 1) := by
  unfold best
  split_ifs with hk
  · have hs := Real.sq_sqrt (show 0 ≤ 1 - 4*d by linarith)
    have hp : 0 < (1 + Real.sqrt (1-4*d))/2 := by positivity
    refine ⟨hp, ?_⟩
    rw [max_eq_left (by nlinarith [Real.sq_sqrt h.le, Real.sqrt_nonneg d] : 2 * Real.sqrt d - 1 ≤ 0)]
    field_simp
    nlinarith
  · have hp := Real.sqrt_pos.2 h
    refine ⟨hp, ?_⟩
    rw [max_eq_right (by nlinarith [Real.sq_sqrt h.le] : 0 ≤ 2 * Real.sqrt d - 1)]
    field_simp
    nlinarith [Real.sq_sqrt h.le]

private lemma specTest {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : M.IsHermitian) :
    M = (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal h.eigenvalues *
      (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
  exact h.spectral_theorem

private lemma diagBound {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hy : Y.PosDef) (d : ℝ) (hd : 0 < d) (i : Fin n) :
    2 * Real.sqrt d ≤ Y i i + Y⁻¹ i i * d := by
  let Z := Y - Real.sqrt d • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hz := hy.inv.posSemidef.conjTranspose_mul_mul_same Z
  have he := hz.diag_nonneg (i := i)
  have ht : Y.transpose = Y := by have h : Yᴴ = Y := hy.isHermitian; simpa using h
  have hdet : IsUnit Y.det := hy.isUnit.map Matrix.detMonoidHom
  dsimp [Z] at he
  simp [Matrix.sub_mul, Matrix.mul_sub, ht, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_assoc] at he
  nlinarith [congrArg (fun t : ℝ => t * Y⁻¹ i i) (Real.sq_sqrt hd.le)]

private lemma congrPD {n : ℕ} {X T : Matrix (Fin n) (Fin n) ℝ} (hx : X.PosDef) (ht : IsUnit T) : (T.transpose * X * T).PosDef := by
  have h := hx.conjTranspose_mul_mul_same (B := T) (Matrix.mulVec_injective_iff_isUnit.mpr ht)
  simpa using h

private lemma unitFacts {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * U = 1 ∧ (U : Matrix (Fin n) (Fin n) ℝ) * Uᴴ = 1 := by
  exact U.property

private lemma lossTransform {n : ℕ} {A C T X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = T * T.transpose) (hT : IsUnit T) :
    loss A X C T = (∑ i, ∑ j, ((T.transpose * X * T + (T.transpose * X * T)⁻¹ * (T.transpose * C * T) - 1) i j)^2) := by
  unfold loss
  have hd : IsUnit T.det := hT.map Matrix.detMonoidHom
  have hd' : IsUnit T.transpose.det := by simpa using hd
  have eqn : T⁻¹ * (A * X + X⁻¹ * C - 1) * T = T.transpose * X * T + (T.transpose * X * T)⁻¹ * (T.transpose * C * T) - 1 := by
    rw [hA]
    simp only [Matrix.mul_inv_rev, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, mul_one]
    simp only [← mul_assoc, nonsing_inv_mul _ hd, one_mul, nonsing_inv_mul _ hd']
    simp only [mul_assoc, mul_nonsing_inv _ hd, one_mul, mul_one, nonsing_inv_mul _ hd']
  rw [eqn]

private lemma ubasis {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℝ) : let U : Matrix (Fin n) (Fin n) ℝ := V; Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ IsUnit U := by
  let U : Matrix (Fin n) (Fin n) ℝ := V
  have h1 : Uᴴ * U = 1 := V.property.1
  have h2 : U * Uᴴ = 1 := V.property.2
  have h1' : Uᵀ * U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using h1
  have h2' : U * Uᵀ = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using h2
  exact ⟨h1', h2', ⟨⟨U,Uᵀ,h2',h1'⟩,rfl⟩⟩

private lemma factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef) : ∃ S : Matrix (Fin n) (Fin n) ℝ, IsUnit S ∧ A = S * S.transpose := by
  let U : Matrix (Fin n) (Fin n) ℝ := ha.isHermitian.eigenvectorUnitary
  let a := ha.isHermitian.eigenvalues
  let s := fun i => Real.sqrt (a i)
  have hU : IsUnit U := (ubasis ha.isHermitian.eigenvectorUnitary).2.2
  refine ⟨U * diagonal s, hU.mul ((PosDef.diagonal (fun i => Real.sqrt_pos.2 (ha.eigenvalues_pos i))).isUnit), ?_⟩
  have hs : diagonal s * diagonal s = diagonal a := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (ha.eigenvalues_pos i).le
  have hh : A = U * diagonal a * Uᴴ := ha.isHermitian.spectral_theorem
  rw [transpose_mul, diagonal_transpose, ← mul_assoc, mul_assoc U, hs]
  simpa using hh

private lemma basisChoice {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef) (hc : C.PosDef) : ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), IsUnit T ∧ A = T * Tᵀ ∧ Tᵀ * C * T = diagonal d ∧ ∀ i, 0 < d i := by
  obtain ⟨S, hS, he⟩ := factor ha
  let H := Sᵀ * C * S
  have hh : H.PosDef := congrPD hc hS
  let U : Matrix (Fin n) (Fin n) ℝ := hh.isHermitian.eigenvectorUnitary
  let d := hh.isHermitian.eigenvalues
  have hU : Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ IsUnit U := ubasis hh.isHermitian.eigenvectorUnitary
  refine ⟨S*U,d,hS.mul hU.2.2,?_,?_,hh.eigenvalues_pos⟩
  · rw [he, transpose_mul, ← mul_assoc, mul_assoc S U, hU.2.1, mul_one]
  · have hspec : H = U * diagonal d * Uᵀ := by
      have h : H = U * diagonal d * Uᴴ := hh.isHermitian.spectral_theorem
      simpa using h
    calc
      _ = Uᵀ * H * U := by simp [H,transpose_mul,mul_assoc]
      _ = _ := by rw [hspec, ← mul_assoc, ← mul_assoc, hU.1, one_mul, mul_assoc, hU.1, mul_one]

private lemma lowerBound {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hy : Y.PosDef) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ≤ ∑ i, ∑ j, ((Y + Y⁻¹ * diagonal d - 1) i j)^2 := by
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (Finset.single_le_sum (f := fun j => ((Y + Y⁻¹ * diagonal d - 1) i j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  simp only [Matrix.sub_apply, Matrix.add_apply, mul_diagonal, one_apply_eq]
  rcases le_total (2 * Real.sqrt (d i) - 1) 0 with h | h
  · simp [max_eq_left h, sq_nonneg]
  · rw [max_eq_right h]
    apply pow_le_pow_left₀ h _
    linarith [diagBound hy (d i) (hd i) i]

theorem OMA.solution : type_of% @OMA.S_mo_233082.main := by
  intro n A C ha hc
  obtain ⟨T,d,hT,hA,hC,hd⟩ := basisChoice ha hc
  refine ⟨T,d,hT,hA,hC,hd,?_⟩
  let b := best ∘ d
  let B := Tᵀ⁻¹ * diagonal b * T⁻¹
  have hb : ∀ i, 0 < b i := fun i => (scalarBest (hd i)).1
  have hdet : IsUnit T.det := hT.map Matrix.detMonoidHom
  have hdet' : IsUnit Tᵀ.det := by simpa using hdet
  have hTi : IsUnit T⁻¹ := by exact Matrix.isUnit_nonsing_inv_iff.mpr hT
  have hB : B.PosDef := by
    simpa [B, Matrix.transpose_nonsing_inv] using congrPD (PosDef.diagonal hb) hTi
  have hY : Tᵀ * B * T = diagonal b := by
    simp only [B, ←mul_assoc, mul_nonsing_inv _ hdet', one_mul]
    rw [mul_assoc, nonsing_inv_mul _ hdet, mul_one]
  have hi : (diagonal b)⁻¹ = diagonal (fun i => (b i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases he : i = j <;> simp [he, diagonal_apply, one_apply, (hb _).ne']
  have hval : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1))^2 := by
    rw [lossTransform hA hT, hY, hC, hi, diagonal_mul_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simpa [b, Function.comp_def] using congrArg (fun t : ℝ => t^2) (scalarBest (hd i)).2
    · intro j _ hji
      simp [diagonal_apply, one_apply, Ne.symm hji]
    · simp
  exact ⟨hB,hval,fun X hx => by rw [hval, lossTransform hA hT, hC]; exact lowerBound (congrPD hx hT) d hd⟩
