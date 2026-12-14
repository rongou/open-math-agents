import OMAStatements.S_mo_291279

open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise
open OMA.S_mo_291279

/- Crux: ∀ (m n : ℕ) (E : MetricConnection ℝ m n)
     (F : WardFrames E.complexifiedData n) (i z : Homogeneous),
     z ∈ F.domain i → ∀ v : Homogeneous,
       fderiv ℝ (fun w => (F.frame i w)ᵀ * F.frame i w) z (Complex.I • v) =
         Complex.I • fderiv ℝ (fun w => (F.frame i w)ᵀ * F.frame i w) z v. -/

private noncomputable def complexMatrixCLM {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℂ :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

private noncomputable def continuousBilinear {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] Z) : X →L[ℝ] Y →L[ℝ] Z :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap

private theorem complexMatrix_rank {m : ℕ} (P : Square ℝ m) :
    (complexMatrix P).rank = P.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, he⟩ := Matrix.exists_rank_normal_form P
  let d : Fin m → ℝ := (Sum.elim (fun _ => 1) (fun _ => 0)) ∘ e
  have hd : V * P * U = Matrix.diagonal d := by
    rw [he, ← Matrix.diagonal_one, ← Matrix.diagonal_zero,
      Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
  let f : Square ℝ m →+* Square ℂ m := Complex.ofRealHom.mapMatrix
  have hdC : f V * f P * f U = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [← map_mul, ← map_mul, hd]
    exact Matrix.diagonal_map Complex.ofReal_zero
  have rankD : (Matrix.diagonal (fun i => (d i : ℂ))).rank =
      (Matrix.diagonal d).rank := by
    rw [Matrix.rank_diagonal, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivProp (funext fun i => propext Complex.ofReal_ne_zero))
  have rank_mul {𝕜 : Type} [Field 𝕜] (V P U : Square 𝕜 m)
      (hV : IsUnit V) (hU : IsUnit U) : (V * P * U).rank = P.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV)]
  change (f P).rank = P.rank
  rw [← rank_mul (f V) (f P) (f U) (hV.map f) (hU.map f), hdC, rankD, ← hd,
    rank_mul V P U hV hU]

private theorem complexMatrix_mul {m : ℕ} (P Q : Square ℝ m) :
    complexMatrix (P * Q) = complexMatrix P * complexMatrix Q :=
  Complex.ofRealHom.mapMatrix.map_mul P Q

private theorem complexMatrix_conjTranspose {m : ℕ} (P : Square ℝ m) :
    (complexMatrix P)ᴴ = complexMatrix Pᵀ := by
  ext i j
  simp [complexMatrix, Matrix.conjTranspose_apply]

private theorem complexMatrix_transpose {m : ℕ} (P : Square ℝ m) :
    (complexMatrix P)ᵀ = complexMatrix Pᵀ := rfl

private theorem complexMatrix_potential {m n : ℕ}
    (E : MetricConnection ℝ m n) (x u : Ambient) :
    complexMatrix (E.potential x u) =
      ∑ i, u i • complexMatrix (E.connection x i) := by
  change complexMatrixCLM (∑ i, u i • E.connection x i) = _
  simp only [map_sum, map_smul]
  rfl

private noncomputable def complexConnection {m n : ℕ}
    (E : MetricConnection ℝ m n) : MetricConnection ℂ m n where
  P x := complexMatrix (E.P x)
  connection x i := complexMatrix (E.connection x i)
  smoothP := complexMatrixCLM.contDiff.comp E.smoothP
  smoothConnection := by
    apply contDiff_pi.mpr
    intro i
    exact complexMatrixCLM.contDiff.comp (contDiff_pi.mp E.smoothConnection i)
  projection x hx := by rw [← complexMatrix_mul, E.projection x hx]
  selfAdjoint x hx := by
    rw [complexMatrix_conjTranspose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      E.selfAdjoint x hx]
  rank x hx := (complexMatrix_rank _).trans (E.rank x hx)
  supported x hx u hu := by
    change _ * (∑ i, u i • complexMatrix (E.connection x i)) * _ = _
    rw [← complexMatrix_potential, ← complexMatrix_mul, ← complexMatrix_mul]
    exact congrArg complexMatrix (E.supported x hx u hu)
  skewAdjoint x hx u hu := by
    change (∑ i, u i • complexMatrix (E.connection x i))ᴴ = _
    have hsk : (E.potential x u)ᴴ = -E.potential x u := E.skewAdjoint x hx u hu
    rw [← complexMatrix_potential, complexMatrix_conjTranspose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hsk]
    exact complexMatrixCLM.map_neg _

private theorem complexConnection_data {m n : ℕ} (E : MetricConnection ℝ m n) :
    (complexConnection E).unitaryData = E.complexifiedData := by
  have hp : (complexConnection E).potential = fun x u => complexMatrix (E.potential x u) :=
    funext fun x => funext fun u => (complexMatrix_potential E x u).symm
  unfold MetricConnection.unitaryData MetricConnection.complexifiedData
  rw [hp]
  rfl

private theorem complexConnection_curvature {m n : ℕ} (E : MetricConnection ℝ m n)
    (x u v : Ambient) :
    curvature (complexConnection E) x u v = complexMatrix (curvature E x u v) := by
  have hP (w : Ambient) :
      fderiv ℝ (complexConnection E).P x w = complexMatrix (fderiv ℝ E.P x w) := by
    have h := (complexMatrixCLM.hasFDerivAt.comp x
      (E.smoothP.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (fun f : Ambient →L[ℝ] Square ℂ m => f w) h
  have hA (w : Ambient) (i : Fin 5) :
      fderiv ℝ (complexConnection E).connection x w i =
        complexMatrix (fderiv ℝ E.connection x w i) := by
    have h₁ := E.smoothConnection.differentiable (by simp) x
    have h₂ := (complexConnection E).smoothConnection.differentiable (by simp) x
    have hi := (contDiff_pi.mp E.smoothConnection i).differentiable (by simp) x
    have h := (complexMatrixCLM.hasFDerivAt.comp x hi.hasFDerivAt).fderiv
    have hh := congrArg (fun f : Ambient →L[ℝ] Square ℂ m => f w) h
    rw [fderiv_apply h₁] at hh
    change fderiv ℝ (fun y => (complexConnection E).connection y i) x w = _ at hh
    calc
      fderiv ℝ (complexConnection E).connection x w i =
          (fderiv ℝ (fun y => (complexConnection E).connection y i) x) w :=
        (congrArg (fun f : Ambient →L[ℝ] Square ℂ m => f w) (fderiv_apply h₂ i)).symm
      _ = _ := hh
  have hp (w : Ambient) : (complexConnection E).potential x w =
      complexMatrix (E.potential x w) := (complexMatrix_potential E x w).symm
  have hadd (P Q : Square ℝ m) :
      complexMatrix (P + Q) = complexMatrix P + complexMatrix Q :=
    complexMatrixCLM.map_add P Q
  have hsub (P Q : Square ℝ m) :
      complexMatrix (P - Q) = complexMatrix P - complexMatrix Q :=
    complexMatrixCLM.map_sub P Q
  have hsum (w t : Ambient) :
      complexMatrix (∑ i, t i • fderiv ℝ E.connection x w i) =
        ∑ i, t i • complexMatrix (fderiv ℝ E.connection x w i) := by
    change complexMatrixCLM (∑ i, t i • fderiv ℝ E.connection x w i) = _
    simp only [map_sum, map_smul]
    rfl
  unfold curvature
  dsimp only
  change complexMatrix (E.P x) * _ * complexMatrix (E.P x) +
      ((complexConnection E).potential x u * (complexConnection E).potential x v -
        (complexConnection E).potential x v * (complexConnection E).potential x u) = _
  simp only [hP, hA, hp, hadd, hsub, complexMatrix_mul, hsum]

private theorem complexConnection_asd {m n : ℕ} (E : MetricConnection ℝ m n)
    (h : AntiSelfDual E) : AntiSelfDual (complexConnection E) := by
  intro x hx e he
  obtain ⟨h₁, h₂, h₃⟩ := h x hx e he
  dsimp only at h₁ h₂ h₃ ⊢
  simp only [complexConnection_curvature]
  refine ⟨?_, congrArg complexMatrix h₂, ?_⟩
  · rw [h₁]
    exact complexMatrixCLM.map_neg _
  · rw [h₃]
    exact complexMatrixCLM.map_neg _

private theorem twistor_on_sphere {z : Homogeneous} (hz : z ∈ punctured) :
    twistor z ∈ sphere := by
  let a := Complex.normSq (z 0) + Complex.normSq (z 1)
  let b := Complex.normSq (z 2) + Complex.normSq (z 3)
  let u := z 2 * star (z 0) + star (z 3) * z 1
  let v := z 3 * star (z 0) - star (z 2) * z 1
  have hnorm : a + b ≠ 0 := by
    intro h
    apply hz
    funext i
    have hn (j : Fin 4) := Complex.normSq_nonneg (z j)
    have h' : Complex.normSq (z 0) + Complex.normSq (z 1) +
        (Complex.normSq (z 2) + Complex.normSq (z 3)) = 0 := h
    fin_cases i <;> apply Complex.normSq_eq_zero.mp <;>
      first
      | change Complex.normSq (z 0) = 0; linarith only [h', hn 0, hn 1, hn 2, hn 3]
      | change Complex.normSq (z 1) = 0; linarith only [h', hn 0, hn 1, hn 2, hn 3]
      | change Complex.normSq (z 2) = 0; linarith only [h', hn 0, hn 1, hn 2, hn 3]
      | change Complex.normSq (z 3) = 0; linarith only [h', hn 0, hn 1, hn 2, hn 3]
  have huv : Complex.normSq u + Complex.normSq v = a * b := by
    dsimp only [u, v, a, b]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  change (∑ i, twistor z i * twistor z i) = 1
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (a - b) / (a + b) * ((a - b) / (a + b)) +
      (2 * u.re / (a + b) * (2 * u.re / (a + b)) +
      (2 * u.im / (a + b) * (2 * u.im / (a + b)) +
      (2 * v.re / (a + b) * (2 * v.re / (a + b)) +
      2 * v.im / (a + b) * (2 * v.im / (a + b))))) = 1
  field_simp
  rw [Complex.normSq_apply, Complex.normSq_apply] at huv
  nlinarith only [huv]

private theorem twistor_tangent {z : Homogeneous} (hz : z ∈ punctured)
    (v : Homogeneous) : dot (twistor z) (fderiv ℝ twistor z v) = 0 := by
  by_cases h : DifferentiableAt ℝ twistor z
  · let L : Ambient →L[ℝ] Ambient →L[ℝ] ℝ :=
      continuousBilinear (dotProductBilin ℝ ℝ)
    have hD := ((L.hasFDerivAt.comp z h.hasFDerivAt).clm_apply h.hasFDerivAt)
    have hnear : ∀ᶠ w in nhds z, w ∈ punctured := by
      apply IsOpen.eventually_mem _ hz
      exact isOpen_ne
    have hconst : (fun w => dot (twistor w) (twistor w)) =ᶠ[nhds z] fun _ => 1 :=
      hnear.mono fun _ hw => twistor_on_sphere hw
    have hzero : fderiv ℝ (fun w => dot (twistor w) (twistor w)) z = 0 :=
      (hconst.fderiv_eq).trans (fderiv_const_apply (1 : ℝ))
    have he := hD.fderiv
    change fderiv ℝ (fun w => dot (twistor w) (twistor w)) z = _ at he
    rw [hzero] at he
    have he' := congrArg (fun f : Homogeneous →L[ℝ] ℝ => f v) he
    change 0 = dot (twistor z) (fderiv ℝ twistor z v) +
      dot (fderiv ℝ twistor z v) (twistor z) at he'
    have hcomm : dot (fderiv ℝ twistor z v) (twistor z) =
        dot (twistor z) (fderiv ℝ twistor z v) := by simp only [dot, mul_comm]
    rw [hcomm] at he'
    linarith
  · rw [fderiv_zero_of_not_differentiableAt h]
    simp [dot]

private theorem projection_symmetric {m n : ℕ} (E : MetricConnection ℝ m n)
    {x : Ambient} (hx : x ∈ sphere) :
    (E.complexifiedData.P x)ᵀ = E.complexifiedData.P x := by
  change (complexMatrix (E.P x))ᵀ = complexMatrix (E.P x)
  rw [complexMatrix_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    E.selfAdjoint x hx]

private theorem gram_hasFDerivAt {m n : ℕ} {B : Homogeneous → Frame m n} {z : Homogeneous}
    (h : DifferentiableAt ℝ B z) :
    ∃ L : Homogeneous →L[ℝ] Square ℂ n,
      HasFDerivAt (fun w => (B w)ᵀ * B w) L z ∧
      ∀ v, L v = (fderiv ℝ B z v)ᵀ * B z + (B z)ᵀ * fderiv ℝ B z v := by
  let T : Frame m n →L[ℝ] Frame n m :=
    (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℂ).toLinearMap.toContinuousLinearMap
  let M₀ : Frame n m →L[ℝ] Frame m n →L[ℝ] Square ℂ n :=
    continuousBilinear (mulLinearMap ℝ)
  let M : Frame m n →L[ℝ] Frame m n →L[ℝ] Square ℂ n := M₀.comp T
  refine ⟨_, M.hasFDerivAt_of_bilinear h.hasFDerivAt h.hasFDerivAt, fun v => ?_⟩
  change (B z)ᵀ * fderiv ℝ B z v + (fderiv ℝ B z v)ᵀ * B z = _
  exact add_comm _ _

private theorem gram_crux {m n : ℕ} (E : MetricConnection ℝ m n)
    (F : WardFrames E.complexifiedData n) (i z : Homogeneous)
    (hz : z ∈ F.domain i) (v : Homogeneous) :
    fderiv ℝ (fun w => (F.frame i w)ᵀ * F.frame i w) z (Complex.I • v) =
      Complex.I • fderiv ℝ (fun w => (F.frame i w)ᵀ * F.frame i w) z v := by
  let B := F.frame i z
  let P := E.complexifiedData.P (twistor z)
  let A (w : Homogeneous) := E.complexifiedData.A (twistor z) (fderiv ℝ twistor z w)
  let D (w : Homogeneous) := fderiv ℝ (F.frame i) z w
  let K (w : Homogeneous) := frameDerivative E.complexifiedData (F.frame i) z w
  have hK (w : Homogeneous) : K w = P * D w + A w * B := rfl
  have hz' := F.inPunctured i hz
  have hx := twistor_on_sphere hz'
  have hP : Pᵀ = P := projection_symmetric E hx
  have hPB : P * B = B := F.inBundle i z hz
  have hBt : Bᵀ * P = Bᵀ := by
    simpa only [Matrix.transpose_mul, hP] using congrArg Matrix.transpose hPB
  have hA (w : Homogeneous) : (A w)ᵀ = -A w := by
    change (complexMatrix (E.potential (twistor z) (fderiv ℝ twistor z w)))ᵀ = _
    have hsk : (E.potential (twistor z) (fderiv ℝ twistor z w))ᴴ =
        -E.potential (twistor z) (fderiv ℝ twistor z w) :=
      E.skewAdjoint _ hx _ (twistor_tangent hz' w)
    rw [complexMatrix_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, hsk]
    exact complexMatrixCLM.map_neg _
  have hG (w : Homogeneous) :
      (D w)ᵀ * B + Bᵀ * D w = (K w)ᵀ * B + Bᵀ * K w := by
    have hleft : (P * D w)ᵀ * B = (D w)ᵀ * B := by
      rw [Matrix.transpose_mul, hP, Matrix.mul_assoc, hPB]
    have hright : Bᵀ * (P * D w) = Bᵀ * D w := by
      rw [← Matrix.mul_assoc, hBt]
    rw [hK, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hleft, hright,
      Matrix.transpose_mul, hA]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hs := ((F.smoothFrame i).contDiffAt ((F.isOpen i).mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨L, hL, hL_apply⟩ := gram_hasFDerivAt hs
  have hchern : K (Complex.I • v) = Complex.I • K v := F.chern i z hz v
  rw [hL.fderiv, hL_apply, hL_apply]
  change (D (Complex.I • v))ᵀ * B + Bᵀ * D (Complex.I • v) =
    Complex.I • ((D v)ᵀ * B + Bᵀ * D v)
  rw [hG, hG, hchern, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

private theorem gram_holomorphic {m n : ℕ} (E : MetricConnection ℝ m n)
    (F : WardFrames E.complexifiedData n) (i : Homogeneous) :
    DifferentiableOn ℂ (fun z => (F.frame i z)ᵀ * F.frame i z) (F.domain i) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hs := ((F.smoothFrame i).contDiffAt ((F.isOpen i).mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨L, hL, _⟩ := gram_hasFDerivAt hs
  have hI (v : Homogeneous) : L (Complex.I • v) = Complex.I • L v := by
    rw [← hL.fderiv]
    exact gram_crux E F i z hz v
  have hsplit (c : ℂ) : (c.re : ℂ) + c.im • Complex.I = c := by
    simpa [Complex.real_smul] using Complex.re_add_im c
  let LC : Homogeneous →L[ℂ] Square ℂ n :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := by
        intro c v
        change L (c • v) = c • L v
        have split (W : Type) [AddCommGroup W] [Module ℂ W] [Module ℝ W]
            [IsScalarTower ℝ ℂ W] (w : W) :
            c • w = c.re • w + c.im • (Complex.I • w) := by
          have hcast : (c.re : ℂ) • w = c.re • w :=
            IsScalarTower.algebraMap_smul ℂ c.re w
          calc
            c • w = ((c.re : ℂ) + c.im • Complex.I) • w :=
              congrArg (fun a : ℂ => a • w) (hsplit c).symm
            _ = _ := by rw [add_smul, hcast, smul_assoc]
        calc
          L (c • v) = L (c.re • v + c.im • (Complex.I • v)) :=
            congrArg L (split Homogeneous v)
          _ = c.re • L v + c.im • (Complex.I • L v) := by
            rw [map_add, map_smul, map_smul, hI]
          _ = c • L v := (split (Square ℂ n) (L v)).symm
      cont := L.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := LC) hL rfl).differentiableAt

private theorem gram_det_ne_zero {m n : ℕ} {P : Square ℂ m} {B : Frame m n}
    (hP : Pᵀ = P) (hPB : P * B = B) (hPr : P.rank = n) (hBr : B.rank = n) :
    (Bᵀ * B).det ≠ 0 := by
  have hBt : Bᵀ * P = Bᵀ := by
    simpa only [Matrix.transpose_mul, hP] using congrArg Matrix.transpose hPB
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.range P.mulVecLin := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨B *ᵥ y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPB]; rfl⟩
  have hrange : LinearMap.range B.mulVecLin = LinearMap.range P.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hle (by change P.rank ≤ B.rank; rw [hPr, hBr])
  have hR : LinearMap.range (Bᵀ * B).mulVecLin = LinearMap.range Bᵀ.mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hrange, ← LinearMap.range_comp,
      ← Matrix.mulVecLin_mul, hBt]
  have htop : LinearMap.range (Bᵀ * B).mulVecLin = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_le le_top ?_
    rw [hR]
    change Module.finrank ℂ (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ Bᵀ.rank
    rw [Matrix.rank_transpose, hBr, finrank_top, Module.finrank_pi, Fintype.card_fin]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp htop)))

theorem OMA.solution : type_of% @OMA.S_mo_291279.main := by
  intro H m n E hE
  obtain ⟨F⟩ := H m n (complexConnection E) (complexConnection_asd E hE)
  rw [complexConnection_data] at F
  refine ⟨F, fun i => ⟨gram_holomorphic E F i, ?_⟩⟩
  intro z hz
  have hx := twistor_on_sphere (F.inPunctured i hz)
  exact gram_det_ne_zero (projection_symmetric E hx) (F.inBundle i z hz)
    ((complexMatrix_rank _).trans (E.rank _ hx)) (F.independent i z hz)
