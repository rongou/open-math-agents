import OMAStatements.S_mo_244039
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_244039 Matrix

section X186w2
variable {K : Type} [CommRing K] {m n : ℕ}

lemma x2_left (A : Matrix (Fin m) (Fin m) K) (X : Matrix (Fin m) (Fin n) K) :
    leftOp A X = A * X := by
  funext i j; simp [leftOp, Matrix.mul_apply]

lemma x2_right (B : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin m) (Fin n) K) :
    rightOp B X = X * Bᵀ := by
  funext i j; simp [rightOp, Matrix.mul_apply, mul_comm]

lemma x2_pd (D₁ γ₁ : Matrix (Fin m) (Fin m) K) (D₂ : Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin m) (Fin n) K) :
    prodDirac D₁ γ₁ D₂ X = D₁ * X + γ₁ * (X * D₂ᵀ) := by
  funext i j; simp only [prodDirac, x2_left, x2_right]; rfl

lemma x2_ip (X Y : Matrix (Fin m) (Fin n) K) : innerProd X Y = Matrix.trace (X * Yᵀ) := by
  simp [innerProd, Matrix.trace, Matrix.mul_apply]

lemma x2_gg (γ₁ : Matrix (Fin m) (Fin m) K)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0) :
    γ₁ * γ₁ = 1 := by
  ext i k; rw [Matrix.mul_apply, hγ₁inv, Matrix.one_apply]

lemma x2_anti (D₁ γ₁ : Matrix (Fin m) (Fin m) K)
    (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0) :
    γ₁ * D₁ = -(D₁ * γ₁) := by
  ext i k; have := hanti i k; simp only [Matrix.neg_apply, Matrix.mul_apply]
  linear_combination this

lemma x2_symm {p : ℕ} (A : Matrix (Fin p) (Fin p) K) (h : ∀ i k, A i k = A k i) : Aᵀ = A := by
  ext i k; simp [h]


lemma x2_sq (D₁ γ₁ : Matrix (Fin m) (Fin m) K) (D₂ : Matrix (Fin n) (Fin n) K)
    (hgg : γ₁ * γ₁ = 1) (han : γ₁ * D₁ = -(D₁ * γ₁)) (X : Matrix (Fin m) (Fin n) K) :
    prodDirac D₁ γ₁ D₂ (prodDirac D₁ γ₁ D₂ X) =
      fun i j => leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j := by
  have key : D₁ * (D₁ * X + γ₁ * (X * D₂ᵀ)) + γ₁ * ((D₁ * X + γ₁ * (X * D₂ᵀ)) * D₂ᵀ)
      = D₁ * (D₁ * X) + X * D₂ᵀ * D₂ᵀ := by
    have e1 : γ₁ * (D₁ * X * D₂ᵀ) = -(D₁ * (γ₁ * (X * D₂ᵀ))) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, han, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have e2 : γ₁ * (γ₁ * (X * D₂ᵀ) * D₂ᵀ) = X * D₂ᵀ * D₂ᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, hgg, Matrix.one_mul, Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, e1, e2]; abel
  rw [x2_pd, x2_pd, key]
  funext i j; simp only [x2_left, x2_right]; rfl

lemma x2_cross (D₁ γ₁ N : Matrix (Fin m) (Fin m) K) (han : γ₁ * D₁ = -(D₁ * γ₁))
    (hD₁ : D₁ᵀ = D₁) (hγ : γ₁ᵀ = γ₁) (hNt : Nᵀ = N) :
    trace (γ₁ * D₁ * N) = -trace (γ₁ * D₁ * N) := by
  conv_lhs => rw [← trace_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hNt, hD₁, hγ, trace_mul_comm, han,
    Matrix.neg_mul, trace_neg, neg_neg]

lemma x2_norm (D₁ γ₁ : Matrix (Fin m) (Fin m) K) (D₂ : Matrix (Fin n) (Fin n) K)
    (hgg : γ₁ * γ₁ = 1) (han : γ₁ * D₁ = -(D₁ * γ₁)) (hD₁ : D₁ᵀ = D₁) (hD₂ : D₂ᵀ = D₂)
    (hγ : γ₁ᵀ = γ₁) (X : Matrix (Fin m) (Fin n) K) :
    innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
      innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X) := by
  rw [x2_pd, x2_left, x2_right, x2_ip, x2_ip, x2_ip]
  set A := D₁ * X
  set C := X * D₂ᵀ
  have hBB : trace ((γ₁ * C) * (γ₁ * C)ᵀ) = trace (C * Cᵀ) := by
    rw [Matrix.transpose_mul, hγ, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc, hgg, Matrix.mul_one]
  have hBA : trace ((γ₁ * C) * Aᵀ) = trace (A * (γ₁ * C)ᵀ) := by
    rw [← trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAB : trace (A * (γ₁ * C)ᵀ) = -trace (A * (γ₁ * C)ᵀ) := by
    set N := X * D₂ * Xᵀ with hN
    have hNt : Nᵀ = N := by
      rw [hN, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD₂,
        Matrix.mul_assoc]
    have h1 : trace (A * (γ₁ * C)ᵀ) = trace (γ₁ * D₁ * N) := by
      simp only [A, C, N, Matrix.transpose_mul, hγ, hD₂, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm γ₁]
      simp only [Matrix.mul_assoc]
    have h2 : trace (γ₁ * D₁ * N) = -trace (γ₁ * D₁ * N) := by
      clear_value N
      exact x2_cross D₁ γ₁ N han hD₁ hγ hNt
    rw [h1]; exact h2
  rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
    trace_add, hBB, hBA]
  linear_combination hAB


lemma x2_tbm {r₁ r₂ : ℕ} (u : Matrix (Fin r₁) (Fin m) K) (v : Matrix (Fin r₂) (Fin n) K)
    (C : Matrix (Fin r₁) (Fin r₂) K) : tensorBasisMap u v C = uᵀ * C * v := by
  funext i j
  simp only [tensorBasisMap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

lemma x2_kerU {p r : ℕ} (D : Matrix (Fin p) (Fin p) K) (u : Matrix (Fin r) (Fin p) K)
    (hu_ker : ∀ a, applyMat D (u a) = 0) : D * uᵀ = 0 := by
  ext i a; have := congrFun (hu_ker a) i
  simpa [applyMat, Matrix.mul_apply] using this

lemma x2_indU {p r q : ℕ} (u : Matrix (Fin r) (Fin p) K)
    (hu_indep : ∀ c : Fin r → K, (∀ i, (∑ a : Fin r, c a * u a i) = 0) → c = 0)
    (W : Matrix (Fin r) (Fin q) K) (h : uᵀ * W = 0) : W = 0 := by
  funext a j
  have := hu_indep (fun a => W a j) (fun i => by
    have := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, mul_comm] using this)
  exact congrFun this a

lemma x2_indV {p r q : ℕ} (v : Matrix (Fin r) (Fin p) K)
    (hv_indep : ∀ d : Fin r → K, (∀ j, (∑ b : Fin r, d b * v b j) = 0) → d = 0)
    (W : Matrix (Fin q) (Fin r) K) (h : W * v = 0) : W = 0 := by
  funext i b
  have := hv_indep (fun b => W i b) (fun j => by
    have := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply] using this)
  exact congrFun this b

section ord
variable [LinearOrder K] [IsStrictOrderedRing K]

lemma x2_ip_nonneg (Y : Matrix (Fin m) (Fin n) K) : 0 ≤ innerProd Y Y :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma x2_ip_zero (Y : Matrix (Fin m) (Fin n) K) (h : innerProd Y Y = 0) : Y = 0 := by
  unfold innerProd at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (Y i j))).mp h
  funext i j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (Y i j))).mp
    (h' i (Finset.mem_univ _))
  exact mul_self_eq_zero.mp (this j (Finset.mem_univ _))

lemma x2_ker (D₁ γ₁ : Matrix (Fin m) (Fin m) K) (D₂ : Matrix (Fin n) (Fin n) K)
    (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
    (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
    (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
    (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0)
    (X : Matrix (Fin m) (Fin n) K) :
    prodDirac D₁ γ₁ D₂ X = 0 ↔ leftOp D₁ X = 0 ∧ rightOp D₂ X = 0 := by
  constructor
  · intro h
    have hn := x2_norm D₁ γ₁ D₂ (x2_gg γ₁ hγ₁inv) (x2_anti D₁ γ₁ hanti) (x2_symm D₁ hD₁sym)
      (x2_symm D₂ hD₂sym) (x2_symm γ₁ hγ₁sym) X
    have h0 : innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) = 0 := by
      rw [h]; simp [innerProd]
    rw [h0, eq_comm, add_eq_zero_iff_of_nonneg (x2_ip_nonneg _) (x2_ip_nonneg _)] at hn
    exact ⟨x2_ip_zero _ hn.1, x2_ip_zero _ hn.2⟩
  · rintro ⟨h1, h2⟩
    rw [x2_left] at h1; rw [x2_right] at h2
    have h1' : D₁ * X = (0 : Matrix (Fin m) (Fin n) K) := h1
    have h2' : X * D₂ᵀ = (0 : Matrix (Fin m) (Fin n) K) := h2
    rw [x2_pd]; show D₁ * X + γ₁ * (X * D₂ᵀ) = (0 : Matrix (Fin m) (Fin n) K)
    rw [h1', h2', Matrix.mul_zero, add_zero]

lemma x2_iso {r₁ r₂ : ℕ} (D₁ γ₁ : Matrix (Fin m) (Fin m) K) (D₂ : Matrix (Fin n) (Fin n) K)
    (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
    (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
    (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
    (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0)
    (u : Matrix (Fin r₁) (Fin m) K) (v : Matrix (Fin r₂) (Fin n) K)
    (hu_ker : ∀ a, applyMat D₁ (u a) = 0)
    (hu_indep : ∀ c : Fin r₁ → K, (∀ i, (∑ a : Fin r₁, c a * u a i) = 0) → c = 0)
    (hu_span : ∀ w : Fin m → K, applyMat D₁ w = 0 →
      ∃ c : Fin r₁ → K, ∀ i, w i = ∑ a : Fin r₁, c a * u a i)
    (hv_ker : ∀ b, applyMat D₂ (v b) = 0)
    (hv_indep : ∀ d : Fin r₂ → K, (∀ j, (∑ b : Fin r₂, d b * v b j) = 0) → d = 0)
    (hv_span : ∀ z : Fin n → K, applyMat D₂ z = 0 →
      ∃ d : Fin r₂ → K, ∀ j, z j = ∑ b : Fin r₂, d b * v b j) :
    (∀ C : Matrix (Fin r₁) (Fin r₂) K, prodDirac D₁ γ₁ D₂ (tensorBasisMap u v C) = 0) ∧
    (∀ C₁ C₂ : Matrix (Fin r₁) (Fin r₂) K,
      tensorBasisMap u v C₁ = tensorBasisMap u v C₂ → C₁ = C₂) ∧
    (∀ X : Matrix (Fin m) (Fin n) K, prodDirac D₁ γ₁ D₂ X = 0 →
      ∃ C : Matrix (Fin r₁) (Fin r₂) K, tensorBasisMap u v C = X) := by
  have hU := x2_kerU D₁ u hu_ker
  have hV : v * D₂ᵀ = 0 := by
    rw [← Matrix.transpose_transpose v, ← Matrix.transpose_mul, x2_kerU D₂ v hv_ker,
      Matrix.transpose_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro C
    rw [x2_tbm, x2_pd]
    have e1 : D₁ * (uᵀ * C * v) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.zero_mul, Matrix.zero_mul]
    have e2 : uᵀ * C * v * D₂ᵀ = 0 := by
      rw [Matrix.mul_assoc, hV, Matrix.mul_zero]
    rw [e1, e2, Matrix.mul_zero, add_zero]; rfl
  · intro C₁ C₂ h
    rw [x2_tbm, x2_tbm] at h
    have h1 : uᵀ * ((C₁ - C₂) * v) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, sub_self]
    have h2 := x2_indV v hv_indep _ (x2_indU u hu_indep _ h1)
    exact sub_eq_zero.mp h2
  · intro X hX
    rw [x2_ker D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti, x2_left, x2_right] at hX
    obtain ⟨h1, h2⟩ := hX
    choose c hc using fun j => hu_span (fun i => X i j) (by
      funext i; have := congrFun (congrFun h1 i) j
      simpa [applyMat, Matrix.mul_apply] using this)
    let Cm : Matrix (Fin r₁) (Fin n) K := fun a j => c j a
    have hXC : X = uᵀ * Cm := by
      funext i j; rw [hc j i]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Cm]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have h3 : Cm * D₂ᵀ = 0 := by
      apply x2_indU u hu_indep
      rw [← Matrix.mul_assoc, ← hXC]; exact h2
    choose d hd using fun a => hv_span (Cm a) (by
      funext j; have := congrFun (congrFun h3 a) j
      simpa [applyMat, Matrix.mul_apply, mul_comm] using this)
    refine ⟨Matrix.of d, ?_⟩
    rw [x2_tbm, hXC, Matrix.mul_assoc]
    congr 1
    funext a j; rw [hd a j]; simp [Matrix.mul_apply]

lemma x2_grad {r₁ r₂ : ℕ} (γ₁ : Matrix (Fin m) (Fin m) K) (γ₂ : Matrix (Fin n) (Fin n) K)
    (u : Matrix (Fin r₁) (Fin m) K) (v : Matrix (Fin r₂) (Fin n) K)
    (ε₁ : Fin r₁ → K) (ε₂ : Fin r₂ → K)
    (hu_grad : ∀ a i, applyMat γ₁ (u a) i = ε₁ a * u a i)
    (hv_grad : ∀ b j, applyMat γ₂ (v b) j = ε₂ b * v b j) (C : Matrix (Fin r₁) (Fin r₂) K) :
    leftOp γ₁ (rightOp γ₂ (tensorBasisMap u v C)) =
      tensorBasisMap u v (fun a b => (ε₁ a * ε₂ b) * C a b) := by
  have hU : γ₁ * uᵀ = uᵀ * diagonal ε₁ := by
    ext i a; have := hu_grad a i
    simp only [applyMat] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [this, mul_comm]
  have hV : v * γ₂ᵀ = diagonal ε₂ * v := by
    ext b j; have := hv_grad b j
    simp only [applyMat] at this
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have : (fun a b => (ε₁ a * ε₂ b) * C a b) = diagonal ε₁ * C * diagonal ε₂ := by
    funext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [x2_tbm, this, x2_tbm, x2_right, x2_left, Matrix.mul_assoc, hV]
  simp only [← Matrix.mul_assoc, hU]; rfl

lemma x2_contrast (D₁ γ₁ : Matrix (Fin m) (Fin m) K) (D₂ : Matrix (Fin n) (Fin n) K)
    (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
    (u : Fin m → K) (v : Fin n → K)
    (hu : applyMat D₁ u = 0) (hu_nz : u ≠ 0) (hv_nz : applyMat D₂ v ≠ 0) :
    leftOp D₁ (rightOp D₂ (fun i j => u i * v j)) = 0 ∧
      prodDirac D₁ γ₁ D₂ (fun i j => u i * v j) ≠ 0 := by
  have hDX : D₁ * (Matrix.of fun i j => u i * v j) = 0 := by
    ext i j; have := congrFun hu i
    simp only [applyMat] at this
    simp [Matrix.mul_apply, ← mul_assoc, ← Finset.sum_mul, this]
  have hXD : (Matrix.of fun i j => u i * v j) * D₂ᵀ = Matrix.of fun i j => u i * applyMat D₂ v j := by
    ext i j; simp only [Matrix.mul_apply, applyMat, Finset.mul_sum, Matrix.of_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  show leftOp D₁ (rightOp D₂ (Matrix.of fun i j => u i * v j)) = 0 ∧
      prodDirac D₁ γ₁ D₂ (Matrix.of fun i j => u i * v j) ≠ 0
  refine ⟨?_, ?_⟩
  · rw [x2_right, x2_left]
    rw [← Matrix.mul_assoc, hDX, Matrix.zero_mul]; rfl
  · intro h
    rw [x2_pd] at h
    rw [hDX, zero_add, hXD] at h
    have h' : γ₁ * (Matrix.of fun i j => u i * applyMat D₂ v j) = (0 : Matrix (Fin m) (Fin n) K) := h
    have h2 : γ₁ * (γ₁ * (Matrix.of fun i j => u i * applyMat D₂ v j)) = γ₁ * (0 : Matrix (Fin m) (Fin n) K) := by rw [h']
    simp only [← Matrix.mul_assoc, x2_gg γ₁ hγ₁inv, Matrix.one_mul, Matrix.mul_zero] at h2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_nz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_nz
    have := congrFun (congrFun h2 i) j
    simp only [Matrix.of_apply, Matrix.zero_apply] at this
    exact mul_ne_zero hi hj this

end ord

end X186w2

theorem OMA.solution : type_of% @OMA.S_mo_244039.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m n D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
    refine ⟨fun X => x2_sq D₁ γ₁ D₂ (x2_gg γ₁ hγ₁inv) (x2_anti D₁ γ₁ hanti) X,
      fun X => x2_norm D₁ γ₁ D₂ (x2_gg γ₁ hγ₁inv) (x2_anti D₁ γ₁ hanti) (x2_symm D₁ hD₁sym)
        (x2_symm D₂ hD₂sym) (x2_symm γ₁ hγ₁sym) X,
      fun X => x2_ker D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti X⟩
  · intro K _ _ _ m n r₁ r₂ D₁ γ₁ D₂ γ₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v ε₁ ε₂ hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span hu_grad hv_grad
    obtain ⟨h1, h2, h3⟩ := x2_iso D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span
    exact ⟨h1, h2, h3, fun C => x2_grad γ₁ γ₂ u v ε₁ ε₂ hu_grad hv_grad C⟩
  · intro p₁ q₁ p₂ q₂; ring
  · intro K _ _ _ m n D₁ γ₁ D₂ hγ₁inv u v hu hu_nz hv_nz
    exact x2_contrast D₁ γ₁ D₂ hγ₁inv u v hu hu_nz hv_nz
  · intro K _ _ _ B₁ B₂ m n r₁ r₂ D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span b₁ b₂
    exact x2_iso (D₁ b₁) (γ₁ b₁) (D₂ b₂) (hD₁sym b₁) (hD₂sym b₂) (hγ₁sym b₁) (hγ₁inv b₁)
      (hanti b₁) (u b₁) (v b₂) (hu_ker b₁) (hu_indep b₁) (hu_span b₁) (hv_ker b₂) (hv_indep b₂)
      (hv_span b₂)
