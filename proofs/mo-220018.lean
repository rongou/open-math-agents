import OMAStatements.S_mo_220018

namespace OMA.Aux
open Matrix

noncomputable scoped instance i1 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    NormedAddCommGroup (Matrix m n ℂ) := Matrix.instL2OpNormedAddCommGroup
noncomputable scoped instance i2 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    NormedSpace ℂ (Matrix m n ℂ) := Matrix.instL2OpNormedSpace (𝕜 := ℂ) (m := m) (n := n)
noncomputable scoped instance i5 {n : Type*} [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) := Matrix.instCStarAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]


theorem spec_aff (A : Matrix n n ℂ) (a : ℂ) :
    a ∈ spectrum ℂ A ↔ 2*a-1 ∈ spectrum ℂ ((2:ℂ) • A - 1) := by
  simp only [spectrum.mem_iff]
  have hid : algebraMap ℂ (Matrix n n ℂ) (2*a-1) - ((2:ℂ) • A - 1)
      = algebraMap ℂ (Matrix n n ℂ) 2 * (algebraMap ℂ (Matrix n n ℂ) a - A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (2:ℂ),
      Algebra.algebraMap_eq_smul_one a, smul_one_mul, smul_sub, smul_smul, sub_smul, one_smul]
    abel
  have hu : IsUnit (algebraMap ℂ (Matrix n n ℂ) 2) :=
    (IsUnit.mk0 (2:ℂ) two_ne_zero).map _
  rw [hid, hu.mul_left_iff]

theorem normS_le [Nonempty n] (G : Matrix n n ℂ) (hG : IsSelfAdjoint G) (R : ℝ)
    (h : ∀ l ∈ spectrum ℝ G, |2*l-1| ≤ R) : ‖(2:ℂ) • G - 1‖ ≤ R := by
  have hS : IsSelfAdjoint ((2:ℂ) • G - 1) := by
    rw [two_smul]; exact (hG.add hG).sub (.one _)
  obtain ⟨k, hk, hk2⟩ := spectrum.exists_nnnorm_eq_spectralRadius ((2:ℂ) • G - 1)
  have h3 := hS.spectralRadius_eq_nnnorm
  rw [h3] at hk2
  have : ‖(2:ℂ) • G - 1‖ = ‖k‖ := by
    have := congrArg ENNReal.toReal hk2
    simpa using this.symm
  rw [this]
  have hl : (k+1)/2 ∈ spectrum ℂ G := by
    rw [spec_aff]; convert hk using 1; ring
  have hre := hG.mem_spectrum_eq_re hl
  have hmem : ((k+1)/2).re ∈ spectrum ℝ G := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    rw [Complex.coe_algebraMap, ← hre]; exact hl
  have := h _ hmem
  have hk' : k = ((2 * ((k+1)/2).re - 1 : ℝ) : ℂ) := by
    push_cast; rw [← hre]; ring
  rw [hk', Complex.norm_real, Real.norm_eq_abs]
  exact this

theorem normT_le (D : Matrix n n ℝ)
    (hD : ∀ p : n → ℝ, ∑ i, (D *ᵥ p) i ^ 2 ≤ ∑ i, (D *ᵥ p) i * p i) :
    ‖(2:ℂ) • D.map Complex.ofRealHom - 1‖ ≤ 1 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp
  generalize v.ofLp = w
  set p : n → ℝ := fun i => (w i).re
  set q : n → ℝ := fun i => (w i).im
  have key : ∀ x, ‖2 * (D.map Complex.ofRealHom *ᵥ w) x - w x‖ ^ 2
      = (2 * (D *ᵥ p) x - p x)^2 + (2 * (D *ᵥ q) x - q x)^2 := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum, p, q]
    ring
  have key2 : ∀ x, ‖w x‖ ^ 2 = p x ^ 2 + q x ^ 2 := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [p, q]; ring
  simp only [key, key2]
  have h1 := hD p
  have h2 := hD q
  have e : ∀ (a b : n → ℝ), ∑ x, (2 * a x - b x)^2
      = 4 * (∑ x, a x ^ 2 - ∑ x, a x * b x) + ∑ x, b x ^ 2 := by
    intro a b
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e, e]
  nlinarith

theorem bound_main [Nonempty n] (G D : Matrix n n ℝ) (hG : G.IsHermitian)
    (hD : ∀ p : n → ℝ, ∑ i, (D *ᵥ p) i ^ 2 ≤ ∑ i, (D *ᵥ p) i * p i) (R : ℝ)
    (h : ∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2*l-1| ≤ R) :
    ∀ z ∈ spectrum ℂ ((G * D + (1 - G) * (1 - D)).map Complex.ofRealHom), ‖2*z-1‖ ≤ R := by
  intro z hz
  set Gc := G.map Complex.ofRealHom
  set Dc := D.map Complex.ofRealHom
  have hM : (G * D + (1 - G) * (1 - D)).map Complex.ofRealHom = Gc * Dc + (1 - Gc) * (1 - Dc) := by
    simp [Gc, Dc, Matrix.map_mul, Matrix.map_add, Matrix.map_sub,
      Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)]
  rw [hM, spec_aff] at hz
  have hid : (2:ℂ) • (Gc * Dc + (1 - Gc) * (1 - Dc)) - 1 = ((2:ℂ) • Gc - 1) * ((2:ℂ) • Dc - 1) := by
    simp only [two_smul]; noncomm_ring
  rw [hid] at hz
  have hGc : IsSelfAdjoint Gc := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint]
    exact hG.map _ (fun x => by simp)
  have h1 := spectrum.norm_le_norm_mul_of_mem hz
  rw [CStarRing.norm_one, mul_one] at h1
  have h2 := l2_opNorm_mul ((2:ℂ) • Gc - 1) ((2:ℂ) • Dc - 1)
  have h3 := normS_le Gc hGc R h
  have h4 := normT_le D hD
  have h5 : 0 ≤ R := le_trans (norm_nonneg _) h3
  calc ‖2*z-1‖ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ R * 1 := mul_le_mul h3 h4 (norm_nonneg _) h5
    _ = R := mul_one R

open OMA.S_mo_220018 in
theorem blockD_mulVec {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) (p : Fin d × Fin c → ℝ)
    (j : Fin d) (a : Fin c) :
    (blockD κ x *ᵥ p) (j, a) = if κ < blockNorm x j then
      p (j, a) - κ / blockNorm x j * (p (j, a) - x j a * (∑ b, x j b * p (j, b)) / blockNorm x j ^ 2)
      else 0 := by
  by_cases hk : κ < blockNorm x j
  · simp only [hk, if_true, Matrix.mulVec, dotProduct, blockD, Fintype.sum_prod_type, and_true]
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
      simp [sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp [hk, Matrix.mulVec, dotProduct, blockD]

open OMA.S_mo_220018 in
theorem blockD_prop {d c : ℕ} (κ : ℝ) (hκ : 0 < κ) (x : Fin d → Fin c → ℝ)
    (p : Fin d × Fin c → ℝ) :
    ∑ i, (blockD κ x *ᵥ p) i ^ 2 ≤ ∑ i, (blockD κ x *ᵥ p) i * p i := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  simp only [blockD_mulVec]
  split_ifs with hk
  swap
  · simp
  set N := blockNorm x j with hNdef
  have hN : 0 < N := lt_trans hκ hk
  have hX : ∑ a, x j a ^ 2 = N ^ 2 := by
    rw [hNdef, blockNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  set s := ∑ b, x j b * p (j, b) with hs
  set P := ∑ a, p (j, a) ^ 2 with hP
  have hCS : s ^ 2 ≤ N ^ 2 * P := by
    rw [hs, ← hX]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  set u := κ / N with hu
  have hu0 : 0 < u := div_pos hκ hN
  have hu1 : u < 1 := by rw [hu, div_lt_one hN]; exact hk
  have e1 : ∑ a, (p (j, a) - u * (p (j, a) - x j a * s / N ^ 2)) ^ 2
      = ∑ a, ((1-u)^2 * p (j, a) ^ 2 + (2*u*(1-u)*s/N^2) * (x j a * p (j, a))
        + (u^2*s^2/N^4) * x j a ^ 2) := by
    apply Finset.sum_congr rfl; intro a _; field_simp; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hX, ← hs, ← hP] at e1
  have e2 : ∑ a, (p (j, a) - u * (p (j, a) - x j a * s / N ^ 2)) * p (j, a)
      = ∑ a, ((1-u) * p (j, a) ^ 2 + (u*s/N^2) * (x j a * p (j, a))) := by
    apply Finset.sum_congr rfl; intro a _; field_simp; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hs, ← hP] at e2
  rw [e1, e2]
  have hw : s^2 / N^2 ≤ P := by rw [div_le_iff₀ (by positivity)]; linarith
  have key : (1-u)^2 * P + (2*u*(1-u)*s/N^2) * s + (u^2*s^2/N^4) * N^2
      = (1-u) * P + (u*s/N^2) * s - u * (1-u) * (P - s^2/N^2) := by
    field_simp; ring
  rw [key]
  nlinarith [mul_nonneg (mul_nonneg hu0.le (sub_nonneg.2 hu1.le)) (sub_nonneg.2 hw)]

open OMA.S_mo_220018 in
theorem not_SD : ¬ SpectralDetermination := by
  intro hSD
  let x : Fin 2 → Fin 1 → ℝ := fun j _ => if j = 0 then 2 else 0
  let g : Fin 2 × Fin 1 → ℝ := fun i => if i.1 = 0 then 1 else 0
  let h : Fin 2 × Fin 1 → ℝ := fun i => if i.1 = 0 then 0 else 1
  have hn0 : blockNorm x 0 = 2 := by
    simp [blockNorm, x]
  have hn1 : blockNorm x 1 = 0 := by
    simp [blockNorm, x]
  have hnorm : ∀ j, blockNorm x j ≠ 1 := by
    intro j; fin_cases j
    · simp only [Fin.zero_eta, hn0]; norm_num
    · simp only [Fin.mk_one, hn1]; norm_num
  have psd : ∀ f : Fin 2 × Fin 1 → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      (diagonal f).PosSemidef ∧ (1 - diagonal f).PosSemidef := by
    intro f h0 h1
    refine ⟨PosSemidef.diagonal (fun i => h0 i), ?_⟩
    rw [← diagonal_one, diagonal_sub]
    exact PosSemidef.diagonal (fun i => by simp [h1 i])
  obtain ⟨hG1, hG2⟩ := psd g (fun i => by simp only [g]; split_ifs <;> norm_num)
    (fun i => by simp only [g]; split_ifs <;> norm_num)
  obtain ⟨hH1, hH2⟩ := psd h (fun i => by simp only [h]; split_ifs <;> norm_num)
    (fun i => by simp only [h]; split_ifs <;> norm_num)
  have hcp : (diagonal g).charpoly = (diagonal h).charpoly := by
    simp [charpoly_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two, g, h, mul_comm]
  have := hSD 2 1 (by norm_num) (by norm_num) 1 one_pos x hnorm _ _ hG1 hG2 hH1 hH2 hcp
  have ht := congrArg (fun P => -Polynomial.nextCoeff P) this
  simp only [← trace_eq_neg_charpoly_nextCoeff] at ht
  have hD00 : blockD 1 x (0, 0) (0, 0) = 1 := by
    simp [blockD, hn0, x]; norm_num
  have hD11 : blockD 1 x (1, 0) (1, 0) = 0 := by
    simp [blockD, hn1]
  simp [productAB, trace, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply, g, h,
    diagonal, hD00, hD11, Matrix.one_apply] at ht

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_220018.main := by
  refine ⟨OMA.Aux.not_SD, ?_⟩
  intro d c hd hc κ hκ x _ G hG _ R _ h z hz
  have : Nonempty (Fin d × Fin c) := ⟨(⟨0, hd⟩, ⟨0, hc⟩)⟩
  exact OMA.Aux.bound_main G _ hG.1 (OMA.Aux.blockD_prop κ hκ x) R h z hz
