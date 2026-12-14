import OMAStatements.S_mo_291948

open Matrix Filter Topology OMA.S_mo_291948

/-!
# Proof of starting positions, Lambert-W exact maximizer, Fenchel/Gibbs duality,
  and global/local Newton-Raphson convergence for exponential-quadratic maximization (MO 291948)
-/

abbrev Mxd (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-! ### Section 0: Quadratic Form & Positive-Definite Toolkit -/

private lemma q6 {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun y => f (g y)) (f' * g') x :=
  hf.comp x hg

private lemma z1 {f : ℝ → ℝ} {a b x : ℝ}
    (h : HasDerivAt f a x) (heq : a = b) : HasDerivAt f b x :=
  heq ▸ h

private lemma v12 {d : ℕ} {M : Mxd d} (hM : M.PosDef) :
    Mᵀ = M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian

private lemma v2 {d : ℕ} {M : Mxd d} (hM : M.PosDef) :
    IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

private lemma q1 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) (v : Fin d → ℝ) : 0 ≤ quadNormSq M v := by
  simpa [quadNormSq] using hM.posSemidef.dotProduct_mulVec_nonneg v

private lemma v10 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < quadNormSq M v := by
  simpa [quadNormSq] using hM.dotProduct_mulVec_pos hv

private lemma v3 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) {v : Fin d → ℝ} : quadNormSq M v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    by_contra hne
    linarith [v10 hM hne]
  · intro hv
    simp [quadNormSq, hv]

private lemma z2 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) (u v : Fin d → ℝ) :
    dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
  calc dotProduct u (M *ᵥ v)
      = dotProduct (u ᵥ* M) v := Matrix.dotProduct_mulVec u M v
    _ = dotProduct (Mᵀ *ᵥ u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (M *ᵥ u) v := by rw [v12 hM]
    _ = dotProduct v (M *ᵥ u) := dotProduct_comm _ _

private lemma v5 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) (u v : Fin d → ℝ) :
    quadNormSq M (u + v) = quadNormSq M u + 2 * dotProduct u (M *ᵥ v) + quadNormSq M v := by
  simp only [quadNormSq, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    z2 hM v u]
  ring

private lemma q7 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) (u v : Fin d → ℝ) :
    quadNormSq M (u - v) = quadNormSq M u - 2 * dotProduct u (M *ᵥ v) + quadNormSq M v := by
  simp only [quadNormSq, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    z2 hM v u]
  ring

private lemma z3 {d : ℕ} {M : Mxd d}
    (c : ℝ) (v : Fin d → ℝ) :
    quadNormSq M (c • v) = c ^ 2 * quadNormSq M v := by
  simp only [quadNormSq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private lemma v7 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) (u v : Fin d → ℝ) :
    (dotProduct u (M *ᵥ v)) ^ 2 ≤ quadNormSq M u * quadNormSq M v := by
  by_cases hv : quadNormSq M v = 0
  · have hv0 : v = 0 := (v3 hM).mp hv
    simp [hv0, quadNormSq]
  · have hv_pos : 0 < quadNormSq M v :=
      lt_of_le_of_ne (q1 hM v) (Ne.symm hv)
    set b := dotProduct u (M *ᵥ v)
    set a := quadNormSq M u
    set c := quadNormSq M v
    have hnn : 0 ≤ quadNormSq M (u - (b / c) • v) := q1 hM _
    rw [q7 hM, z3, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul] at hnn
    have h1 : (a - 2 * ((b / c) * b) + (b / c) ^ 2 * c) * c = a * c - b ^ 2 := by
      field_simp
      ring
    nlinarith

private lemma v4 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) (u v : Fin d → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (quadNormSq M⁻¹ u) * Real.sqrt (quadNormSq M v) := by
  have hMu : IsUnit M.det := v2 hM
  have hMMinv : M *ᵥ (M⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]
  have hcs := v7 hM (M⁻¹ *ᵥ u) v
  have hL : dotProduct (M⁻¹ *ᵥ u) (M *ᵥ v) = dotProduct u v := by
    rw [z2 hM, hMMinv, dotProduct_comm]
  have hQ : quadNormSq M (M⁻¹ *ᵥ u) = quadNormSq M⁻¹ u := by
    simp only [quadNormSq, hMMinv, dotProduct_comm]
  rw [hL, hQ] at hcs
  have hsq := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (q1 (Matrix.posDef_inv_iff.mpr hM) u)]
    at hsq
  exact hsq

private lemma q12 {d : ℕ} {M : Mxd d}
    (hM : M.PosDef) (u v : Fin d → ℝ) :
    Real.sqrt (quadNormSq M (u + v)) ≤
      Real.sqrt (quadNormSq M u) + Real.sqrt (quadNormSq M v) := by
  have hcs := v7 hM u v
  have habs : dotProduct u (M *ᵥ v) ≤ Real.sqrt (quadNormSq M u) * Real.sqrt (quadNormSq M v) := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (q1 hM u)] at h1
    exact le_trans (le_abs_self _) h1
  have hsq : quadNormSq M (u + v) ≤
      (Real.sqrt (quadNormSq M u) + Real.sqrt (quadNormSq M v)) ^ 2 := by
    rw [v5 hM, add_sq, Real.sq_sqrt (q1 hM u),
      Real.sq_sqrt (q1 hM v)]
    linarith
  have hnn : 0 ≤ Real.sqrt (quadNormSq M u) + Real.sqrt (quadNormSq M v) := by positivity
  calc Real.sqrt (quadNormSq M (u + v))
      ≤ Real.sqrt ((Real.sqrt (quadNormSq M u) + Real.sqrt (quadNormSq M v)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (quadNormSq M u) + Real.sqrt (quadNormSq M v) := Real.sqrt_sq hnn

private lemma z10 {d : ℕ} {ι : Type*} [DecidableEq ι]
    {M : Mxd d} (hM : M.PosDef) (s : Finset ι) (f : ι → Fin d → ℝ) :
    Real.sqrt (quadNormSq M (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (quadNormSq M (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [quadNormSq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (q12 hM (f a) (∑ i ∈ s, f i)) (add_le_add le_rfl ih)

private lemma q11 {d : ℕ} {G H : Mxd d}
    (hG : G.PosDef) (hH : H.PosDef) (hHG : (H - G).PosSemidef) (w : Fin d → ℝ) :
    quadNormSq H⁻¹ w ≤ quadNormSq G⁻¹ w := by
  have hHu : IsUnit H.det := v2 hH
  have hHinv : H⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hH
  have hGinv : G⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hG
  set x := H⁻¹ *ᵥ w
  have hHx : H *ᵥ x = w := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec]
  have hle : quadNormSq G x ≤ quadNormSq H x := by
    have h := hHG.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
    exact h
  have hHx_eq : quadNormSq H x = quadNormSq H⁻¹ w := by
    simp only [quadNormSq, hHx, x, dotProduct_comm]
  have hcs := v4 hG w x
  have hwx : dotProduct w x = quadNormSq H⁻¹ w := rfl
  have hnn : 0 ≤ quadNormSq H⁻¹ w := q1 hHinv w
  rw [hwx, abs_of_nonneg hnn] at hcs
  have hsq : quadNormSq H⁻¹ w ≤ Real.sqrt (quadNormSq G⁻¹ w) * Real.sqrt (quadNormSq H⁻¹ w) := by
    calc quadNormSq H⁻¹ w
        ≤ Real.sqrt (quadNormSq G⁻¹ w) * Real.sqrt (quadNormSq G x) := hcs
      _ ≤ Real.sqrt (quadNormSq G⁻¹ w) * Real.sqrt (quadNormSq H x) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
      _ = Real.sqrt (quadNormSq G⁻¹ w) * Real.sqrt (quadNormSq H⁻¹ w) := by rw [hHx_eq]
  have hsq2 : (quadNormSq H⁻¹ w) ^ 2 ≤ quadNormSq G⁻¹ w * quadNormSq H⁻¹ w := by
    have h1 : (quadNormSq H⁻¹ w) ^ 2 ≤
        (Real.sqrt (quadNormSq G⁻¹ w) * Real.sqrt (quadNormSq H⁻¹ w)) ^ 2 :=
      pow_le_pow_left₀ hnn hsq 2
    rw [mul_pow, Real.sq_sqrt (q1 hGinv w), Real.sq_sqrt hnn] at h1
    exact h1
  by_cases h0 : quadNormSq H⁻¹ w = 0
  · rw [h0]; exact q1 hGinv w
  · have hpos : 0 < quadNormSq H⁻¹ w := lt_of_le_of_ne hnn (Ne.symm h0)
    nlinarith

private lemma v6 {d : ℕ} {M : Mxd d} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin d → ℝ, c * dotProduct v v ≤ quadNormSq M v := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, one_pos, fun v => by simp [quadNormSq, dotProduct]⟩
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    set ev := hM.isHermitian.eigenvalues
    set c := Finset.univ.inf' Finset.univ_nonempty ev
    have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hM.eigenvalues_pos i
    set U : Mxd d :=
      (hM.isHermitian.eigenvectorUnitary : Mxd d)
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
    have hspec : M = U * Matrix.diagonal ev * Uᴴ := by
      have hs := hM.isHermitian.spectral_theorem
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc,
        Matrix.star_eq_conjTranspose] using hs
    have hlow : (M - c • (1 : Mxd d)).PosSemidef := by
      have hdiag : (Matrix.diagonal fun i => ev i - c).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact sub_nonneg.mpr (Finset.inf'_le ev (Finset.mem_univ i))
      have heq : M - c • (1 : Mxd d) =
          U * Matrix.diagonal (fun i => ev i - c) * Uᴴ := by
        have hd' : Matrix.diagonal (fun i => ev i - c) =
            Matrix.diagonal ev - c • (1 : Mxd d) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [hd', mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hspec]
      rw [heq]
      exact hdiag.mul_mul_conjTranspose_same U
    refine ⟨c, hc, fun v => ?_⟩
    have h := hlow.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
    exact h

/-! ### Section 1: Gradient, Strong Concavity, Existence/Uniqueness, and Bounds -/

private lemma z7 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d)
    (hG : Gamma.PosDef) (t v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => expQuadObj lam theta alpha Gamma (t + s • v))
      (dotProduct (expQuadGrad lam theta alpha Gamma t) v) 0 := by
  have hexp_sum :
      HasDerivAt (fun s : ℝ => ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) (t + s • v)))
        (∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t) * dotProduct (theta i) v) 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s : ℝ => lam i * Real.exp (dotProduct (theta i) (t + s • v)))
          (lam i * Real.exp (dotProduct (theta i) t) * dotProduct (theta i) v) 0 := by
      intro i _
      have hlin : HasDerivAt (fun s : ℝ => dotProduct (theta i) (t + s • v))
          (dotProduct (theta i) v) 0 := by
        have hrew : (fun s : ℝ => dotProduct (theta i) (t + s • v)) =
            fun s => dotProduct (theta i) t + s * dotProduct (theta i) v := by
          funext s
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        rw [hrew]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dotProduct (theta i) v)).const_add
          (dotProduct (theta i) t)
      have hexp := q6 hlin (Real.hasDerivAt_exp (dotProduct (theta i) (t + (0 : ℝ) • v)))
      have hmul := hexp.const_mul (lam i)
      simpa [mul_assoc] using hmul
    simpa using HasDerivAt.fun_sum hterm
  have hlin_alpha : HasDerivAt (fun s : ℝ => dotProduct alpha (t + s • v))
      (dotProduct alpha v) 0 := by
    have hrew : (fun s : ℝ => dotProduct alpha (t + s • v)) =
        fun s => dotProduct alpha t + s * dotProduct alpha v := by
      funext s
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hrew]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dotProduct alpha v)).const_add
      (dotProduct alpha t)
  have hquad : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * dotProduct (t + s • v) (Gamma *ᵥ (t + s • v)))
      (dotProduct (Gamma *ᵥ t) v) 0 := by
    have hrew : (fun s : ℝ => (1 / 2 : ℝ) * dotProduct (t + s • v) (Gamma *ᵥ (t + s • v))) =
        fun s => (1 / 2 : ℝ) * (quadNormSq Gamma t + 2 * (s * dotProduct (Gamma *ᵥ t) v) +
          s ^ 2 * quadNormSq Gamma v) := by
      funext s
      change (1 / 2 : ℝ) * quadNormSq Gamma (t + s • v) = _
      rw [v5 hG, z3, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul, z2 hG t v, dotProduct_comm v (Gamma *ᵥ t)]
    rw [hrew]
    have h1 : HasDerivAt (fun s : ℝ => s * dotProduct (Gamma *ᵥ t) v)
        (dotProduct (Gamma *ᵥ t) v) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dotProduct (Gamma *ᵥ t) v)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * quadNormSq Gamma v) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (quadNormSq Gamma v)
    have h3 := (((h1.const_mul 2).const_add (quadNormSq Gamma t)).fun_add h2).const_mul (1 / 2 : ℝ)
    exact z1 h3 (by ring)
  have hall := (hexp_sum.fun_neg.fun_add hlin_alpha).fun_sub hquad
  have hgrad_dot : dotProduct (expQuadGrad lam theta alpha Gamma t) v =
      -(∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t) * dotProduct (theta i) v) +
        dotProduct alpha v - dotProduct (Gamma *ᵥ t) v := by
    simp only [expQuadGrad, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  rw [hgrad_dot]
  exact hall

private lemma v1 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef) (t s : Fin d → ℝ) :
    expQuadObj lam theta alpha Gamma t ≤
      expQuadObj lam theta alpha Gamma s +
        dotProduct (expQuadGrad lam theta alpha Gamma s) (t - s) -
        (1 / 2 : ℝ) * quadNormSq Gamma (t - s) := by
  have hexp_le :
      ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) s) * (1 + dotProduct (theta i) (t - s)) ≤
        ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 1 + dotProduct (theta i) (t - s) ≤ Real.exp (dotProduct (theta i) (t - s)) := by
      linarith [Real.add_one_le_exp (dotProduct (theta i) (t - s))]
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (hlam i) (le_of_lt (Real.exp_pos (dotProduct (theta i) s))))
    have hadd : dotProduct (theta i) s + dotProduct (theta i) (t - s) = dotProduct (theta i) t := by
      rw [dotProduct_sub]
      ring
    rw [mul_assoc, mul_assoc, ← Real.exp_add, hadd] at h2
    simpa [mul_assoc] using h2
  have hquad_eq :
      dotProduct alpha t - (1 / 2 : ℝ) * quadNormSq Gamma t =
        (dotProduct alpha s - (1 / 2 : ℝ) * quadNormSq Gamma s) +
          dotProduct (alpha - Gamma *ᵥ s) (t - s) -
          (1 / 2 : ℝ) * quadNormSq Gamma (t - s) := by
    have ht : t = s + (t - s) := by abel
    conv_lhs => rw [ht]
    rw [dotProduct_add, v5 hG, sub_dotProduct,
      z2 hG s (t - s), dotProduct_comm (t - s) (Gamma *ᵥ s)]
    ring
  have hgrad_split :
      dotProduct (expQuadGrad lam theta alpha Gamma s) (t - s) =
        dotProduct (alpha - Gamma *ᵥ s) (t - s) -
          ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) s) * dotProduct (theta i) (t - s) := by
    simp only [expQuadGrad, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsum_split :
      ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) s) * (1 + dotProduct (theta i) (t - s)) =
        (∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) s)) +
          ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) s) * dotProduct (theta i) (t - s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_split] at hexp_le
  simp only [expQuadObj, quadNormSq] at hquad_eq ⊢
  rw [hgrad_split]
  linarith

private lemma z4 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (Gamma : Mxd d) (hlam : ∀ i, 0 ≤ lam i) (t : Fin d → ℝ) :
    (expQuadNegHess lam theta Gamma t - Gamma).PosSemidef := by
  simp only [expQuadNegHess, add_sub_cancel_left]
  refine Matrix.posSemidef_sum Finset.univ fun i _ => ?_
  have hnn : 0 ≤ lam i * Real.exp (dotProduct (theta i) t) :=
    mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _))
  have hvec : (Matrix.vecMulVec (theta i) (theta i)).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (theta i)
  exact hvec.smul hnn

private lemma z5 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (Gamma : Mxd d)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef) (t : Fin d → ℝ) :
    (expQuadNegHess lam theta Gamma t).PosDef := by
  have hsub := z4 lam theta Gamma hlam t
  have hadd : (Gamma + (expQuadNegHess lam theta Gamma t - Gamma)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hG.isHermitian.add hsub.isHermitian) fun x hx => ?_
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_pos_of_nonneg (hG.dotProduct_mulVec_pos hx) (hsub.dotProduct_mulVec_nonneg x)
  simpa [add_sub_cancel] using hadd

private lemma q2 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef) (tStar : Fin d → ℝ) :
    expQuadGrad lam theta alpha Gamma tStar = 0 ↔
      ∀ t : Fin d → ℝ, expQuadObj lam theta alpha Gamma t ≤
        expQuadObj lam theta alpha Gamma tStar := by
  constructor
  · intro hgrad t
    have hsc := v1 lam theta alpha Gamma hlam hG t tStar
    rw [hgrad, zero_dotProduct, add_zero] at hsc
    linarith [q1 hG (t - tStar)]
  · intro hmax
    set g := expQuadGrad lam theta alpha Gamma tStar
    have hloc : IsLocalMax (fun s : ℝ => expQuadObj lam theta alpha Gamma (tStar + s • g)) 0 := by
      refine Filter.Eventually.of_forall fun s => ?_
      simpa using hmax (tStar + s • g)
    have hdot0 : dotProduct g g = 0 :=
      hloc.hasDerivAt_eq_zero (z7 lam theta alpha Gamma hG tStar g)
    ext i
    have hsq : g i * g i = 0 := by
      have hle : g i * g i ≤ ∑ j : Fin d, g j * g j :=
        Finset.single_le_sum (f := fun j => g j * g j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      have hsum : ∑ j : Fin d, g j * g j = 0 := hdot0
      linarith [mul_self_nonneg (g i)]
    exact mul_self_eq_zero.mp hsq

private lemma q3 {d : ℕ}
    (alpha : Fin d → ℝ) (Gamma : Mxd d) (hG : Gamma.PosDef) (t : Fin d → ℝ) :
    dotProduct alpha t - (1 / 2 : ℝ) * quadNormSq Gamma t =
      (1 / 2 : ℝ) * quadNormSq Gamma⁻¹ alpha -
        (1 / 2 : ℝ) * quadNormSq Gamma (t - Gamma⁻¹ *ᵥ alpha) := by
  set t0 := Gamma⁻¹ *ᵥ alpha
  have hGu : IsUnit Gamma.det := v2 hG
  have hGt0 : Gamma *ᵥ t0 = alpha := by
    simp only [t0, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  rw [q7 hG t t0, hGt0]
  have hq0 : quadNormSq Gamma t0 = quadNormSq Gamma⁻¹ alpha := by
    simp only [quadNormSq, hGt0, t0, dotProduct_comm]
  rw [hq0, dotProduct_comm t alpha]
  ring

private lemma z9 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef) :
    ∃! tStar : Fin d → ℝ,
      ∀ t : Fin d → ℝ, expQuadObj lam theta alpha Gamma t ≤
        expQuadObj lam theta alpha Gamma tStar := by
  set t0 := Gamma⁻¹ *ᵥ alpha
  set S0 : ℝ := ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t0)
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _))
  obtain ⟨c, hc, hlow⟩ := v6 hG
  set M : ℝ := Real.sqrt (2 * S0 / c) + 1
  have hM_pos : 0 < M := by positivity
  let B : Set (Fin d → ℝ) := Set.pi Set.univ fun k => Set.Icc (t0 k - M) (t0 k + M)
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have ht0_mem : t0 ∈ B := fun k _ => ⟨by linarith, by linarith⟩
  have hcont : Continuous (expQuadObj lam theta alpha Gamma) := by
    have h1 : Continuous (fun t : Fin d → ℝ =>
        ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t)) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)))
    have h2 : Continuous (fun t : Fin d → ℝ => dotProduct alpha t) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have h3 : Continuous (fun t : Fin d → ℝ => dotProduct t (Gamma *ᵥ t)) := by
      change Continuous (fun t : Fin d → ℝ => ∑ i : Fin d, t i * ∑ j : Fin d, Gamma i j * t j)
      exact continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).mul
          (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))
    exact (h1.neg.add h2).sub (continuous_const.mul h3)
  obtain ⟨tStar, htStar_mem, htStar_max⟩ := hB_comp.exists_isMaxOn ⟨t0, ht0_mem⟩ hcont.continuousOn
  have hglobal : ∀ t : Fin d → ℝ,
      expQuadObj lam theta alpha Gamma t ≤ expQuadObj lam theta alpha Gamma tStar := by
    intro t
    by_cases ht : t ∈ B
    · exact htStar_max ht
    · have hlt : expQuadObj lam theta alpha Gamma t < expQuadObj lam theta alpha Gamma t0 := by
        have hnot : ∃ k : Fin d, ¬ (t0 k - M ≤ t k ∧ t k ≤ t0 k + M) := by
          by_contra hall
          push Not at hall
          exact ht fun k _ => hall k
        obtain ⟨k, hk⟩ := hnot
        have habs : M < |t k - t0 k| := by
          rw [abs_sub_comm]
          by_contra hle
          push Not at hle
          have := abs_le.mp hle
          exact hk ⟨by linarith, by linarith⟩
        have hsq_k : M ^ 2 < (t k - t0 k) ^ 2 := by
          have := mul_self_lt_mul_self (le_of_lt hM_pos) habs
          simpa [sq, sq_abs] using this
        have hdot_le : (t k - t0 k) ^ 2 ≤ dotProduct (t - t0) (t - t0) := by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (f := fun j => (t j - t0 j) * (t j - t0 j))
              (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
        have hM2 : 2 * S0 / c < M ^ 2 := by
          have hsq_nn : 0 ≤ Real.sqrt (2 * S0 / c) := Real.sqrt_nonneg _
          have h1 : (Real.sqrt (2 * S0 / c)) ^ 2 = 2 * S0 / c :=
            Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le hS0_nn) (le_of_lt hc))
          nlinarith
        have hq_gt : 2 * S0 < quadNormSq Gamma (t - t0) := by
          have h1 : 2 * S0 / c < dotProduct (t - t0) (t - t0) :=
            lt_of_lt_of_le (lt_trans hM2 hsq_k) hdot_le
          have h2 : 2 * S0 < c * dotProduct (t - t0) (t - t0) := (div_lt_iff₀' hc).mp h1
          exact lt_of_lt_of_le h2 (hlow (t - t0))
        have hsum_nn : 0 ≤ ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _))
        have ht_le : expQuadObj lam theta alpha Gamma t ≤
            (1 / 2 : ℝ) * quadNormSq Gamma⁻¹ alpha - (1 / 2 : ℝ) * quadNormSq Gamma (t - t0) := by
          have hcs := q3 alpha Gamma hG t
          simp only [expQuadObj, quadNormSq] at hcs ⊢
          linarith
        have ht0_eq : expQuadObj lam theta alpha Gamma t0 =
            (1 / 2 : ℝ) * quadNormSq Gamma⁻¹ alpha - S0 := by
          have hcs := q3 alpha Gamma hG t0
          have hq0 : quadNormSq Gamma (t0 - Gamma⁻¹ *ᵥ alpha) = 0 := by simp [t0, quadNormSq]
          simp only [expQuadObj, S0, quadNormSq] at hcs hq0 ⊢
          linarith
        linarith
      exact le_trans (le_of_lt hlt) (htStar_max ht0_mem)
  refine ⟨tStar, hglobal, fun t' ht' => ?_⟩
  have hgrad := (q2 lam theta alpha Gamma hlam hG tStar).mpr hglobal
  have hsc := v1 lam theta alpha Gamma hlam hG t' tStar
  rw [hgrad, zero_dotProduct, add_zero] at hsc
  have hge := ht' tStar
  have hq0 : quadNormSq Gamma (t' - tStar) = 0 :=
    le_antisymm (by linarith) (q1 hG _)
  exact sub_eq_zero.mp ((v3 hG).mp hq0)

private lemma v8 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef)
    {tStar : Fin d → ℝ} (hgrad : expQuadGrad lam theta alpha Gamma tStar = 0) :
    (∀ t : Fin d → ℝ,
      quadNormSq Gamma (t - tStar) ≤
        quadNormSq Gamma⁻¹ (expQuadGrad lam theta alpha Gamma t)) ∧
    let t0 := Gamma⁻¹ *ᵥ alpha
    quadNormSq Gamma (tStar - t0) ≤
      2 * ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t0) := by
  constructor
  · intro t
    have h1 := v1 lam theta alpha Gamma hlam hG tStar t
    have h2 := v1 lam theta alpha Gamma hlam hG t tStar
    rw [hgrad, zero_dotProduct, add_zero] at h2
    have hsym_q : quadNormSq Gamma (tStar - t) = quadNormSq Gamma (t - tStar) := by
      have : tStar - t = (-1 : ℝ) • (t - tStar) := by ext i; simp
      rw [this, z3]
      ring
    rw [hsym_q] at h1
    have hle : quadNormSq Gamma (t - tStar) ≤
        dotProduct (expQuadGrad lam theta alpha Gamma t) (tStar - t) := by linarith
    have hcs := v4 hG (expQuadGrad lam theta alpha Gamma t) (tStar - t)
    rw [hsym_q] at hcs
    have hle2 : quadNormSq Gamma (t - tStar) ≤
        Real.sqrt (quadNormSq Gamma⁻¹ (expQuadGrad lam theta alpha Gamma t)) *
          Real.sqrt (quadNormSq Gamma (t - tStar)) :=
      le_trans hle (le_trans (le_abs_self _) hcs)
    have hnn := q1 hG (t - tStar)
    have hGinv := Matrix.posDef_inv_iff.mpr hG
    have hsq : (quadNormSq Gamma (t - tStar)) ^ 2 ≤
        (Real.sqrt (quadNormSq Gamma⁻¹ (expQuadGrad lam theta alpha Gamma t)) *
          Real.sqrt (quadNormSq Gamma (t - tStar))) ^ 2 :=
      pow_le_pow_left₀ hnn hle2 2
    rw [mul_pow, Real.sq_sqrt (q1 hGinv _), Real.sq_sqrt hnn] at hsq
    by_cases h0 : quadNormSq Gamma (t - tStar) = 0
    · rw [h0]; exact q1 hGinv _
    · have hpos : 0 < quadNormSq Gamma (t - tStar) := lt_of_le_of_ne hnn (Ne.symm h0)
      nlinarith
  · dsimp only
    set t0 := Gamma⁻¹ *ᵥ alpha
    have hmax := (q2 lam theta alpha Gamma hlam hG tStar).mp hgrad t0
    have hsum_nn : 0 ≤ ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) tStar) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _))
    have hcs1 := q3 alpha Gamma hG tStar
    have hcs0 := q3 alpha Gamma hG t0
    have h1 : expQuadObj lam theta alpha Gamma tStar ≤
        (1 / 2 : ℝ) * quadNormSq Gamma⁻¹ alpha - (1 / 2 : ℝ) * quadNormSq Gamma (tStar - t0) := by
      simp only [expQuadObj, quadNormSq] at hcs1 ⊢
      linarith
    have h0 : expQuadObj lam theta alpha Gamma t0 =
        (1 / 2 : ℝ) * quadNormSq Gamma⁻¹ alpha -
          ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t0) := by
      have hq0 : quadNormSq Gamma (t0 - Gamma⁻¹ *ᵥ alpha) = 0 := by simp [t0, quadNormSq]
      simp only [expQuadObj, quadNormSq] at hcs0 hq0 ⊢
      linarith
    linarith

/-! ### Section 2: Principal Branch of Lambert W and Exact n = 1 Maximizer -/

private lemma q9 : StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hexp_lt : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h1 : a * Real.exp a ≤ a * Real.exp b :=
    mul_le_mul_of_nonneg_left (le_of_lt hexp_lt) ha0
  have h2 : a * Real.exp b < b * Real.exp b :=
    mul_lt_mul_of_pos_right hab (Real.exp_pos b)
  exact lt_of_le_of_lt h1 h2

private lemma q13 : Set.SurjOn (fun w : ℝ => w * Real.exp w) (Set.Ici 0) (Set.Ici 0) := by
  intro z hz
  have hz0 : 0 ≤ z := hz
  have hcont : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc 0 z) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hmem : z ∈ Set.Icc (0 * Real.exp 0) (z * Real.exp z) := by
    refine ⟨by simpa using hz0, ?_⟩
    have h1 : 1 ≤ Real.exp z := Real.one_le_exp hz0
    nlinarith
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc hz0 hcont hmem
  exact ⟨w, hw.1, hweq⟩

private lemma q8 :
    (∀ z : ℝ, 0 ≤ z → 0 ≤ lambertW z ∧ lambertW z * Real.exp (lambertW z) = z) ∧
    (∀ z w : ℝ, 0 ≤ z → 0 ≤ w → w * Real.exp w = z → w = lambertW z) ∧
    StrictMonoOn lambertW (Set.Ici 0) := by
  have hspec : ∀ z : ℝ, 0 ≤ z → 0 ≤ lambertW z ∧ lambertW z * Real.exp (lambertW z) = z := by
    intro z hz
    simp only [lambertW, if_pos hz]
    have hex : ∃ w ∈ Set.Ici (0 : ℝ), w * Real.exp w = z := q13 hz
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have huniq : ∀ z w : ℝ, 0 ≤ z → 0 ≤ w → w * Real.exp w = z → w = lambertW z := by
    intro z w hz hw hweq
    have hs := hspec z hz
    exact q9.injOn hw hs.1 (hweq.trans hs.2.symm)
  have hmono : StrictMonoOn lambertW (Set.Ici 0) := by
    intro z₁ hz₁ z₂ hz₂ hlt
    have hs1 := hspec z₁ hz₁
    have hs2 := hspec z₂ hz₂
    by_contra hge
    push Not at hge
    have hle : lambertW z₂ * Real.exp (lambertW z₂) ≤ lambertW z₁ * Real.exp (lambertW z₁) :=
      q9.monotoneOn hs2.1 hs1.1 hge
    linarith
  exact ⟨hspec, huniq, hmono⟩

private lemma z6 {d : ℕ}
    (lam : ℝ) (theta alpha : Fin d → ℝ) (Gamma : Mxd d)
    (hlam : 0 ≤ lam) (hG : Gamma.PosDef) :
    let tTilde := lambertWMaximizer lam theta alpha Gamma
    expQuadGrad (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma tTilde = 0 ∧
    ∀ t : Fin d → ℝ,
      expQuadObj (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma t ≤
        expQuadObj (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma tTilde := by
  dsimp only
  set t0 := Gamma⁻¹ *ᵥ alpha
  set s := dotProduct theta (Gamma⁻¹ *ᵥ theta)
  have hGu : IsUnit Gamma.det := v2 hG
  have hGinv : Gamma⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hG
  have hGt0 : Gamma *ᵥ t0 = alpha := by
    simp only [t0, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  have hGtheta : Gamma *ᵥ (Gamma⁻¹ *ᵥ theta) = theta := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  have hgrad0 : expQuadGrad (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma
      (lambertWMaximizer lam theta alpha Gamma) = 0 := by
    change expQuadGrad (fun _ : Fin 1 => lam) (fun _ : Fin 1 => theta) alpha Gamma
      (if s = 0 then t0
       else t0 - (lambertW (lam * s * Real.exp (dotProduct theta t0)) / s) • (Gamma⁻¹ *ᵥ theta)) = 0
    split_ifs with hs0
    · have htheta0 : theta = 0 := (v3 hGinv).mp hs0
      simp [expQuadGrad, hGt0, htheta0]
    · have hs_pos : 0 < s := lt_of_le_of_ne (q1 hGinv theta) (Ne.symm hs0)
      set z := lam * s * Real.exp (dotProduct theta t0)
      have hz_nn : 0 ≤ z := mul_nonneg (mul_nonneg hlam (le_of_lt hs_pos)) (le_of_lt (Real.exp_pos _))
      have hw := q8.1 z hz_nn
      set w := lambertW z
      have hdot : dotProduct theta (t0 - (w / s) • (Gamma⁻¹ *ᵥ theta)) = dotProduct theta t0 - w := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hsne : s ≠ 0 := ne_of_gt hs_pos
        change dotProduct theta t0 - w / s * s = dotProduct theta t0 - w
        rw [div_mul_cancel₀ _ hsne]
      have hexp_eq : lam * Real.exp (dotProduct theta t0 - w) = w / s := by
        have hsne : s ≠ 0 := ne_of_gt hs_pos
        have hexp_ne : Real.exp w ≠ 0 := ne_of_gt (Real.exp_pos w)
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
        have hweq : w * Real.exp w = lam * s * Real.exp (dotProduct theta t0) := hw.2
        field_simp
        linarith
      simp only [expQuadGrad, Fin.sum_univ_one, Matrix.mulVec_sub, Matrix.mulVec_smul,
        hGt0, hGtheta, hdot, hexp_eq]
      abel
  exact ⟨hgrad0, (q2 _ _ _ _ (fun _ => hlam) hG _).mp hgrad0⟩

/-! ### Section 3: Exact Fenchel/Gibbs Duality and Multi-Term Warm Starts -/

private lemma z12 {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) (h0 : l = 0 → u = 0) (r : ℝ) :
    u * r - gibbsTerm l u ≤ l * Real.exp r := by
  by_cases hu0 : u = 0
  · simp only [hu0, gibbsTerm, if_true, zero_mul, sub_zero]
    exact mul_nonneg hl (le_of_lt (Real.exp_pos r))
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hl_ne : l ≠ 0 := fun h => hu0 (h0 h)
    have hl_pos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl_ne)
    simp only [gibbsTerm, if_neg hu0]
    have h1 : (r - Real.log (u / l)) + 1 ≤ Real.exp (r - Real.log (u / l)) :=
      Real.add_one_le_exp (r - Real.log (u / l))
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hu_pos)
    have h3 : u * Real.exp (r - Real.log (u / l)) = l * Real.exp r := by
      rw [Real.exp_sub, Real.exp_log (div_pos hu_pos hl_pos)]
      field_simp
    linarith

private lemma z8 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d) (tStar : Fin d → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef)
    (hgrad : expQuadGrad lam theta alpha Gamma tStar = 0) :
    (∀ (t : Fin d → ℝ) (u : Fin n → ℝ),
      (∀ i, 0 ≤ u i ∧ (lam i = 0 → u i = 0)) →
      expQuadObj lam theta alpha Gamma t ≤ expQuadDual lam theta alpha Gamma u ∧
      quadNormSq Gamma (t - tStar) ≤
        2 * (expQuadDual lam theta alpha Gamma u - expQuadObj lam theta alpha Gamma t)) ∧
    (∃ uStar : Fin n → ℝ,
      (∀ i, 0 ≤ uStar i ∧ (lam i = 0 → uStar i = 0)) ∧
      expQuadDual lam theta alpha Gamma uStar = expQuadObj lam theta alpha Gamma tStar) ∧
    (∀ j : Fin n,
      let tj := lambertWMaximizer (lam j) (theta j) alpha Gamma
      let hj : (Fin d → ℝ) → ℝ := fun t =>
        -(lam j * Real.exp (dotProduct (theta j) t)) + dotProduct alpha t -
          (1 / 2 : ℝ) * dotProduct t (Gamma *ᵥ t)
      expQuadObj lam theta alpha Gamma tj ≤ expQuadObj lam theta alpha Gamma tStar ∧
      expQuadObj lam theta alpha Gamma tStar ≤ hj tj ∧
      quadNormSq Gamma (tj - tStar) ≤
        2 * ∑ i ∈ Finset.univ.erase j, lam i * Real.exp (dotProduct (theta i) tj)) := by
  have hweak : ∀ (t : Fin d → ℝ) (u : Fin n → ℝ),
      (∀ i, 0 ≤ u i ∧ (lam i = 0 → u i = 0)) →
      expQuadObj lam theta alpha Gamma t ≤ expQuadDual lam theta alpha Gamma u := by
    intro t u hu
    have hsum_le :
        ∑ i : Fin n, (u i * dotProduct (theta i) t - gibbsTerm (lam i) (u i)) ≤
          ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t) :=
      Finset.sum_le_sum fun i _ => z12 (hlam i) (hu i).1 (hu i).2 (dotProduct (theta i) t)
    have hquad_le :
        dotProduct (alpha - ∑ i : Fin n, u i • theta i) t - (1 / 2 : ℝ) * quadNormSq Gamma t ≤
          (1 / 2 : ℝ) * quadNormSq Gamma⁻¹ (alpha - ∑ i : Fin n, u i • theta i) := by
      rw [q3 _ Gamma hG t]
      linarith [q1 hG (t - Gamma⁻¹ *ᵥ (alpha - ∑ i : Fin n, u i • theta i))]
    have hdot_exp :
        dotProduct (alpha - ∑ i : Fin n, u i • theta i) t =
          dotProduct alpha t - ∑ i : Fin n, u i * dotProduct (theta i) t := by
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_sub_distrib] at hsum_le
    rw [hdot_exp] at hquad_le
    simp only [expQuadObj, expQuadDual]
    change -(∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t)) +
      dotProduct alpha t - (1 / 2 : ℝ) * quadNormSq Gamma t ≤ _
    linarith
  refine ⟨fun t u hu => ⟨hweak t u hu, ?_⟩, ?_, ?_⟩
  · have hsc := v1 lam theta alpha Gamma hlam hG t tStar
    rw [hgrad, zero_dotProduct, add_zero] at hsc
    have hw := hweak tStar u hu
    linarith
  · let uStar : Fin n → ℝ := fun i => lam i * Real.exp (dotProduct (theta i) tStar)
    have huStar : ∀ i, 0 ≤ uStar i ∧ (lam i = 0 → uStar i = 0) := fun i =>
      ⟨mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _)), fun h0 => by simp [uStar, h0]⟩
    refine ⟨uStar, huStar, ?_⟩
    have hvec : alpha - ∑ i : Fin n, uStar i • theta i = Gamma *ᵥ tStar := by
      have h : alpha - Gamma *ᵥ tStar - ∑ i : Fin n, uStar i • theta i = 0 := hgrad
      have : alpha - ∑ i : Fin n, uStar i • theta i - Gamma *ᵥ tStar = 0 := by
        convert h using 1
        abel
      exact sub_eq_zero.mp this
    have hGu : IsUnit Gamma.det := v2 hG
    have hq : quadNormSq Gamma⁻¹ (alpha - ∑ i : Fin n, uStar i • theta i) =
        quadNormSq Gamma tStar := by
      rw [hvec]
      simp only [quadNormSq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec,
        dotProduct_comm]
    have hgibbs : ∑ i : Fin n, gibbsTerm (lam i) (uStar i) =
        (∑ i : Fin n, uStar i * dotProduct (theta i) tStar) -
          ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) tStar) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hli : lam i = 0
      · simp [uStar, gibbsTerm, hli]
      · have hu_ne : uStar i ≠ 0 := mul_ne_zero hli (ne_of_gt (Real.exp_pos _))
        simp only [gibbsTerm, if_neg hu_ne]
        have hdiv : uStar i / lam i = Real.exp (dotProduct (theta i) tStar) := by
          simp only [uStar, mul_div_cancel_left₀ _ hli]
        rw [hdiv, Real.log_exp]
        simp only [uStar]
        ring
    have hdot_u : ∑ i : Fin n, uStar i * dotProduct (theta i) tStar =
        dotProduct alpha tStar - quadNormSq Gamma tStar := by
      have h := congrArg (fun v => dotProduct v tStar) hvec
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] at h
      have hsym : dotProduct (Gamma *ᵥ tStar) tStar = quadNormSq Gamma tStar := by
        simp only [quadNormSq, dotProduct_comm]
      rw [hsym] at h
      linarith
    simp only [expQuadDual, expQuadObj, hq, hgibbs, hdot_u]
    change _ = -(∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) tStar)) +
      dotProduct alpha tStar - (1 / 2 : ℝ) * quadNormSq Gamma tStar
    linarith
  · intro j
    dsimp only
    set tj := lambertWMaximizer (lam j) (theta j) alpha Gamma
    have hmax := (q2 lam theta alpha Gamma hlam hG tStar).mp hgrad tj
    have hj_max := (z6 (lam j) (theta j) alpha Gamma (hlam j) hG).2 tStar
    have hle_hj : ∀ t : Fin d → ℝ,
        expQuadObj lam theta alpha Gamma t ≤
          -(lam j * Real.exp (dotProduct (theta j) t)) + dotProduct alpha t -
            (1 / 2 : ℝ) * dotProduct t (Gamma *ᵥ t) := by
      intro t
      have hsingle : lam j * Real.exp (dotProduct (theta j) t) ≤
          ∑ i : Fin n, lam i * Real.exp (dotProduct (theta i) t) :=
        Finset.single_le_sum (f := fun i => lam i * Real.exp (dotProduct (theta i) t))
          (fun i _ => mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ j)
      simp only [expQuadObj]
      linarith
    have hup : expQuadObj lam theta alpha Gamma tStar ≤
        -(lam j * Real.exp (dotProduct (theta j) tj)) + dotProduct alpha tj -
          (1 / 2 : ℝ) * dotProduct tj (Gamma *ᵥ tj) := by
      refine le_trans (hle_hj tStar) ?_
      simpa [expQuadObj, Fin.sum_univ_one] using hj_max
    have hsc := v1 lam theta alpha Gamma hlam hG tj tStar
    rw [hgrad, zero_dotProduct, add_zero] at hsc
    have hdiff : (-(lam j * Real.exp (dotProduct (theta j) tj)) + dotProduct alpha tj -
          (1 / 2 : ℝ) * dotProduct tj (Gamma *ᵥ tj)) -
          expQuadObj lam theta alpha Gamma tj =
        ∑ i ∈ Finset.univ.erase j, lam i * Real.exp (dotProduct (theta i) tj) := by
      simp only [expQuadObj]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i => lam i * Real.exp (dotProduct (theta i) tj)) (Finset.mem_univ j)
      linarith
    refine ⟨hmax, hup, ?_⟩
    linarith

/-! ### Section 4a: Global Monotone 1D Newton-Raphson Convergence -/

private lemma q5 {n : ℕ}
    (lam theta : Fin n → ℝ) (alpha gamma t : ℝ) :
    HasDerivAt (expQuadGrad1D lam theta alpha gamma)
      (-(expQuadNegHess1D lam theta gamma t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => alpha - gamma * s) (-gamma) t := by
    have := ((hasDerivAt_id t).const_mul gamma).const_sub alpha
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => ∑ i : Fin n, lam i * theta i * Real.exp (theta i * s))
      (∑ i : Fin n, lam i * (theta i) ^ 2 * Real.exp (theta i * t)) t := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun s : ℝ => lam i * theta i * Real.exp (theta i * s))
          (lam i * (theta i) ^ 2 * Real.exp (theta i * t)) t := by
      intro i _
      have hlin : HasDerivAt (fun s : ℝ => theta i * s) (theta i) t := by
        simpa using (hasDerivAt_id t).const_mul (theta i)
      have hexp := (q6 hlin (Real.hasDerivAt_exp (theta i * t))).const_mul
        (lam i * theta i)
      exact z1 hexp (by ring)
    simpa using HasDerivAt.fun_sum hterm
  have h3 := h1.fun_sub h2
  simp only [expQuadNegHess1D]
  rw [show -(gamma + ∑ i : Fin n, lam i * (theta i) ^ 2 * Real.exp (theta i * t)) =
      -gamma - ∑ i : Fin n, lam i * (theta i) ^ 2 * Real.exp (theta i * t) by ring]
  exact h3

private lemma q4 {n : ℕ}
    (lam theta : Fin n → ℝ) (gamma t : ℝ) :
    HasDerivAt (expQuadNegHess1D lam theta gamma)
      (∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * t)) t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun s : ℝ => lam i * (theta i) ^ 2 * Real.exp (theta i * s))
        (lam i * (theta i) ^ 3 * Real.exp (theta i * t)) t := by
    intro i _
    have hlin : HasDerivAt (fun s : ℝ => theta i * s) (theta i) t := by
      simpa using (hasDerivAt_id t).const_mul (theta i)
    have hexp := (q6 hlin (Real.hasDerivAt_exp (theta i * t))).const_mul
      (lam i * (theta i) ^ 2)
    exact z1 hexp (by ring)
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin n, lam i * (theta i) ^ 2 * Real.exp (theta i * s))
      (∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * t)) t := by
    simpa using HasDerivAt.fun_sum hterm
  exact hsum.const_add gamma

private lemma q10 {n : ℕ}
    (lam theta : Fin n → ℝ) (alpha gamma tStar : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (htheta : ∀ i, 0 ≤ theta i) (hgamma : 0 < gamma)
    (hgrad0 : expQuadGrad1D lam theta alpha gamma tStar = 0) :
    tStar ≤ alpha / gamma ∧
    ∀ t0 : ℝ, tStar ≤ t0 →
      let seq : ℕ → ℝ := fun k => (newtonStep1D lam theta alpha gamma)^[k] t0
      let M3 : ℝ := ∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * t0)
      (∀ k : ℕ, tStar ≤ seq (k + 1) ∧ seq (k + 1) ≤ seq k) ∧
      (∀ k : ℕ, seq (k + 1) - tStar ≤ (M3 / (2 * gamma)) * (seq k - tStar) ^ 2) ∧
      Tendsto seq atTop (nhds tStar) := by
  set g := expQuadGrad1D lam theta alpha gamma
  set H := expQuadNegHess1D lam theta gamma
  have hH_ge : ∀ t : ℝ, gamma ≤ H t := fun t => by
    simp only [H, expQuadNegHess1D]
    have hnn : 0 ≤ ∑ i : Fin n, lam i * (theta i) ^ 2 * Real.exp (theta i * t) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hlam i) (sq_nonneg _)) (le_of_lt (Real.exp_pos _))
    linarith
  have hH_pos : ∀ t : ℝ, 0 < H t := fun t => lt_of_lt_of_le hgamma (hH_ge t)
  have hg_strictAnti : StrictAnti g := by
    refine strictAnti_of_deriv_neg fun t => ?_
    rw [(q5 lam theta alpha gamma t).deriv]
    linarith [hH_pos t]
  have hH_mono : Monotone H := by
    refine monotone_of_deriv_nonneg (fun t => (q4 lam theta gamma t).differentiableAt)
      fun t => ?_
    rw [(q4 lam theta gamma t).deriv]
    refine Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hlam i) (pow_nonneg (htheta i) 3)) (le_of_lt (Real.exp_pos _))
  have htStar_le : tStar ≤ alpha / gamma := by
    have hg_ag : g (alpha / gamma) ≤ 0 := by
      simp only [g, expQuadGrad1D]
      have h1 : alpha - gamma * (alpha / gamma) = 0 := by
        rw [mul_div_cancel₀ _ (ne_of_gt hgamma), sub_self]
      have h2 : 0 ≤ ∑ i : Fin n, lam i * theta i * Real.exp (theta i * (alpha / gamma)) :=
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (hlam i) (htheta i)) (le_of_lt (Real.exp_pos _))
      linarith
    by_contra hgt
    push Not at hgt
    have := hg_strictAnti hgt
    linarith
  refine ⟨htStar_le, fun t0 ht0 => ?_⟩
  dsimp only
  set seq : ℕ → ℝ := fun k => (newtonStep1D lam theta alpha gamma)^[k] t0
  set M3 : ℝ := ∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * t0)
  have hstep : ∀ t : ℝ, tStar ≤ t → t ≤ t0 →
      tStar ≤ newtonStep1D lam theta alpha gamma t ∧
      newtonStep1D lam theta alpha gamma t ≤ t ∧
      newtonStep1D lam theta alpha gamma t - tStar ≤ (M3 / (2 * gamma)) * (t - tStar) ^ 2 := by
    intro t ht_ge ht_le
    have hg_nonpos : g t ≤ 0 := by
      rw [← hgrad0]
      exact hg_strictAnti.antitone ht_ge
    have hstep_le : newtonStep1D lam theta alpha gamma t ≤ t := by
      simp only [newtonStep1D]
      have hdiv : g t / H t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hg_nonpos (le_of_lt (hH_pos t))
      linarith
    -- Concavity of g on [tStar, t]: g(s) - g(t) + H(t) * (s - t) is non-decreasing on [tStar, t]
    have hconc : g tStar ≤ g t - H t * (tStar - t) := by
      let φ : ℝ → ℝ := fun s => g s - g t + H t * (s - t)
      have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (-H s + H t) s := fun s => by
        have hd := ((q5 lam theta alpha gamma s).sub_const (g t)).fun_add
          (((hasDerivAt_id' s).sub_const t).const_mul (H t))
        exact z1 hd (by ring)
      have hφ_mono : MonotoneOn φ (Set.Icc tStar t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc tStar t)
          (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hφ_deriv s).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        intro s hs
        rw [(hφ_deriv s).deriv]
        have := hH_mono (le_of_lt hs.2)
        linarith
      have h0 := hφ_mono (Set.left_mem_Icc.mpr ht_ge) (Set.right_mem_Icc.mpr ht_ge) ht_ge
      simp only [φ, sub_self, mul_zero, add_zero] at h0
      linarith
    have hstep_ge : tStar ≤ newtonStep1D lam theta alpha gamma t := by
      simp only [newtonStep1D]
      rw [hgrad0] at hconc
      have hdiv : -(t - tStar) ≤ g t / H t := by
        rw [le_div_iff₀ (hH_pos t)]
        linarith
      linarith
    -- Quadratic error bound via H(t) - H(s) ≤ M3 * (t - s) for s ∈ [tStar, t]
    have hH_lip : ∀ s ∈ Set.Icc tStar t, H t - H s ≤ M3 * (t - s) := by
      intro s hs
      let ψ : ℝ → ℝ := fun r => H r - M3 * r
      have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ
          ((∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * r)) - M3) r := fun r => by
        have hd := (q4 lam theta gamma r).fun_sub
          ((hasDerivAt_id' r).const_mul M3)
        exact z1 hd (by ring)
      have hψ_anti : AntitoneOn ψ (Set.Icc s t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
          (fun r _ => (hψ_deriv r).continuousAt.continuousWithinAt)
          (fun r _ => (hψ_deriv r).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        intro r hr
        rw [(hψ_deriv r).deriv]
        have hr_le : r ≤ t0 := le_trans (le_of_lt hr.2) ht_le
        have hsum_le : ∑ i : Fin n, lam i * (theta i) ^ 3 * Real.exp (theta i * r) ≤ M3 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (mul_nonneg (hlam i) (pow_nonneg (htheta i) 3))
          exact mul_le_mul_of_nonneg_left hr_le (htheta i)
        linarith
      have h0 := hψ_anti (Set.left_mem_Icc.mpr hs.2) (Set.right_mem_Icc.mpr hs.2) hs.2
      simp only [ψ] at h0
      linarith
    have htaylor : g t + H t * (t - tStar) ≤ (M3 / 2) * (t - tStar) ^ 2 := by
      let χ : ℝ → ℝ := fun s => g s - g t + H t * (s - t) + (M3 / 2) * (s - t) ^ 2
      have hχ_deriv : ∀ s : ℝ, HasDerivAt χ (-H s + H t + M3 * (s - t)) s := fun s => by
        have hd1 := ((q5 lam theta alpha gamma s).sub_const (g t)).fun_add
          (((hasDerivAt_id' s).sub_const t).const_mul (H t))
        have hd2 := (q6 ((hasDerivAt_id' s).sub_const t)
          (hasDerivAt_pow 2 (s - t))).const_mul (M3 / 2)
        exact z1 (hd1.fun_add hd2) (by ring)
      have hχ_anti : AntitoneOn χ (Set.Icc tStar t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc tStar t)
          (fun s _ => (hχ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hχ_deriv s).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        intro s hs
        rw [(hχ_deriv s).deriv]
        have hlip := hH_lip s (Set.Ioo_subset_Icc_self hs)
        linarith
      have h0 := hχ_anti (Set.left_mem_Icc.mpr ht_ge) (Set.right_mem_Icc.mpr ht_ge) ht_ge
      simp only [χ, hgrad0, sub_self, mul_zero, add_zero, zero_pow two_ne_zero] at h0
      nlinarith
    have hquad : newtonStep1D lam theta alpha gamma t - tStar ≤ (M3 / (2 * gamma)) * (t - tStar) ^ 2 := by
      simp only [newtonStep1D]
      have hnum : t + g t / H t - tStar = (g t + H t * (t - tStar)) / H t := by
        have hHne : H t ≠ 0 := ne_of_gt (hH_pos t)
        field_simp
        ring
      rw [hnum]
      have hM3_nn : 0 ≤ M3 := Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hlam i) (pow_nonneg (htheta i) 3)) (le_of_lt (Real.exp_pos _))
      have h1 : (g t + H t * (t - tStar)) / H t ≤ ((M3 / 2) * (t - tStar) ^ 2) / H t :=
        div_le_div_of_nonneg_right htaylor (le_of_lt (hH_pos t))
      have h2 : ((M3 / 2) * (t - tStar) ^ 2) / H t ≤ ((M3 / 2) * (t - tStar) ^ 2) / gamma :=
        div_le_div_of_nonneg_left (mul_nonneg (div_nonneg hM3_nn two_pos.le) (sq_nonneg _))
          hgamma (hH_ge t)
      have h3 : ((M3 / 2) * (t - tStar) ^ 2) / gamma = (M3 / (2 * gamma)) * (t - tStar) ^ 2 := by
        field_simp
      linarith
    exact ⟨hstep_ge, hstep_le, hquad⟩
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = newtonStep1D lam theta alpha gamma (seq k) := fun k =>
    Function.iterate_succ_apply' (newtonStep1D lam theta alpha gamma) k t0
  have hinv : ∀ k : ℕ, tStar ≤ seq k ∧ seq k ≤ t0 := by
    intro k
    induction k with
    | zero => exact ⟨ht0, le_rfl⟩
    | succ k ih =>
      rw [hseq_succ k]
      have hs := hstep (seq k) ih.1 ih.2
      exact ⟨hs.1, le_trans hs.2.1 ih.2⟩
  have hmono_k : ∀ k : ℕ, tStar ≤ seq (k + 1) ∧ seq (k + 1) ≤ seq k := by
    intro k
    rw [hseq_succ k]
    have hs := hstep (seq k) (hinv k).1 (hinv k).2
    exact ⟨hs.1, hs.2.1⟩
  have hquad_k : ∀ k : ℕ, seq (k + 1) - tStar ≤ (M3 / (2 * gamma)) * (seq k - tStar) ^ 2 := by
    intro k
    rw [hseq_succ k]
    exact (hstep (seq k) (hinv k).1 (hinv k).2).2.2
  have htend : Tendsto seq atTop (nhds tStar) := by
    have hanti : Antitone seq := antitone_nat_of_succ_le fun k => (hmono_k k).2
    have hbdd : BddBelow (Set.range seq) := ⟨tStar, by rintro _ ⟨k, rfl⟩; exact (hinv k).1⟩
    set L := ⨅ k, seq k
    have hL_tend : Tendsto seq atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
    have hN_cont : Continuous (newtonStep1D lam theta alpha gamma) := by
      have hg_cont : Continuous g := by unfold g expQuadGrad1D; fun_prop
      have hH_cont : Continuous H := by unfold H expQuadNegHess1D; fun_prop
      exact continuous_id.add (hg_cont.div hH_cont fun t => ne_of_gt (hH_pos t))
    have h1 : Tendsto (fun k => newtonStep1D lam theta alpha gamma (seq k)) atTop
        (nhds (newtonStep1D lam theta alpha gamma L)) := (hN_cont.tendsto L).comp hL_tend
    have h2 : Tendsto (fun k => newtonStep1D lam theta alpha gamma (seq k)) atTop (nhds L) := by
      have := (tendsto_add_atTop_iff_nat 1).mpr hL_tend
      exact this.congr fun k => hseq_succ k
    have hfix : newtonStep1D lam theta alpha gamma L = L := tendsto_nhds_unique h1 h2
    have hgL : g L = 0 := by
      simp only [newtonStep1D] at hfix
      have hdiv0 : g L / H L = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt (hH_pos L))
    have hLeq : L = tStar := hg_strictAnti.injective (hgL.trans hgrad0.symm)
    rwa [hLeq] at hL_tend
  exact ⟨hmono_k, hquad_k, htend⟩

/-! ### Section 4b: Explicit Local Quadratic Newton-Raphson Convergence in ℝ^d -/

private lemma z11 (u : ℝ) :
    0 ≤ 1 - Real.exp u + u * Real.exp u ∧
    1 - Real.exp u + u * Real.exp u ≤ (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := by
  have hnn : 0 ≤ 1 - Real.exp u + u * Real.exp u := by
    have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos u))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  refine ⟨hnn, ?_⟩
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let f : ℝ → ℝ := fun s => (1 / 2 : ℝ) * s ^ 2 * Real.exp s - (1 - Real.exp s + s * Real.exp s)
    have hf_deriv : ∀ s : ℝ, HasDerivAt f ((1 / 2 : ℝ) * s ^ 2 * Real.exp s) s := fun s => by
      have h1 := ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).fun_mul (Real.hasDerivAt_exp s)
      have h2 := ((hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_exp s)).fun_add
        ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_exp s))
      exact z1 (h1.fun_sub h2) (by ring)
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Ici]
      intro s _
      rw [(hf_deriv s).deriv]
      positivity
    have h0 := hf_mono Set.self_mem_Ici hu hu
    simp only [f, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero, sub_self, add_zero] at h0
    linarith
  · have hhalf : 1 - Real.exp u + u * Real.exp u ≤ (1 / 2 : ℝ) * u ^ 2 := by
      let f : ℝ → ℝ := fun s => (1 / 2 : ℝ) * s ^ 2 - (1 - Real.exp s + s * Real.exp s)
      have hf_deriv : ∀ s : ℝ, HasDerivAt f (s * (1 - Real.exp s)) s := fun s => by
        have h1 := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
        have h2 := ((hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_exp s)).fun_add
          ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_exp s))
        exact z1 (h1.fun_sub h2) (by ring)
      have hf_anti : AntitoneOn f (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Iic]
        intro s hs
        rw [(hf_deriv s).deriv]
        have hs0 : s ≤ 0 := le_of_lt hs
        have hexp1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs0
        exact mul_nonpos_of_nonpos_of_nonneg hs0 (by linarith)
      have h0 := hf_anti hu Set.self_mem_Iic hu
      simp only [f, zero_pow two_ne_zero, mul_zero, zero_mul, Real.exp_zero, sub_self, add_zero] at h0
      linarith
    have hexp_ge : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    have hnn_sq : 0 ≤ (1 / 2 : ℝ) * u ^ 2 := by positivity
    calc 1 - Real.exp u + u * Real.exp u
        ≤ (1 / 2 : ℝ) * u ^ 2 := hhalf
      _ = (1 / 2 : ℝ) * u ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := mul_le_mul_of_nonneg_left hexp_ge hnn_sq

private lemma v11 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef)
    {tStar : Fin d → ℝ} (hgrad : expQuadGrad lam theta alpha Gamma tStar = 0) (t : Fin d → ℝ) :
    expQuadNegHess lam theta Gamma t *ᵥ (newtonStep lam theta alpha Gamma t - tStar) =
      ∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) tStar) *
        (1 - Real.exp (dotProduct (theta i) (t - tStar)) +
          dotProduct (theta i) (t - tStar) * Real.exp (dotProduct (theta i) (t - tStar)))) •
        theta i := by
  set H := expQuadNegHess lam theta Gamma t
  have hH_pd : H.PosDef := z5 lam theta Gamma hlam hG t
  have hHu : IsUnit H.det := v2 hH_pd
  have hstep_sub : newtonStep lam theta alpha Gamma t - tStar =
      (t - tStar) + H⁻¹ *ᵥ expQuadGrad lam theta alpha Gamma t := by
    simp only [newtonStep, H]
    abel
  rw [hstep_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu,
    Matrix.one_mulVec]
  have hsub0 : H *ᵥ (t - tStar) + expQuadGrad lam theta alpha Gamma t =
      H *ᵥ (t - tStar) + (expQuadGrad lam theta alpha Gamma t -
        expQuadGrad lam theta alpha Gamma tStar) := by
    rw [hgrad, sub_zero]
  rw [hsub0]
  have hH_mul : H *ᵥ (t - tStar) =
      Gamma *ᵥ (t - tStar) +
        ∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) t) *
          dotProduct (theta i) (t - tStar)) • theta i := by
    simp only [H, expQuadNegHess, Matrix.add_mulVec, Matrix.sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hH_mul]
  have hgrad_diff :
      expQuadGrad lam theta alpha Gamma t - expQuadGrad lam theta alpha Gamma tStar =
        -(Gamma *ᵥ (t - tStar)) +
          ∑ i : Fin n, (lam i * (Real.exp (dotProduct (theta i) tStar) -
            Real.exp (dotProduct (theta i) t))) • theta i := by
    simp only [expQuadGrad, Matrix.mulVec_sub]
    have hsum :
        (∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) tStar)) • theta i) -
          (∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) t)) • theta i) =
        ∑ i : Fin n, (lam i * (Real.exp (dotProduct (theta i) tStar) -
          Real.exp (dotProduct (theta i) t))) • theta i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      ring
    rw [← hsum]
    abel
  rw [hgrad_diff]
  have hcancel :
      Gamma *ᵥ (t - tStar) +
        (∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) t) *
          dotProduct (theta i) (t - tStar)) • theta i) +
        (-(Gamma *ᵥ (t - tStar)) +
          ∑ i : Fin n, (lam i * (Real.exp (dotProduct (theta i) tStar) -
            Real.exp (dotProduct (theta i) t))) • theta i) =
      ∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) t) * dotProduct (theta i) (t - tStar) +
        lam i * (Real.exp (dotProduct (theta i) tStar) -
          Real.exp (dotProduct (theta i) t))) • theta i := by
    rw [show Gamma *ᵥ (t - tStar) + _ + (-(Gamma *ᵥ (t - tStar)) + _) =
        (∑ i : Fin n, (lam i * Real.exp (dotProduct (theta i) t) *
          dotProduct (theta i) (t - tStar)) • theta i) +
        (∑ i : Fin n, (lam i * (Real.exp (dotProduct (theta i) tStar) -
          Real.exp (dotProduct (theta i) t))) • theta i) by abel]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [← add_smul]
  rw [hcancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hexp_split : Real.exp (dotProduct (theta i) t) =
      Real.exp (dotProduct (theta i) tStar) * Real.exp (dotProduct (theta i) (t - tStar)) := by
    rw [← Real.exp_add, dotProduct_sub]
    congr 1
    ring
  rw [hexp_split]
  ring

private lemma v9 {d n : ℕ}
    (lam : Fin n → ℝ) (theta : Fin n → Fin d → ℝ)
    (alpha : Fin d → ℝ) (Gamma : Mxd d) (tStar : Fin d → ℝ) (R : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hG : Gamma.PosDef)
    (hgrad : expQuadGrad lam theta alpha Gamma tStar = 0) (_hR : 0 < R) :
    let K : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n,
      lam i * Real.exp (dotProduct (theta i) tStar +
        R * Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) *
        (Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) ^ 3
    (∀ t : Fin d → ℝ, Real.sqrt (quadNormSq Gamma (t - tStar)) ≤ R →
      Real.sqrt (quadNormSq Gamma (newtonStep lam theta alpha Gamma t - tStar)) ≤
        K * quadNormSq Gamma (t - tStar)) ∧
    (∀ t0 : Fin d → ℝ,
      Real.sqrt (quadNormSq Gamma (t0 - tStar)) ≤ min R (1 / (2 * (K + 1))) →
      let seq : ℕ → Fin d → ℝ := fun k => (newtonStep lam theta alpha Gamma)^[k] t0
      (∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq (k + 1) - tStar)) ≤
        K * quadNormSq Gamma (seq k - tStar)) ∧
      (∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq k - tStar)) ≤
        ((1 / 2 : ℝ) ^ (2 ^ k - 1)) * Real.sqrt (quadNormSq Gamma (t0 - tStar))) ∧
      Tendsto seq atTop (nhds tStar)) := by
  dsimp only
  set K : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n,
    lam i * Real.exp (dotProduct (theta i) tStar +
      R * Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) *
      (Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) ^ 3
  have hK_nn : 0 ≤ K := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _)))
      (pow_nonneg (Real.sqrt_nonneg _) 3)
  have hGinv : Gamma⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hG
  have hstep_bd : ∀ t : Fin d → ℝ, Real.sqrt (quadNormSq Gamma (t - tStar)) ≤ R →
      Real.sqrt (quadNormSq Gamma (newtonStep lam theta alpha Gamma t - tStar)) ≤
        K * quadNormSq Gamma (t - tStar) := by
    intro t htR
    set H := expQuadNegHess lam theta Gamma t
    set e := newtonStep lam theta alpha Gamma t - tStar
    set Δ := t - tStar
    have hH_pd : H.PosDef := z5 lam theta Gamma hlam hG t
    have hHG : (H - Gamma).PosSemidef := z4 lam theta Gamma hlam t
    have hHu : IsUnit H.det := v2 hH_pd
    have hq_le1 : quadNormSq Gamma e ≤ quadNormSq H e := by
      have h := hHG.dotProduct_mulVec_nonneg e
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
      exact h
    have hq_eq : quadNormSq H e = quadNormSq H⁻¹ (H *ᵥ e) := by
      simp only [quadNormSq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hHu, Matrix.one_mulVec,
        dotProduct_comm]
    have hq_le2 : quadNormSq H⁻¹ (H *ᵥ e) ≤ quadNormSq Gamma⁻¹ (H *ᵥ e) :=
      q11 hG hH_pd hHG (H *ᵥ e)
    have hnorm_le : Real.sqrt (quadNormSq Gamma e) ≤ Real.sqrt (quadNormSq Gamma⁻¹ (H *ᵥ e)) :=
      Real.sqrt_le_sqrt (le_trans hq_le1 (hq_eq ▸ hq_le2))
    rw [v11 lam theta alpha Gamma hlam hG hgrad t] at hnorm_le
    have htri := z10 hGinv Finset.univ
      (fun i => (lam i * Real.exp (dotProduct (theta i) tStar) *
        (1 - Real.exp (dotProduct (theta i) Δ) +
          dotProduct (theta i) Δ * Real.exp (dotProduct (theta i) Δ))) • theta i)
    refine le_trans (le_trans hnorm_le htri) ?_
    rw [show K * quadNormSq Gamma Δ =
        ∑ i : Fin n, (1 / 2 : ℝ) * (lam i * Real.exp (dotProduct (theta i) tStar +
          R * Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) *
          (Real.sqrt (quadNormSq Gamma⁻¹ (theta i))) ^ 3) * quadNormSq Gamma Δ by
      simp only [K, Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun i _ => ?_
    set u := dotProduct (theta i) Δ
    set r := Real.sqrt (quadNormSq Gamma⁻¹ (theta i))
    have hrem := z11 u
    set coeff := lam i * Real.exp (dotProduct (theta i) tStar) *
      (1 - Real.exp u + u * Real.exp u)
    have hcoeff_nn : 0 ≤ coeff :=
      mul_nonneg (mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _))) hrem.1
    have hsmul : Real.sqrt (quadNormSq Gamma⁻¹ (coeff • theta i)) = coeff * r := by
      rw [z3, Real.sqrt_mul (sq_nonneg coeff), Real.sqrt_sq hcoeff_nn]
    rw [hsmul]
    have hcs : |u| ≤ r * Real.sqrt (quadNormSq Gamma Δ) :=
      v4 hG (theta i) Δ
    have hu_le_R : |u| ≤ R * r := by
      have h1 : r * Real.sqrt (quadNormSq Gamma Δ) ≤ r * R :=
        mul_le_mul_of_nonneg_left htR (Real.sqrt_nonneg _)
      linarith
    have hu_sq : u ^ 2 ≤ r ^ 2 * quadNormSq Gamma Δ := by
      have h1 : |u| ^ 2 ≤ (r * Real.sqrt (quadNormSq Gamma Δ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg u) hcs 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (q1 hG Δ)] at h1
      exact h1
    have hexp_le : Real.exp (dotProduct (theta i) tStar) * Real.exp |u| ≤
        Real.exp (dotProduct (theta i) tStar + R * r) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hstep1 : coeff * r ≤
        lam i * Real.exp (dotProduct (theta i) tStar) * ((1 / 2 : ℝ) * u ^ 2 * Real.exp |u|) * r := by
      refine mul_le_mul_of_nonneg_right ?_ hr_nn
      exact mul_le_mul_of_nonneg_left hrem.2 (mul_nonneg (hlam i) (le_of_lt (Real.exp_pos _)))
    have hstep2 :
        lam i * Real.exp (dotProduct (theta i) tStar) * ((1 / 2 : ℝ) * u ^ 2 * Real.exp |u|) * r =
          (1 / 2 : ℝ) * lam i * (Real.exp (dotProduct (theta i) tStar) * Real.exp |u|) *
            u ^ 2 * r := by ring
    have hstep3 :
        (1 / 2 : ℝ) * lam i * (Real.exp (dotProduct (theta i) tStar) * Real.exp |u|) * u ^ 2 * r ≤
          (1 / 2 : ℝ) * lam i * Real.exp (dotProduct (theta i) tStar + R * r) *
            (r ^ 2 * quadNormSq Gamma Δ) * r := by
      have h1 : (1 / 2 : ℝ) * lam i * (Real.exp (dotProduct (theta i) tStar) * Real.exp |u|) ≤
          (1 / 2 : ℝ) * lam i * Real.exp (dotProduct (theta i) tStar + R * r) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num) (hlam i))
      have h2 := mul_le_mul h1 hu_sq (sq_nonneg u)
        (mul_nonneg (mul_nonneg (by norm_num) (hlam i)) (le_of_lt (Real.exp_pos _)))
      exact mul_le_mul_of_nonneg_right h2 hr_nn
    calc coeff * r
        ≤ (1 / 2 : ℝ) * lam i * Real.exp (dotProduct (theta i) tStar + R * r) *
            (r ^ 2 * quadNormSq Gamma Δ) * r := by linarith
      _ = (1 / 2 : ℝ) * (lam i * Real.exp (dotProduct (theta i) tStar + R * r) * r ^ 3) *
            quadNormSq Gamma Δ := by ring
  refine ⟨hstep_bd, fun t0 ht0 => ?_⟩
  set seq : ℕ → Fin d → ℝ := fun k => (newtonStep lam theta alpha Gamma)^[k] t0
  set e0 : ℝ := Real.sqrt (quadNormSq Gamma (t0 - tStar))
  have he0_R : e0 ≤ R := le_trans ht0 (min_le_left _ _)
  have he0_K : K * e0 ≤ 1 / 2 := by
    have h1 : e0 ≤ 1 / (2 * (K + 1)) := le_trans ht0 (min_le_right _ _)
    have h2 : K * e0 ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK_nn
    have h3 : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) two_pos]
      linarith
    exact le_trans h2 h3
  have hdecay : ∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq k - tStar)) ≤
      ((1 / 2 : ℝ) ^ (2 ^ k - 1)) * e0 := by
    intro k
    induction k with
    | zero => simp [seq, e0]
    | succ k ih =>
      have hpow_le : (1 / 2 : ℝ) ^ (2 ^ k - 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hek_R : Real.sqrt (quadNormSq Gamma (seq k - tStar)) ≤ R := by
        calc Real.sqrt (quadNormSq Gamma (seq k - tStar))
            ≤ ((1 / 2 : ℝ) ^ (2 ^ k - 1)) * e0 := ih
          _ ≤ 1 * e0 := mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)
          _ = e0 := one_mul e0
          _ ≤ R := he0_R
      have hnext : Real.sqrt (quadNormSq Gamma (seq (k + 1) - tStar)) ≤
          K * quadNormSq Gamma (seq k - tStar) := by
        simpa [seq, Function.iterate_succ_apply'] using hstep_bd (seq k) hek_R
      have hsq : quadNormSq Gamma (seq k - tStar) ≤ (((1 / 2 : ℝ) ^ (2 ^ k - 1)) * e0) ^ 2 := by
        have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) ih
        rw [Real.mul_self_sqrt (q1 hG _)] at h1
        simpa [sq] using h1
      have hexp_nat : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
      calc Real.sqrt (quadNormSq Gamma (seq (k + 1) - tStar))
          ≤ K * (((1 / 2 : ℝ) ^ (2 ^ k - 1)) * e0) ^ 2 :=
            le_trans hnext (mul_le_mul_of_nonneg_left hsq hK_nn)
        _ = (K * e0) * ((1 / 2 : ℝ) ^ (2 * (2 ^ k - 1))) * e0 := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * (2 ^ k - 1))) * e0 := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right he0_K (pow_nonneg (by norm_num) _)
        _ = ((1 / 2 : ℝ) ^ (2 * (2 ^ k - 1) + 1)) * e0 := by rw [pow_succ']
        _ = ((1 / 2 : ℝ) ^ (2 ^ (k + 1) - 1)) * e0 := by rw [hexp_nat]
  have hstep_k : ∀ k : ℕ, Real.sqrt (quadNormSq Gamma (seq (k + 1) - tStar)) ≤
      K * quadNormSq Gamma (seq k - tStar) := by
    intro k
    have hpow_le : (1 / 2 : ℝ) ^ (2 ^ k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hek_R : Real.sqrt (quadNormSq Gamma (seq k - tStar)) ≤ R := by
      calc Real.sqrt (quadNormSq Gamma (seq k - tStar))
          ≤ ((1 / 2 : ℝ) ^ (2 ^ k - 1)) * e0 := hdecay k
        _ ≤ 1 * e0 := mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)
        _ = e0 := one_mul e0
        _ ≤ R := he0_R
    simpa [seq, Function.iterate_succ_apply'] using hstep_bd (seq k) hek_R
  have htend : Tendsto seq atTop (nhds tStar) := by
    obtain ⟨c, hc, hlow⟩ := v6 hG
    have he_tend : Tendsto (fun k : ℕ => Real.sqrt (quadNormSq Gamma (seq k - tStar)))
        atTop (nhds 0) := by
      refine squeeze_zero (g := fun k : ℕ => ((1 / 2 : ℝ) ^ k) * e0)
        (fun k => Real.sqrt_nonneg _) (fun k => ?_) ?_
      · refine le_trans (hdecay k) ?_
        have hle_exp : k ≤ 2 ^ k - 1 := by
          have h1 : k + 1 ≤ 2 ^ k := by
            induction k with
            | zero => norm_num
            | succ m ihm =>
              have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
              omega
          omega
        have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hle_exp
        exact mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const e0
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hdiff_tend : Tendsto (fun k : ℕ => seq k j - tStar j) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun k : ℕ =>
          Real.sqrt (quadNormSq Gamma (seq k - tStar)) / Real.sqrt c) (fun k => ?_) ?_
      · have hsq_j : (seq k j - tStar j) ^ 2 ≤ dotProduct (seq k - tStar) (seq k - tStar) := by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (f := fun i => (seq k i - tStar i) * (seq k i - tStar i))
              (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
        have h1 : c * (seq k j - tStar j) ^ 2 ≤ quadNormSq Gamma (seq k - tStar) :=
          le_trans (mul_le_mul_of_nonneg_left hsq_j (le_of_lt hc)) (hlow (seq k - tStar))
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (le_of_lt hc), Real.sqrt_sq_eq_abs] at h2
        rw [Real.norm_eq_abs, le_div_iff₀ (Real.sqrt_pos.mpr hc)]
        linarith
      · simpa using he_tend.div_const (Real.sqrt c)
    simpa using hdiff_tend.add_const (tStar j)
  exact ⟨hstep_k, hdecay, htend⟩

theorem OMA.solution : type_of% @OMA.S_mo_291948.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part 1
  · intro d n lam theta alpha Gamma hlam hG
    exact ⟨fun t v => z7 lam theta alpha Gamma hG t v,
      fun t s => v1 lam theta alpha Gamma hlam hG t s,
      fun t => z5 lam theta Gamma hlam hG t,
      z9 lam theta alpha Gamma hlam hG,
      fun tStar => q2 lam theta alpha Gamma hlam hG tStar,
      fun tStar hgrad => v8 lam theta alpha Gamma hlam hG hgrad⟩
  -- Part 2
  · exact ⟨q8,
      fun lam theta alpha Gamma hlam hG => z6 lam theta alpha Gamma hlam hG⟩
  -- Part 3
  · intro d n lam theta alpha Gamma tStar hlam hG hgrad
    exact z8 lam theta alpha Gamma tStar hlam hG hgrad
  -- Part 4a & 4b
  · exact ⟨fun lam theta alpha gamma tStar hlam htheta hgamma hgrad0 =>
        q10 lam theta alpha gamma tStar hlam htheta hgamma hgrad0,
      fun lam theta alpha Gamma tStar R hlam hG hgrad hR =>
        v9 lam theta alpha Gamma tStar R hlam hG hgrad hR⟩
