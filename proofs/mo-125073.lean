import OMAStatements.S_mo_125073

open OMA.S_mo_125073

private lemma decomp_unique_aux {n : ℕ} {A A' B B' : Matrix (Fin n) (Fin n) ℂ}
    (hA : isSkewHermitian A) (hB : isSkewHermitian B)
    (hA' : isSkewHermitian A') (hB' : isSkewHermitian B')
    (heq : A' + Complex.I • B' = A + Complex.I • B) : A' = A ∧ B' = B := by
  change A'.conjTranspose = -A' at hA'
  change B'.conjTranspose = -B' at hB'
  change A.conjTranspose = -A at hA
  change B.conjTranspose = -B at hB
  have heq_conj : -A' + Complex.I • B' = -A + Complex.I • B := by
    have h := congrArg Matrix.conjTranspose heq
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hA', hB', hA, hB, Complex.star_def, Complex.conj_I, neg_smul, neg_smul,
      smul_neg, smul_neg, neg_neg, neg_neg] at h
    exact h
  have hAeq : A' = A := by
    have h2 : (2 : ℂ) • A' = (2 : ℂ) • A := by
      ext i j
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) heq
      have h2' := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) heq_conj
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2' ⊢
      have hsub : ∀ x y : ℂ, (x + y) - (-x + y) = 2 * x := fun x y => by
        rw [sub_eq_add_neg, neg_add, neg_neg, add_add_add_comm, add_neg_cancel, add_zero, two_mul]
      rw [← hsub (A' i j) (Complex.I * B' i j), ← hsub (A i j) (Complex.I * B i j), h1, h2']
    exact smul_right_injective (Matrix (Fin n) (Fin n) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2
  have hBeq : B' = B := by
    rw [hAeq] at heq
    have hIB := add_left_cancel heq
    exact smul_right_injective (Matrix (Fin n) (Fin n) ℂ) Complex.I_ne_zero hIB
  exact ⟨hAeq, hBeq⟩

private lemma complex_decomp_unique (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2 := by
  let A : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (X - X.conjTranspose)
  let B : Matrix (Fin n) (Fin n) ℂ := (2 * Complex.I)⁻¹ • (X + X.conjTranspose)
  have hA : isSkewHermitian A := by
    change A.conjTranspose = -A
    dsimp [A]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
    rw [h2, ← smul_neg, neg_sub]
  have hB : isSkewHermitian B := by
    change B.conjTranspose = -B
    dsimp [B]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have h2i : star (2 * Complex.I)⁻¹ = -(2 * Complex.I)⁻¹ := by
      rw [star_inv₀, star_mul, Complex.star_def, Complex.conj_I,
        map_ofNat (starRingEnd ℂ) 2, neg_mul, inv_neg, mul_comm Complex.I 2]
    rw [h2i, neg_smul, add_comm]
  have hX : X = A + Complex.I • B := by
    ext i j
    change X i j = (2 : ℂ)⁻¹ * (X i j - X.conjTranspose i j) +
      Complex.I * ((2 * Complex.I)⁻¹ * (X i j + X.conjTranspose i j))
    have hI2 : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [mul_inv, mul_comm (2 : ℂ)⁻¹ Complex.I⁻¹, ← mul_assoc,
        mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
    calc
      X i j = (2 : ℂ)⁻¹ * X i j + (2 : ℂ)⁻¹ * X i j := by
        rw [← add_mul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_mul]
      _ = (2 : ℂ)⁻¹ * (X i j - X.conjTranspose i j) +
            Complex.I * ((2 * Complex.I)⁻¹ * (X i j + X.conjTranspose i j)) := by
        rw [← mul_assoc, hI2, mul_sub, mul_add]
        simp only [sub_add_add_cancel]
  refine ⟨(A, B), ⟨hA, hB, hX⟩, ?_⟩
  rintro ⟨A', B'⟩ ⟨hA', hB', hX'⟩
  have heq : A' + Complex.I • B' = A + Complex.I • B := by rw [← hX', ← hX]
  rcases decomp_unique_aux hA hB hA' hB' heq with ⟨rfl, rfl⟩
  rfl

private lemma trace_skew_re_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isSkewHermitian A) : A.trace.re = 0 := by
  have hstar : star A.trace = -A.trace := by
    rw [← Matrix.trace_conjTranspose, hA, Matrix.trace_neg]
  have hre := congrArg Complex.re hstar
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  have h2 : A.trace.re + A.trace.re = 0 := eq_neg_iff_add_eq_zero.mp hre
  rw [← two_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma trace_skew_iff (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : isSkewHermitian A) (hB : isSkewHermitian B) :
    (A + Complex.I • B).trace = 0 ↔ A.trace = 0 ∧ B.trace = 0 := by
  have hAre : A.trace.re = 0 := trace_skew_re_zero hA
  have hBre : B.trace.re = 0 := trace_skew_re_zero hB
  constructor
  · intro h
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, Complex.zero_re, hAre, zero_add, neg_eq_zero] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, add_zero, Complex.zero_im, hBre] at him
    constructor
    · exact Complex.ext hAre him
    · exact Complex.ext hBre hre
  · rintro ⟨hAz, hBz⟩
    rw [Matrix.trace_add, Matrix.trace_smul, hAz, hBz, smul_zero, add_zero]

private def eMat (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun a b => if a = i ∧ b = j then 1 else 0

private lemma gl_reductive (n : ℕ) (hn : 1 ≤ n) :
    isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have htr_der : ∀ Y ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n), Y.trace = 0 := by
    intro Y hY
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
      (fun c a _ ha => by simp [ha]) hY
    rintro _ ⟨u, v, rfl⟩
    change (u * v - v * u).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hcenter_scalar : ∀ Z ∈ lieCenter ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n),
      Z = Z i0 i0 • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro Z hZ
    ext a b
    by_cases hab : a = b
    · subst hab
      have hcom := hZ (eMat n a i0)
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a i0) hcom
      change (Z * eMat n a i0 - eMat n a i0 * Z) a i0 = 0 at hent
      simp only [Matrix.sub_apply, Matrix.mul_apply, eMat, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul] at hent
      have hL : (∑ x : Fin n, if x = a ∧ True then Z a x else 0) = Z a a := by simp
      have hR : (∑ x : Fin n, if True ∧ x = i0 then Z x i0 else 0) = Z i0 i0 := by simp
      rw [hL, hR, sub_eq_zero] at hent
      simp [hent]
    · have hcom := hZ (eMat n b b)
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) hcom
      change (Z * eMat n b b - eMat n b b * Z) a b = 0 at hent
      simp only [Matrix.sub_apply, Matrix.mul_apply, eMat, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul] at hent
      have hL : (∑ x : Fin n, if x = b ∧ True then Z a x else 0) = Z a b := by simp
      have hR : (∑ x : Fin n, if a = b ∧ x = b then Z x b else 0) = 0 := by simp [hab]
      rw [hL, hR, sub_zero] at hent
      simp [hent, hab]
  have h_eij : ∀ i j : Fin n, i ≠ j →
      eMat n i j ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
    intro i j hij
    have hbr : matBr n (eMat n i i) (eMat n i j) = eMat n i j := by
      ext a b
      change (eMat n i i * eMat n i j - eMat n i j * eMat n i i) a b = eMat n i j a b
      simp only [Matrix.sub_apply, Matrix.mul_apply, eMat]
      have h1 : (∑ x : Fin n, (if a = i ∧ x = i then (1 : ℂ) else 0) *
          (if x = i ∧ b = j then 1 else 0)) = if a = i ∧ b = j then 1 else 0 := by
        rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ i) h)]
        by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]
      have h2 : (∑ x : Fin n, (if a = i ∧ x = j then (1 : ℂ) else 0) *
          (if x = i ∧ b = i then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxi : x = i
        · subst hxi; simp [hij]
        · simp [hxi]
      rw [h1, h2, sub_zero]
    rw [← hbr]
    exact Submodule.subset_span ⟨eMat n i i, eMat n i j, rfl⟩
  have h_diag : ∀ i j : Fin n,
      eMat n i i - eMat n j j ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hbr : matBr n (eMat n i j) (eMat n j i) = eMat n i i - eMat n j j := by
        ext a b
        change (eMat n i j * eMat n j i - eMat n j i * eMat n i j) a b = (eMat n i i - eMat n j j) a b
        simp only [Matrix.sub_apply, Matrix.mul_apply, eMat]
        have h1 : (∑ x : Fin n, (if a = i ∧ x = j then (1 : ℂ) else 0) *
            (if x = j ∧ b = i then 1 else 0)) = if a = i ∧ b = i then 1 else 0 := by
          rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
          by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
        have h2 : (∑ x : Fin n, (if a = j ∧ x = i then (1 : ℂ) else 0) *
            (if x = i ∧ b = j then 1 else 0)) = if a = j ∧ b = j then 1 else 0 := by
          rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ i) h)]
          by_cases ha : a = j <;> by_cases hb : b = j <;> simp [ha, hb]
        rw [h1, h2]
      rw [← hbr]
      exact Submodule.subset_span ⟨eMat n i j, eMat n j i, rfl⟩
  constructor
  · rw [eq_top_iff]
    intro X _
    let c : ℂ := X.trace / (n : ℂ)
    let Y : Matrix (Fin n) (Fin n) ℂ := X - c • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hY_tr : Y.trace = 0 := by
      dsimp [Y, c]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Fintype.card_fin, div_mul_cancel₀ _ hn0, sub_self]
    have hY_der : Y ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
      have hdecomp : Y = (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else Y i j • eMat n i j) +
          ∑ i : Fin n, Y i i • (eMat n i i - eMat n i0 i0) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, eMat]
        have hsum1 : (∑ i : Fin n, ∑ j : Fin n,
            (if i = j then (0 : ℂ) else Y i j * (if a = i ∧ b = j then 1 else 0))) =
            if a = b then 0 else Y a b := by
          rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun j _ => by
            by_cases hij : i = j
            · simp [hij]
            · simp [hij, Ne.symm hi]) (fun h => absurd (Finset.mem_univ a) h)]
          rw [Finset.sum_eq_single b (fun j _ hj => by
            by_cases hij : a = j
            · simp [hij]
            · simp [hij, Ne.symm hj]) (fun h => absurd (Finset.mem_univ b) h)]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        have hsum2 : (∑ i : Fin n, Y i i * ((if a = i ∧ b = i then (1 : ℂ) else 0) -
            (if a = i0 ∧ b = i0 then 1 else 0))) = if a = b then Y a a else 0 := by
          by_cases hab : a = b
          · subst hab
            have htr : (∑ i : Fin n, Y i i) = 0 := hY_tr
            simp only [and_self, ↓reduceIte]
            have hsub_term : ∀ i : Fin n, Y i i * ((if a = i then (1 : ℂ) else 0) -
                (if a = i0 then 1 else 0)) =
                (if a = i then Y i i else 0) - (if a = i0 then Y i i else 0) := by
              intro i
              rw [mul_sub]
              congr 1
              · by_cases hi : a = i <;> simp [hi]
              · by_cases hi0 : a = i0 <;> simp [hi0]
            rw [Finset.sum_congr rfl fun i _ => hsub_term i, Finset.sum_sub_distrib]
            have h1 : (∑ i : Fin n, if a = i then Y i i else 0) = Y a a := by
              rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi])
                (fun h => absurd (Finset.mem_univ a) h)]
              simp
            have h2 : (∑ i : Fin n, if a = i0 then Y i i else 0) = 0 := by
              by_cases ha0 : a = i0
              · simp [ha0, htr]
              · simp [ha0]
            rw [h1, h2, sub_zero]
          · simp only [hab, ↓reduceIte]
            refine Finset.sum_eq_zero fun i _ => ?_
            have h1 : ¬(a = i ∧ b = i) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
            have h2 : ¬(a = i0 ∧ b = i0) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
            simp [h1, h2]
        have hleft : (∑ i : Fin n, ∑ j : Fin n,
            (if i = j then (0 : Matrix (Fin n) (Fin n) ℂ) else Y i j • eMat n i j) a b) =
            ∑ i : Fin n, ∑ j : Fin n,
              (if i = j then (0 : ℂ) else Y i j * (if a = i ∧ b = j then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j <;> simp [hij, eMat]
        rw [hleft, hsum1, hsum2]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_diag i i0))
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        exact Submodule.smul_mem _ _ (h_eij i j hij)
    have hc_cen : c • (1 : Matrix (Fin n) (Fin n) ℂ) ∈
        lieCenter ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
      intro M
      change (c • (1 : Matrix (Fin n) (Fin n) ℂ)) * M - M * (c • 1) = 0
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, sub_self]
    have hX : X = Y + c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      dsimp [Y]
      rw [sub_add_cancel]
    rw [hX]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hY_der) (Submodule.mem_sup_right hc_cen)
  · rw [eq_bot_iff]
    rintro Z ⟨hZder, hZcen⟩
    have hZtr : Z.trace = 0 := htr_der Z hZder
    have hZeq := hcenter_scalar Z hZcen
    rw [hZeq, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin] at hZtr
    have hc0 : Z i0 i0 = 0 := (mul_eq_zero.mp hZtr).resolve_right hn0
    rw [hZeq, hc0, zero_smul]
    exact Submodule.zero_mem _

private lemma unip_pow (z : ℂ) : ∀ m : ℕ, unipMat z ^ m = unipMat ((m : ℂ) * z)
  | 0 => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unipMat]
  | m + 1 => by
      rw [pow_succ, unip_pow z m]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [add_mul, one_mul, add_comm]

private lemma unip_part :
    (∀ z₁ z₂ : ℂ, unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) ∧
        matBr 2 (unipLie z₁) (unipLie z₂) = 0) ∧
    (∀ z : ℂ, (isUnitary (unipMat z) ∨ ∃ m : ℕ, 0 < m ∧ unipMat z ^ m = 1) → z = 0) ∧
    (∀ (φ : ℂ → ℂ), (∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → φ (w₁ * w₂) = φ w₁ + φ w₂) →
        ∀ (w : ℂ) (m : ℕ), 0 < m → w ^ m = 1 → φ w = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z₁ z₂
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two]
      exact add_comm z₂ z₁
    · ext i j
      change (unipLie z₁ * unipLie z₂ - unipLie z₂ * unipLie z₁) i j = 0
      fin_cases i <;> fin_cases j <;> simp [unipLie]
  · intro z hz
    rcases hz with hU | ⟨m, hm, hpow⟩
    · change (unipMat z).conjTranspose * unipMat z = 1 at hU
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hU
      simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
      exact h01
    · rw [unip_pow z m] at hpow
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hpow
      simp [unipMat] at h01
      exact h01.resolve_left (Nat.pos_iff_ne_zero.mp hm)
  · intro φ hφ w m hm hpow
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hm)] at hpow
      exact zero_ne_one hpow
    have hφ1 : φ 1 = 0 := by
      have h := hφ 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      exact (add_left_cancel (show φ 1 + 0 = φ 1 + φ 1 by rw [add_zero]; exact h)).symm
    have hpow_φ : ∀ k : ℕ, φ (w ^ k) = (k : ℂ) * φ w := by
      intro k
      induction k with
      | zero => simp [hφ1]
      | succ k ih =>
          rw [pow_succ, hφ (w ^ k) w (pow_ne_zero k hw0) hw0, ih,
            Nat.cast_succ, add_mul, one_mul]
    have hm0 := hpow_φ m
    rw [hpow, hφ1] at hm0
    exact (mul_eq_zero.mp hm0.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm))

private lemma torus_part (ψ : ℂ → ℂ) (hψ : ∀ z₁ z₂ : ℂ, ψ (z₁ + z₂) = ψ z₁ + ψ z₂)
    (h1 : ψ 1 = 0) (hI : ψ Complex.I = 0) (a b : ℚ) :
    ψ ((a : ℂ) + (b : ℂ) * Complex.I) = 0 := by
  have h0 : ψ 0 = 0 := by
    have h := hψ 0 0
    rw [add_zero] at h
    exact (add_left_cancel (show ψ 0 + 0 = ψ 0 + ψ 0 by rw [add_zero]; exact h)).symm
  have hneg : ∀ x : ℂ, ψ (-x) = -ψ x := by
    intro x
    have h := hψ x (-x)
    rw [add_neg_cancel, h0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hnsmul : ∀ (n : ℕ) (x : ℂ), ψ ((n : ℂ) * x) = (n : ℂ) * ψ x := by
    intro n x
    induction n with
    | zero => simp [h0]
    | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hψ, ih, add_mul, one_mul]
  have hzsmul : ∀ (k : ℤ) (x : ℂ), ψ ((k : ℂ) * x) = (k : ℂ) * ψ x := by
    intro k x
    rcases k with n | n
    · exact hnsmul n x
    · rw [Int.cast_negSucc, neg_mul, hneg, hnsmul, Nat.cast_add, Nat.cast_one, neg_mul]
  have hqsmul : ∀ (q : ℚ) (x : ℂ), ψ x = 0 → ψ ((q : ℂ) * x) = 0 := by
    intro q x hx
    have hden0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq : (q.den : ℂ) * ((q : ℂ) * x) = (q.num : ℂ) * x := by
      rw [← mul_assoc]
      congr 1
      rw [mul_comm]
      exact_mod_cast Rat.mul_den_eq_num (q := q)
    have h := hnsmul q.den ((q : ℂ) * x)
    rw [hq, hzsmul, hx, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hden0
  rw [hψ]
  have ha0 : ψ ((a : ℂ) * 1) = 0 := hqsmul a 1 h1
  have hb0 : ψ ((b : ℂ) * Complex.I) = 0 := hqsmul b Complex.I hI
  rw [mul_one] at ha0
  rw [ha0, hb0, add_zero]

private lemma block_part (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) ∧
    blockExt k m 0 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 ∧
    blockExt k m v₁ 1 * blockExt k m v₂ A₂ = blockExt k m v₂ A₂ * blockExt k m v₁ 1 ∧
    (blockExt k m v₁ 1 - 1) ^ 2 = 0 ∧
    (blockExt k m v₁ A₁ = blockExt k m v₂ A₂ ↔ v₁ = v₂ ∧ A₁ = A₂) := by
  have hmul : ∀ (w₁ w₂ : Fin k → ℂ) (B₁ B₂ : Matrix (Fin m) (Fin m) ℂ),
      blockExt k m w₁ B₁ * blockExt k m w₂ B₂ = blockExt k m (w₁ + w₂) (B₁ * B₂) := by
    intro w₁ w₂ B₁ B₂
    ext r c
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [blockExt, Matrix.mul_apply, add_comm]
  refine ⟨hmul v₁ v₂ A₁ A₂, ?_, ?_, ?_, ?_⟩
  · ext r c
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [blockExt, Matrix.one_apply]
  · rw [hmul v₁ v₂ 1 A₂, hmul v₂ v₁ A₂ 1, add_comm v₁ v₂, one_mul, mul_one]
  · rw [sq]
    ext r c
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
      Fintype.sum_sum_type, Fintype.sum_unique]
    rcases r with i | ⟨⟨⟩⟩ | i <;> rcases c with j | ⟨⟨⟩⟩ | j <;>
      simp [blockExt, Matrix.one_apply]
  · constructor
    · intro h
      constructor
      · funext i
        have hi := congrArg (fun M => M (Sum.inl i) (Sum.inr (Sum.inl ()))) h
        simpa [blockExt] using hi
      · ext i j
        have hij := congrArg (fun M => M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))) h
        simpa [blockExt] using hij
    · rintro ⟨rfl, rfl⟩
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_125073.main :=
  ⟨complex_decomp_unique, trace_skew_iff, gl_reductive, unip_part, torus_part, block_part⟩
