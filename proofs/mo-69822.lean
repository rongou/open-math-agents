import OMAStatements.S_mo_69822

open OMA.S_mo_69822

-- Part 1: Möbius action and antipodal Brauer obstruction

private lemma mobius_one (z : ℂ) : mobius 1 z = z := by
  simp [mobius]

private lemma mobius_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (hc : c ≠ 0) :
    mobius (c • A) z = mobius A z := by
  unfold mobius
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc (c * A 0 0 * z + c * A 0 1) / (c * A 1 0 * z + c * A 1 1)
      = (c * (A 0 0 * z + A 0 1)) / (c * (A 1 0 * z + A 1 1)) := by ring
    _ = (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) := mul_div_mul_left _ _ hc

private lemma mobius_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hB : B 1 0 * z + B 1 1 ≠ 0) :
    mobius (A * B) z = mobius A (mobius B z) := by
  unfold mobius
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp [hB]
  ring

private lemma antipodalMat_conj : antipodalMat.map (starRingEnd ℂ) = antipodalMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antipodalMat]

private lemma antipodalMat_sq : antipodalMat * antipodalMat = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antipodalMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma antipodal_no_descent (A : Units (Matrix (Fin 2) (Fin 2) ℂ)) (c : ℂ) :
    A.1 ≠ c • (A.1.map (starRingEnd ℂ) * antipodalMat) := by
  intro h
  have hmap : A.1.map (starRingEnd ℂ) =
      (starRingEnd ℂ c) • (A.1 * antipodalMat) := by
    have h1 := congrArg (Matrix.map · (starRingEnd ℂ)) h
    have hmul : (A.1.map (starRingEnd ℂ) * antipodalMat).map (starRingEnd ℂ) =
        A.1 * antipodalMat := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have h00 : starRingEnd ℂ (antipodalMat 0 j) = antipodalMat 0 j := by
        simpa using congrFun (congrFun antipodalMat_conj 0) j
      have h10 : starRingEnd ℂ (antipodalMat 1 j) = antipodalMat 1 j := by
        simpa using congrFun (congrFun antipodalMat_conj 1) j
      rw [h00, h10]
    have hsmul : (c • (A.1.map (starRingEnd ℂ) * antipodalMat)).map (starRingEnd ℂ) =
        (starRingEnd ℂ c) • (A.1.map (starRingEnd ℂ) * antipodalMat).map (starRingEnd ℂ) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [hsmul, hmul] at h1
    exact h1
  have h2 : A.1 = (-(c * starRingEnd ℂ c)) • A.1 := by
    calc A.1 = c • (A.1.map (starRingEnd ℂ) * antipodalMat) := h
      _ = c • (((starRingEnd ℂ c) • (A.1 * antipodalMat)) * antipodalMat) := by rw [hmap]
      _ = (c * starRingEnd ℂ c) • (A.1 * (antipodalMat * antipodalMat)) := by
            rw [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = (c * starRingEnd ℂ c) • (-A.1) := by rw [antipodalMat_sq, Matrix.mul_neg, Matrix.mul_one]
      _ = (-(c * starRingEnd ℂ c)) • A.1 := by rw [smul_neg, neg_smul]
  have h3 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (-(c * starRingEnd ℂ c)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc (1 : Matrix (Fin 2) (Fin 2) ℂ) = A.inv * A.1 := A.inv_val.symm
      _ = A.inv * ((-(c * starRingEnd ℂ c)) • A.1) := by conv_lhs => rw [h2]
      _ = (-(c * starRingEnd ℂ c)) • (A.inv * A.1) := Matrix.mul_smul _ _ _
      _ = (-(c * starRingEnd ℂ c)) • 1 := by rw [A.inv_val]
  have h00 := congrFun (congrFun h3 0) 0
  simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
  have hre := congrArg Complex.re h00
  simp only [Complex.one_re, Complex.neg_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

-- Part 2: Silverman's polynomial descent theorem (all degrees d ≥ 1)

private lemma conjPoly_affineConj (a b : ℂ) (P : Polynomial ℂ) :
    conjPoly (affineConj a b P) = affineConj (starRingEnd ℂ a) (starRingEnd ℂ b) (conjPoly P) := by
  unfold conjPoly affineConj
  simp [Polynomial.map_comp, Polynomial.map_C, Polynomial.map_X, map_inv₀]

private lemma affineConj_affineConj {a₁ a₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (b₁ b₂ : ℂ) (P : Polynomial ℂ) :
    affineConj a₁ b₁ (affineConj a₂ b₂ P) = affineConj (a₁ * a₂) (a₁ * b₂ + b₁) P := by
  unfold affineConj
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
  have hlin : Polynomial.C a₂⁻¹ * (Polynomial.X - Polynomial.C b₂).comp
      (Polynomial.C a₁⁻¹ * (Polynomial.X - Polynomial.C b₁)) =
      Polynomial.C (a₁ * a₂)⁻¹ * (Polynomial.X - Polynomial.C (a₁ * b₂ + b₁)) := by
    simp only [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    apply Polynomial.ext
    intro n
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    split_ifs <;> field_simp [ha₁, ha₂] <;> ring
  rw [hlin]
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C]
  split_ifs <;> ring

private lemma affineConj_inv {a : ℂ} (ha : a ≠ 0) (b : ℂ) (P : Polynomial ℂ) :
    affineConj a⁻¹ (-a⁻¹ * b) (affineConj a b P) = P := by
  rw [affineConj_affineConj (inv_ne_zero ha) ha]
  have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have h2 : a⁻¹ * b + -a⁻¹ * b = 0 := by ring
  rw [h1, h2]
  unfold affineConj
  simp

private lemma coeff_comp_linear_top {d : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ d)
    (c e : ℂ) :
    (P.comp (Polynomial.C c * Polynomial.X + Polynomial.C e)).coeff d =
      P.coeff d * c ^ d := by
  have hsum : P.comp (Polynomial.C c * Polynomial.X + Polynomial.C e) =
      ∑ n ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff n) * (Polynomial.C c * Polynomial.X + Polynomial.C e) ^ n := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp n hn).trans hdeg)
    · intro n _ hn
      rw [Polynomial.mem_support_iff, not_not] at hn
      simp [hn]
  rw [hsum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single d]
  · rw [Polynomial.coeff_C_mul]
    have hpow : ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ d).coeff d = c ^ d := by
      clear hsum hdeg P
      induction d with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (k, 1)]
        · rw [ih]
          simp [pow_succ]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          by_cases hx2 : x.2 = 0
          · have hx1 : x.1 = k + 1 := by omega
            have hdeg_pow : ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ k).natDegree ≤ k :=
              (Polynomial.natDegree_pow_le).trans (by
                have h1 : (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree ≤ 1 := by
                  calc (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree
                      ≤ max (Polynomial.C c * Polynomial.X).natDegree (Polynomial.C e).natDegree :=
                        Polynomial.natDegree_add_le _ _
                    _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
                    _ = 1 := by simp
                simpa using Nat.mul_le_mul_left k h1)
            rw [hx1, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
          · by_cases hx2' : x.2 = 1
            · exact absurd (Prod.ext (by omega) hx2') hne
            · have hgt : 1 < x.2 := by omega
              have hdeg1 : (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree ≤ 1 := by
                calc (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree
                    ≤ max (Polynomial.C c * Polynomial.X).natDegree (Polynomial.C e).natDegree :=
                      Polynomial.natDegree_add_le _ _
                  _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
                  _ = 1 := by simp
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1 hgt), mul_zero]
        · intro h
          exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + 1 = k + 1)) h
    rw [hpow]
  · intro n hn hne
    rw [Finset.mem_range] at hn
    rw [Polynomial.coeff_C_mul]
    have hdeg1 : (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree ≤ 1 := by
      calc (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree
          ≤ max (Polynomial.C c * Polynomial.X).natDegree (Polynomial.C e).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
        _ = 1 := by simp
    have hdegn : ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ n).natDegree ≤ n :=
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left n hdeg1)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegn (by omega)), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

private lemma natDegree_comp_linear_le {d : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ d)
    (c e : ℂ) :
    (P.comp (Polynomial.C c * Polynomial.X + Polynomial.C e)).natDegree ≤ d := by
  have hdeg1 : (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree ≤ 1 := by
    calc (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree
        ≤ max (Polynomial.C c * Polynomial.X).natDegree (Polynomial.C e).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
      _ = 1 := by simp
  calc (P.comp (Polynomial.C c * Polynomial.X + Polynomial.C e)).natDegree
      ≤ P.natDegree * (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ d * 1 := Nat.mul_le_mul hdeg hdeg1
    _ = d := Nat.mul_one d

private lemma coeff_linear_pow_sub_one (c e : ℂ) (d : ℕ) (hd : 1 ≤ d) :
    ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ d).coeff (d - 1) =
      (d : ℂ) * c ^ (d - 1) * e := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · have hk : 1 ≤ k' + 1 := by omega
      have ih' := ih hk
      have hpow_top : ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ (k' + 1)).coeff (k' + 1) =
          c ^ (k' + 1) := by
        simpa using coeff_comp_linear_top (d := k' + 1) (P := Polynomial.X ^ (k' + 1))
          (by simp) c e
      rw [pow_succ, Polynomial.coeff_mul]
      have hdeg1 : (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree ≤ 1 := by
        calc (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree
            ≤ max (Polynomial.C c * Polynomial.X).natDegree (Polynomial.C e).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
          _ = 1 := by simp
      have hsum : ∑ x ∈ Finset.antidiagonal (k' + 1),
          ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ (k' + 1)).coeff x.1 *
          (Polynomial.C c * Polynomial.X + Polynomial.C e).coeff x.2 =
          ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ (k' + 1)).coeff (k' + 1) *
            (Polynomial.C c * Polynomial.X + Polynomial.C e).coeff 0 +
          ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ (k' + 1)).coeff k' *
            (Polynomial.C c * Polynomial.X + Polynomial.C e).coeff 1 := by
        have hsub : ({(k' + 1, 0), (k', 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (k' + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by intro h; simp at h)]
        · intro x hx hnot
          rw [Finset.mem_antidiagonal] at hx
          have hx2 : 1 < x.2 := by
            by_contra hle
            have : x.2 = 0 ∨ x.2 = 1 := by omega
            rcases this with h0 | h1
            · exact hnot (by simp [Prod.ext_iff, h0]; omega)
            · exact hnot (by simp [Prod.ext_iff, h1]; omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1 hx2), mul_zero]
      change ∑ x ∈ Finset.antidiagonal (k' + 1), _ = _
      rw [hsum, hpow_top]
      have hih : ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ (k' + 1)).coeff k' =
          ((k' + 1 : ℕ) : ℂ) * c ^ k' * e := by
        simpa using ih'
      rw [hih]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, Polynomial.coeff_X_one, mul_zero, zero_add, mul_one,
        Polynomial.coeff_C_succ, add_zero]
      push_cast
      rw [pow_succ]
      ring

private lemma coeff_comp_linear_sub_one {d : ℕ} (hd : 2 ≤ d) {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ d) (c e : ℂ) :
    (P.comp (Polynomial.C c * Polynomial.X + Polynomial.C e)).coeff (d - 1) =
      P.coeff d * ((d : ℂ) * c ^ (d - 1) * e) + P.coeff (d - 1) * c ^ (d - 1) := by
  have hsum : P.comp (Polynomial.C c * Polynomial.X + Polynomial.C e) =
      ∑ n ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff n) * (Polynomial.C c * Polynomial.X + Polynomial.C e) ^ n := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp n hn).trans hdeg)
    · intro n _ hn
      rw [Polynomial.mem_support_iff, not_not] at hn
      simp [hn]
  rw [hsum, Polynomial.finsetSum_coeff]
  have hsub : ({d, d - 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_range]
    rcases hn with rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega)]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rw [coeff_linear_pow_sub_one c e d (by omega)]
    have htop : ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ (d - 1)).coeff (d - 1) =
        c ^ (d - 1) := by
      simpa using coeff_comp_linear_top (d := d - 1) (P := Polynomial.X ^ (d - 1))
        (by simp) c e
    rw [htop]
  · intro n hn hnot
    rw [Finset.mem_range] at hn
    have hlt : n < d - 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    rw [Polynomial.coeff_C_mul]
    have hdeg1 : (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree ≤ 1 := by
      calc (Polynomial.C c * Polynomial.X + Polynomial.C e).natDegree
          ≤ max (Polynomial.C c * Polynomial.X).natDegree (Polynomial.C e).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
        _ = 1 := by simp
    have hdegn : ((Polynomial.C c * Polynomial.X + Polynomial.C e) ^ n).natDegree ≤ n :=
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left n hdeg1)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegn hlt), mul_zero]

private lemma polynomial_descent (P : Polynomial ℂ) (a b : ℂ)
    (hd : 1 ≤ P.natDegree) (ha : a ≠ 0) (hconj : conjPoly P = affineConj a b P) :
    ∃ (α β : ℂ), α ≠ 0 ∧ ∀ k : ℕ, ((affineConj α β P).coeff k).im = 0 := by
  by_cases hd1 : P.natDegree = 1
  · have hP : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
      apply Polynomial.ext
      intro k
      rcases k with _ | _ | k'
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hc_ne : P.coeff 1 ≠ 0 := by
      rw [← hd1]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hd)
    have haff : ∀ (α β : ℂ), α ≠ 0 →
        affineConj α β P =
          Polynomial.C (P.coeff 1) * Polynomial.X +
            Polynomial.C (α * P.coeff 0 + β - P.coeff 1 * β) := by
      intro α β hα
      conv_lhs => rw [hP]
      unfold affineConj
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      apply Polynomial.ext
      intro k
      rcases k with _ | _ | k'
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub, mul_neg]
        field_simp [hα]
        ring
      · simp [Polynomial.coeff_X]
        field_simp [hα]
      · simp [Polynomial.coeff_X]
    have hc_real : (P.coeff 1).im = 0 := by
      have h1 := congrArg (fun Q : Polynomial ℂ => Q.coeff 1) hconj
      rw [haff a b ha] at h1
      simp [conjPoly, Polynomial.coeff_C] at h1
      exact Complex.conj_eq_iff_im.mp h1
    by_cases hc1 : P.coeff 1 = 1
    · by_cases he0 : P.coeff 0 = 0
      · refine ⟨1, 0, one_ne_zero, fun k => ?_⟩
        rw [haff 1 0 one_ne_zero, hc1, he0]
        rcases k with _ | _ | k' <;> simp [Polynomial.coeff_X]
      · refine ⟨(P.coeff 0)⁻¹, 0, inv_ne_zero he0, fun k => ?_⟩
        rw [haff (P.coeff 0)⁻¹ 0 (inv_ne_zero he0), hc1]
        have : (P.coeff 0)⁻¹ * P.coeff 0 + 0 - 1 * 0 = 1 := by field_simp [he0]; ring
        rw [this]
        rcases k with _ | _ | k' <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · have h1c : 1 - P.coeff 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
      refine ⟨1, -P.coeff 0 / (1 - P.coeff 1), one_ne_zero, fun k => ?_⟩
      rw [haff 1 (-P.coeff 0 / (1 - P.coeff 1)) one_ne_zero]
      have hconst : 1 * P.coeff 0 + -P.coeff 0 / (1 - P.coeff 1) -
          P.coeff 1 * (-P.coeff 0 / (1 - P.coeff 1)) = 0 := by
        field_simp [h1c]
        ring
      rw [hconst]
      rcases k with _ | _ | k'
      · simp
      · simp [hc_real]
      · simp
  · set d := P.natDegree
    have hd2 : 2 ≤ d := by omega
    have hcd : P.coeff d ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by have : d = 0 := (by simp [d, h0]); omega)
    let u : ℂ := Complex.exp (Complex.log (P.coeff d) / ((d - 1 : ℕ) : ℂ))
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    have hu_pow : u ^ (d - 1) = P.coeff d := by
      simp only [u, ← Complex.exp_nat_mul]
      have hd1_ne : ((d - 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (show d - 1 ≠ 0 by omega)
      rw [mul_div_cancel₀ _ hd1_ne, Complex.exp_log hcd]
    let P₀ : Polynomial ℂ := affineConj u 0 P
    have hP₀_eq : P₀ = Polynomial.C u * P.comp (Polynomial.C u⁻¹ * Polynomial.X + Polynomial.C 0) := by
      simp [P₀, affineConj]
    have hP₀_deg : P₀.natDegree ≤ d := by
      rw [hP₀_eq]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_comp_linear_le le_rfl _ _)
    have hP₀_top : P₀.coeff d = 1 := by
      rw [hP₀_eq, Polynomial.coeff_C_mul, coeff_comp_linear_top le_rfl]
      have hpow_d : (u⁻¹) ^ d = u⁻¹ * (u ^ (d - 1))⁻¹ := by
        rw [inv_pow, ← mul_inv, mul_comm u, ← pow_succ]
        congr 2
        omega
      rw [hpow_d, hu_pow]
      have hcd' : P.coeff P.natDegree = P.coeff d := rfl
      rw [hcd']
      field_simp [hu_ne, hcd]
    let v : ℂ := P₀.coeff (d - 1) / (d : ℂ)
    let P₁ : Polynomial ℂ := affineConj 1 v P₀
    have hP₁_eq : P₁ = P₀.comp (Polynomial.C 1 * Polynomial.X + Polynomial.C (-v)) + Polynomial.C v := by
      simp [P₁, affineConj, sub_eq_add_neg]
    have hP₁_deg : P₁.natDegree ≤ d := by
      rw [hP₁_eq]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (natDegree_comp_linear_le hP₀_deg _ _) (by simp))
    have hP₁_top : P₁.coeff d = 1 := by
      rw [hP₁_eq, Polynomial.coeff_add, coeff_comp_linear_top hP₀_deg, hP₀_top]
      have hCv : (Polynomial.C v).coeff d = 0 := Polynomial.coeff_C_of_ne_zero (by omega)
      simp [hCv]
    have hP₁_sub : P₁.coeff (d - 1) = 0 := by
      rw [hP₁_eq, Polynomial.coeff_add, coeff_comp_linear_sub_one hd2 hP₀_deg, hP₀_top]
      have hCv : (Polynomial.C v).coeff (d - 1) = 0 := Polynomial.coeff_C_of_ne_zero (by omega)
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      simp only [hCv, one_pow, mul_one, one_mul, add_zero, v]
      field_simp [hd_ne]
      ring
    have hP₁_from_P : P₁ = affineConj u v P := by
      dsimp only [P₁, P₀]
      rw [affineConj_affineConj one_ne_zero hu_ne]
      simp
    have hP_from_P₁ : P = affineConj u⁻¹ (-u⁻¹ * v) P₁ := by
      rw [hP₁_from_P, affineConj_inv hu_ne]
    let a₁ : ℂ := starRingEnd ℂ u * (a * u⁻¹)
    let b₁ : ℂ := starRingEnd ℂ u * (a * (-u⁻¹ * v) + b) + starRingEnd ℂ v
    have ha₁_ne : a₁ ≠ 0 :=
      mul_ne_zero (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr hu_ne)
        (mul_ne_zero ha (inv_ne_zero hu_ne))
    have hP₁_conj : conjPoly P₁ = affineConj a₁ b₁ P₁ := by
      calc conjPoly P₁ = conjPoly (affineConj u v P) := by rw [hP₁_from_P]
        _ = affineConj (starRingEnd ℂ u) (starRingEnd ℂ v) (conjPoly P) := conjPoly_affineConj u v P
        _ = affineConj (starRingEnd ℂ u) (starRingEnd ℂ v) (affineConj a b P) := by rw [hconj]
        _ = affineConj (starRingEnd ℂ u) (starRingEnd ℂ v)
              (affineConj a b (affineConj u⁻¹ (-u⁻¹ * v) P₁)) := by rw [← hP_from_P₁]
        _ = affineConj (starRingEnd ℂ u) (starRingEnd ℂ v)
              (affineConj (a * u⁻¹) (a * (-u⁻¹ * v) + b) P₁) := by
            rw [affineConj_affineConj ha (inv_ne_zero hu_ne)]
        _ = affineConj a₁ b₁ P₁ := by
            rw [affineConj_affineConj
              (map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr hu_ne)
              (mul_ne_zero ha (inv_ne_zero hu_ne))]
    have haff1_eq : affineConj a₁ b₁ P₁ =
        Polynomial.C a₁ * P₁.comp (Polynomial.C a₁⁻¹ * Polynomial.X + Polynomial.C (-a₁⁻¹ * b₁)) +
          Polynomial.C b₁ := by
      unfold affineConj
      congr 1
      congr 1
      congr 1
      apply Polynomial.ext
      intro n
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> ring
    have ha₁_pow : a₁ ^ (d - 1) = 1 := by
      have htop := congrArg (fun Q : Polynomial ℂ => Q.coeff d) hP₁_conj
      rw [haff1_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          coeff_comp_linear_top hP₁_deg, hP₁_top] at htop
      have hCb : (Polynomial.C b₁).coeff d = 0 := Polynomial.coeff_C_of_ne_zero (by omega)
      simp only [conjPoly, Polynomial.coeff_map, hP₁_top, map_one, one_mul, hCb, add_zero] at htop
      have hpow_d : (a₁⁻¹) ^ d = a₁⁻¹ * (a₁ ^ (d - 1))⁻¹ := by
        rw [inv_pow, ← mul_inv, mul_comm a₁, ← pow_succ]
        congr 2
        omega
      rw [hpow_d] at htop
      have hinv1 : (a₁ ^ (d - 1))⁻¹ = 1 := by
        have : a₁ * (a₁⁻¹ * (a₁ ^ (d - 1))⁻¹) = (a₁ ^ (d - 1))⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ ha₁_ne, one_mul]
        rw [this] at htop
        exact htop.symm
      exact inv_eq_one.mp hinv1
    have ha₁_norm : ‖a₁‖ = 1 := by
      have hnorm_pow : ‖a₁‖ ^ (d - 1) = 1 := by
        rw [← norm_pow, ha₁_pow, norm_one]
      have hd1_pos : 0 < d - 1 := by omega
      have hge : 0 ≤ ‖a₁‖ := norm_nonneg a₁
      nlinarith [pow_left_inj₀ hge zero_le_one (show d - 1 ≠ 0 by omega) |>.mp
        (by simpa [one_pow] using hnorm_pow)]
    have hb₁_zero : b₁ = 0 := by
      have hsub := congrArg (fun Q : Polynomial ℂ => Q.coeff (d - 1)) hP₁_conj
      rw [haff1_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          coeff_comp_linear_sub_one hd2 hP₁_deg, hP₁_top, hP₁_sub] at hsub
      have hCb : (Polynomial.C b₁).coeff (d - 1) = 0 := Polynomial.coeff_C_of_ne_zero (by omega)
      simp only [conjPoly, Polynomial.coeff_map, hP₁_sub, map_zero, one_mul, zero_mul, add_zero,
        hCb] at hsub
      rw [inv_pow, ha₁_pow, inv_one, mul_one] at hsub
      have hmul : a₁ * ((d : ℂ) * (-a₁⁻¹ * b₁)) = -(d : ℂ) * b₁ := by
        field_simp [ha₁_ne]
      rw [hmul] at hsub
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have : (d : ℂ) * b₁ = 0 := by
        rw [← neg_eq_zero, ← neg_mul]
        exact hsub.symm
      exact (mul_eq_zero.mp this).resolve_left hd_ne
    let w : ℂ := Complex.exp (Complex.log a₁ / 2)
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw_sq : w * w = a₁ := by
      simp only [w, ← Complex.exp_add]
      have : Complex.log a₁ / 2 + Complex.log a₁ / 2 = Complex.log a₁ := by ring
      rw [this, Complex.exp_log ha₁_ne]
    have hw_conj : starRingEnd ℂ w = w⁻¹ := by
      simp only [w, ← Complex.exp_conj, ← Complex.exp_neg]
      congr 1
      have hre : (Complex.log a₁).re = 0 := by
        rw [Complex.log_re, ha₁_norm, Real.log_one]
      rw [map_div₀, map_ofNat]
      apply Complex.ext
      · simp [hre]
      · simp; ring
    refine ⟨w * u, w * v, mul_ne_zero hw_ne hu_ne, fun k => ?_⟩
    have hQ : affineConj (w * u) (w * v) P = affineConj w 0 P₁ := by
      rw [hP₁_from_P, affineConj_affineConj hw_ne hu_ne]
      simp
    rw [hQ]
    have hQ_conj : conjPoly (affineConj w 0 P₁) = affineConj w 0 P₁ := by
      rw [conjPoly_affineConj, hw_conj, map_zero, hP₁_conj, hb₁_zero,
          affineConj_affineConj (inv_ne_zero hw_ne) ha₁_ne]
      have hwa : w⁻¹ * a₁ = w := by
        rw [← hw_sq, ← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul]
      simp [hwa]
    have hk := congrArg (fun Q : Polynomial ℂ => Q.coeff k) hQ_conj
    simp only [conjPoly, Polynomial.coeff_map] at hk
    exact Complex.conj_eq_iff_im.mp hk

-- Part 3 & Part 4: Odd-degree antipodal identity & even-degree obstruction

private lemma coeff_revNeg (d : ℕ) (P : Polynomial ℂ) (m : ℕ) :
    (revNeg d P).coeff m =
      if m ≤ d then (-1 : ℂ) ^ (d - m) * P.coeff (d - m) else 0 := by
  unfold revNeg
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ d
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro k _ hne
      simp [Polynomial.coeff_X_pow, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [Polynomial.coeff_X_pow, show m ≠ k by omega]

private lemma coeff_antipodalPartner (d : ℕ) (P : Polynomial ℂ) (m : ℕ) :
    (antipodalPartner d P).coeff m =
      if m ≤ d then (-1 : ℂ) ^ (m + 1) * starRingEnd ℂ (P.coeff (d - m)) else 0 := by
  unfold antipodalPartner
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ d
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro k _ hne
      simp [Polynomial.coeff_X_pow, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [Polynomial.coeff_X_pow, show m ≠ k by omega]

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have ha : (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a % 2) := by
    have : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    conv_lhs => rw [this, pow_add, pow_mul]
    simp
  have hb : (-1 : ℂ) ^ b = (-1 : ℂ) ^ (b % 2) := by
    have : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    conv_lhs => rw [this, pow_add, pow_mul]
    simp
  rw [ha, hb, h]

private lemma eval_revNeg {d : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (revNeg d P).eval z = z ^ d * P.eval (-z⁻¹) := by
  unfold revNeg
  rw [Polynomial.eval_finsetSum]
  have hPeval : P.eval (-z⁻¹) = ∑ j ∈ Finset.range (d + 1), P.coeff j * (-z⁻¹) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [hPeval, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => z ^ d * (P.coeff j * (-z⁻¹) ^ j)) (d + 1)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hsub : d + 1 - 1 - m = d - m := by omega
  rw [hsub]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hneg : (-z⁻¹) ^ (d - m) = (-1 : ℂ) ^ (d - m) * (z ^ (d - m))⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
  rw [hneg]
  have hzpow : z ^ d = z ^ m * z ^ (d - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hzpow]
  have hzdm : z ^ (d - m) ≠ 0 := pow_ne_zero _ hz
  field_simp [hzdm]

private lemma antipodal_odd_degree (d : ℕ) (P : Polynomial ℂ) (hodd : d % 2 = 1)
    (hdeg : P.natDegree ≤ d) :
    let Q := antipodalPartner d P
    conjPoly Q = revNeg d P ∧
    conjPoly P = -revNeg d Q ∧
    ∀ z : ℂ, z ≠ 0 → P.eval (-z⁻¹) ≠ 0 → Q.eval (-z⁻¹) ≠ 0 →
      (conjPoly P).eval z / (conjPoly Q).eval z =
        mobius antipodalMat (P.eval (-z⁻¹) / Q.eval (-z⁻¹)) := by
  dsimp only
  set Q := antipodalPartner d P
  have hQdeg : Q.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_antipodalPartner, if_neg (by omega)]
  have h1 : conjPoly Q = revNeg d P := by
    apply Polynomial.ext
    intro m
    rw [conjPoly, Polynomial.coeff_map, coeff_antipodalPartner, coeff_revNeg]
    by_cases hm : m ≤ d
    · rw [if_pos hm, if_pos hm, map_mul, map_pow, map_neg, map_one,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
      congr 1
      exact neg_one_pow_eq_of_mod_two (by omega)
    · rw [if_neg hm, if_neg hm, map_zero]
  have h2 : conjPoly P = -revNeg d Q := by
    apply Polynomial.ext
    intro m
    rw [conjPoly, Polynomial.coeff_map, Polynomial.coeff_neg, coeff_revNeg]
    by_cases hm : m ≤ d
    · rw [if_pos hm, coeff_antipodalPartner, if_pos (by omega)]
      have hdm : d - (d - m) = m := by omega
      rw [hdm, ← mul_assoc, ← pow_add]
      have hodd_pow : (-1 : ℂ) ^ (d - m + (d - m + 1)) = -1 := by
        have := neg_one_pow_eq_of_mod_two (a := d - m + (d - m + 1)) (b := 1) (by omega)
        simp [this]
      rw [hodd_pow]
      ring
    · rw [if_neg hm, neg_zero]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  refine ⟨h1, h2, fun z hz hPz hQz => ?_⟩
  rw [h1, h2, Polynomial.eval_neg, eval_revNeg hQdeg hz, eval_revNeg hdeg hz]
  unfold mobius antipodalMat
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul, add_zero]
  have hzd : z ^ d ≠ 0 := pow_ne_zero _ hz
  field_simp [hzd, hPz, hQz]

private lemma antipodal_even_obstruction (d : ℕ) (P Q : Polynomial ℂ) (lam : ℂ)
    (heven : d % 2 = 0)
    (hQ : conjPoly Q = Polynomial.C lam * revNeg d P)
    (hP : conjPoly P = Polynomial.C (-lam) * revNeg d Q) :
    P = 0 ∧ Q = 0 := by
  have hP0 : P = 0 := by
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ d
    · have hPm := congrArg (fun R : Polynomial ℂ => R.coeff m) hP
      simp only [conjPoly, Polynomial.coeff_map, Polynomial.coeff_C_mul, coeff_revNeg,
        if_pos hm] at hPm
      have hQdm := congrArg (fun R : Polynomial ℂ => R.coeff (d - m)) hQ
      simp only [conjPoly, Polynomial.coeff_map, Polynomial.coeff_C_mul, coeff_revNeg,
        if_pos (Nat.sub_le d m)] at hQdm
      have hdm : d - (d - m) = m := by omega
      rw [hdm] at hQdm
      have hQval : Q.coeff (d - m) =
          starRingEnd ℂ lam * (-1 : ℂ) ^ m * starRingEnd ℂ (P.coeff m) := by
        have := congrArg (starRingEnd ℂ) hQdm
        simpa [map_mul, map_pow, mul_assoc] using this
      rw [hQval] at hPm
      have hpow_d : (-1 : ℂ) ^ (d - m) * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, show d - m + m = d by omega]
        have := neg_one_pow_eq_of_mod_two (a := d) (b := 0) (by omega)
        simpa using this
      have heq : (1 + lam * starRingEnd ℂ lam) * starRingEnd ℂ (P.coeff m) = 0 := by
        calc (1 + lam * starRingEnd ℂ lam) * starRingEnd ℂ (P.coeff m)
            = starRingEnd ℂ (P.coeff m) +
                lam * starRingEnd ℂ lam * ((-1 : ℂ) ^ (d - m) * (-1 : ℂ) ^ m) *
                  starRingEnd ℂ (P.coeff m) := by rw [hpow_d]; ring
          _ = starRingEnd ℂ (P.coeff m) -
                (-lam * ((-1 : ℂ) ^ (d - m) *
                  (starRingEnd ℂ lam * (-1 : ℂ) ^ m * starRingEnd ℂ (P.coeff m)))) := by ring
          _ = 0 := sub_eq_zero.mpr hPm
      have hne : (1 + lam * starRingEnd ℂ lam) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.zero_re] at hre
        nlinarith [sq_nonneg lam.re, sq_nonneg lam.im]
      have hconj0 : starRingEnd ℂ (P.coeff m) = 0 :=
        (mul_eq_zero.mp heq).resolve_left hne
      exact (map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hconj0
    · have hPm := congrArg (fun R : Polynomial ℂ => R.coeff m) hP
      simp only [conjPoly, Polynomial.coeff_map, Polynomial.coeff_C_mul, coeff_revNeg,
        if_neg hm, mul_zero] at hPm
      exact (map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hPm
  refine ⟨hP0, ?_⟩
  subst hP0
  have hrev0 : revNeg d 0 = 0 := by
    apply Polynomial.ext
    intro m
    rw [coeff_revNeg]
    simp
  rw [hrev0, mul_zero] at hQ
  apply Polynomial.ext
  intro m
  have hm := congrArg (fun R : Polynomial ℂ => R.coeff m) hQ
  simp only [conjPoly, Polynomial.coeff_map, Polynomial.coeff_zero] at hm
  exact (map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hm

theorem OMA.solution : type_of% @OMA.S_mo_69822.main :=
  ⟨⟨mobius_one, mobius_smul, mobius_mul, antipodal_no_descent⟩,
   polynomial_descent,
   antipodal_odd_degree,
   antipodal_even_obstruction⟩
