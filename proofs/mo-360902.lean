import OMAStatements.S_mo_360902

open scoped MatrixGroups
open Matrix
open MvPolynomial

abbrev ic (α : Type*) [Ring α] : ℤ →+* α := Int.castRingHom α

noncomputable abbrev rc : ℚ →+* ℂ := Rat.castHom ℂ

namespace OMA.P_mo_360902

/-! ### Part 1: Symmetric power representations `Sym^r` of `M₂(R)` -/

/-- Upper-triangular elementary unipotent matrix `![![1, t], ![0, 1]]`. -/
def matU {R : Type*} [Ring R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, t; 0, 1]

/-- Lower-triangular elementary unipotent matrix `![![1, 0], ![t, 1]]`. -/
def matL {R : Type*} [Ring R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; t, 1]

/-- Action of a `2 × 2` matrix on `R[X₀, X₁]` by linear substitution on columns. -/
noncomputable def symAlgHom {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval
    ![M 0 0 • X 0 + M 1 0 • X 1,
      M 0 1 • X 0 + M 1 1 • X 1]

lemma symAlgHom_X {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (j : Fin 2) :
    symAlgHom M (X j) =
      M 0 j • X 0 + M 1 j • X 1 := by
  fin_cases j <;> simp [symAlgHom]

lemma symAlgHom_one {R : Type*} [CommRing R] :
    symAlgHom (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  ext j
  fin_cases j <;> simp [symAlgHom]

lemma symAlgHom_mul {R : Type*} [CommRing R] (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    symAlgHom (M₁ * M₂) = (symAlgHom M₁).comp (symAlgHom M₂) := by
  apply algHom_ext
  intro j
  fin_cases j <;>
    simp [symAlgHom, Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def, map_add, map_mul] <;>
    ring

lemma map_symAlgHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (symAlgHom M p) = symAlgHom (M.map f) (MvPolynomial.map f p) := by
  have h : (MvPolynomial.map f).comp (symAlgHom M).toRingHom =
      (symAlgHom (M.map f)).toRingHom.comp (MvPolynomial.map f) := by
    apply ringHom_ext
    · intro c
      simp [symAlgHom]
    · intro j
      fin_cases j <;> simp [symAlgHom, Algebra.smul_def]
  exact DFunLike.congr_fun h p

/-- Degree-`r` monomial exponent vector `(r - i, i)`. -/
noncomputable def degIdx (r : ℕ) (i : Fin (r + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (r - i.1) + Finsupp.single 1 i.1

lemma degIdx_apply_zero (r : ℕ) (i : Fin (r + 1)) : degIdx r i 0 = r - i.1 := by
  simp [degIdx]

lemma degIdx_apply_one (r : ℕ) (i : Fin (r + 1)) : degIdx r i 1 = i.1 := by
  simp [degIdx]

lemma degIdx_injective (r : ℕ) : Function.Injective (degIdx r) := by
  intro i j hij
  have h1 := congr_arg (fun d => d 1) hij
  simp only [degIdx_apply_one] at h1
  exact Fin.ext h1

/-- Basis monomial `X₀^(r - j) * X₁^j`. -/
noncomputable def monom (R : Type*) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    MvPolynomial (Fin 2) R :=
  monomial (degIdx r j) (1 : R)

lemma monom_eq_X_pow (R : Type*) [CommRing R] (r : ℕ) (j : Fin (r + 1)) :
    monom R r j = X 0 ^ (r - j.1) * X 1 ^ j.1 := by
  simp [monom, degIdx, X_pow_eq_monomial, monomial_mul]

lemma map_monom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)
    (j : Fin (r + 1)) :
    MvPolynomial.map f (monom R r j) = monom S r j := by
  simp [monom]

lemma isHomogeneous_symAlgHom_monom {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (r : ℕ) (j : Fin (r + 1)) :
    (symAlgHom M (monom R r j)).IsHomogeneous r := by
  rw [monom_eq_X_pow, map_mul, map_pow, map_pow]
  have hX : ∀ k : Fin 2, (symAlgHom M (X k)).IsHomogeneous 1 := by
    intro k
    rw [symAlgHom_X, Algebra.smul_def, Algebra.smul_def]
    have h0 : (C (M 0 k) * X 0 : MvPolynomial (Fin 2) R).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 2) (M 0 k)).mul (isHomogeneous_X R 0)
    have h1 : (C (M 1 k) * X 1 : MvPolynomial (Fin 2) R).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 2) (M 1 k)).mul (isHomogeneous_X R 1)
    exact h0.add h1
  have h1 := (hX 0).pow (r - j.1)
  have h2 := (hX 1).pow j.1
  have hr : r - j.1 + j.1 = r := Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)
  have hm := h1.mul h2
  simp only [one_mul, hr] at hm
  exact hm

lemma eq_sum_monom_of_isHomogeneous {R : Type*} [CommRing R] {r : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous r) :
    p = ∑ i : Fin (r + 1), coeff (degIdx r i) p • monom R r i := by
  ext d
  rw [coeff_sum]
  have hterm : ∀ i : Fin (r + 1),
      coeff d (coeff (degIdx r i) p • monom R r i) =
        if degIdx r i = d then coeff (degIdx r i) p else 0 := by
    intro i
    rw [coeff_smul, smul_eq_mul, monom, coeff_monomial]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hd : d 0 + d 1 = r
  · have hi1 : d 1 < r + 1 := by omega
    let i₀ : Fin (r + 1) := ⟨d 1, hi1⟩
    have hdeg : degIdx r i₀ = d := by
      ext k
      fin_cases k
      · simp [degIdx, i₀]; omega
      · simp [degIdx, i₀]
    rw [Finset.sum_eq_single i₀]
    · simp [hdeg]
    · intro i _ hne
      have : degIdx r i ≠ d := fun h => hne (degIdx_injective r (h.trans hdeg.symm))
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      have hdeg := hp hne
      have hsum : (Finsupp.weight 1) d = d 0 + d 1 := by
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
      exact hd (hsum.symm.trans hdeg)
    · intro i _
      have : degIdx r i ≠ d := by
        intro h
        apply hd
        rw [← h, degIdx_apply_zero, degIdx_apply_one]
        exact Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)
      simp [this]

/-- Matrix of `Sym^r(M)` in the monomial basis `X₀^(r - j) * X₁^j`. -/
noncomputable def symMat (r : ℕ) {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun i j => coeff (degIdx r i) (symAlgHom M (monom R r j))

lemma symMat_one (r : ℕ) {R : Type*} [CommRing R] :
    symMat r (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  simp only [symMat, of_apply, symAlgHom_one, AlgHom.id_apply, monom,
    coeff_monomial, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : degIdx r j ≠ degIdx r i := fun heq => h (degIdx_injective r heq)
    simp [h', Ne.symm h]

lemma symMat_mul (r : ℕ) {R : Type*} [CommRing R] (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    symMat r (M₁ * M₂) = symMat r M₁ * symMat r M₂ := by
  ext i j
  simp only [symMat, of_apply, symAlgHom_mul, AlgHom.comp_apply, Matrix.mul_apply]
  conv_lhs => rw [eq_sum_monom_of_isHomogeneous (isHomogeneous_symAlgHom_monom M₂ r j)]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, mul_comm]

lemma symMat_map (r : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (symMat r M).map f = symMat r (M.map f) := by
  ext i j
  simp only [Matrix.map_apply, symMat, of_apply]
  rw [← coeff_map, map_symAlgHom, map_monom]

lemma symMat_matU_apply (r : ℕ) {R : Type*} [CommRing R] (t : R) (i j : Fin (r + 1)) :
    symMat r (matU t) i j =
      if i.1 ≤ j.1 then (j.1.choose i.1 : R) * t ^ (j.1 - i.1) else 0 := by
  have hX0 : symAlgHom (matU t) (X 0) = X 0 := by
    simp [symAlgHom_X, matU]
  have hX1 : symAlgHom (matU t) (X 1) = t • X 0 + X 1 := by
    simp [symAlgHom_X, matU]
  simp only [symMat, of_apply, monom_eq_X_pow, map_mul, map_pow, hX0, hX1]
  rw [add_comm (t • X 0) (X 1), add_pow, Finset.mul_sum,
    coeff_sum]
  have hterm : ∀ k ∈ Finset.range (j.1 + 1),
      coeff (degIdx r i)
        (X 0 ^ (r - j.1) *
          (X 1 ^ k * (t • X 0) ^ (j.1 - k) *
            (j.1.choose k : MvPolynomial (Fin 2) R))) =
        if k = i.1 then (j.1.choose i.1 : R) * t ^ (j.1 - i.1) else 0 := by
    intro k hk
    have hkj : k ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsmul : (t • X 0 : MvPolynomial (Fin 2) R) ^ (j.1 - k) =
        C (t ^ (j.1 - k)) * X 0 ^ (j.1 - k) := by
      rw [Algebra.smul_def, mul_pow, ← map_pow]; rfl
    have hexp : X 0 ^ (r - j.1) *
        (X 1 ^ k * (t • X 0) ^ (j.1 - k) *
          (j.1.choose k : MvPolynomial (Fin 2) R)) =
        monomial (Finsupp.single 0 (r - k) + Finsupp.single 1 k)
          ((j.1.choose k : R) * t ^ (j.1 - k)) := by
      rw [hsmul]
      have hrk : r - j.1 + (j.1 - k) = r - k := by omega
      calc X 0 ^ (r - j.1) *
            (X 1 ^ k * (C (t ^ (j.1 - k)) * X 0 ^ (j.1 - k)) *
              (j.1.choose k : MvPolynomial (Fin 2) R))
          = C ((j.1.choose k : R) * t ^ (j.1 - k)) *
              (X 0 ^ (r - j.1 + (j.1 - k)) * X 1 ^ k) := by
            rw [map_mul, map_natCast, pow_add]; ring
        _ = monomial (Finsupp.single 0 (r - k) + Finsupp.single 1 k)
              ((j.1.choose k : R) * t ^ (j.1 - k)) := by
            rw [hrk, X_pow_eq_monomial, X_pow_eq_monomial,
              monomial_mul, C_mul_monomial, mul_one, mul_one]
    rw [hexp, coeff_monomial]
    have hiff : Finsupp.single 0 (r - k) + Finsupp.single 1 k = degIdx r i ↔ k = i.1 := by
      constructor
      · intro h
        have h1 := congr_arg (fun d => d 1) h
        simpa [degIdx] using h1
      · intro h
        subst h
        rfl
    rw [if_congr hiff rfl rfl]
    split_ifs with h1
    · rw [h1]
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hij : i.1 ≤ j.1
  · rw [if_pos hij, Finset.sum_ite_eq']
    simp [Finset.mem_range, Nat.lt_succ_of_le hij]
  · rw [if_neg hij, Finset.sum_eq_zero]
    intro k hk
    have hkj : k ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [if_neg (by omega)]

lemma symMat_matU_det (r : ℕ) {R : Type*} [CommRing R] (t : R) :
    (symMat r (matU t)).det = 1 := by
  have htri : (symMat r (matU t)).IsUpperTriangular := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    rw [symMat_matU_apply, if_neg (by omega)]
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro i _
  rw [symMat_matU_apply, if_pos le_rfl, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one]

lemma symMat_matL_apply (r : ℕ) {R : Type*} [CommRing R] (t : R) (i j : Fin (r + 1)) :
    symMat r (matL t) i j =
      if j.1 ≤ i.1 then ((r - j.1).choose (i.1 - j.1) : R) * t ^ (i.1 - j.1) else 0 := by
  have hX0 : symAlgHom (matL t) (X 0) = X 0 + t • X 1 := by
    simp [symAlgHom_X, matL]
  have hX1 : symAlgHom (matL t) (X 1) = X 1 := by
    simp [symAlgHom_X, matL]
  simp only [symMat, of_apply, monom_eq_X_pow, map_mul, map_pow, hX0, hX1]
  rw [add_comm (X 0) (t • X 1), add_pow, Finset.sum_mul,
    coeff_sum]
  have hterm : ∀ k ∈ Finset.range (r - j.1 + 1),
      coeff (degIdx r i)
        ((t • X 1) ^ k * X 0 ^ (r - j.1 - k) *
          ((r - j.1).choose k : MvPolynomial (Fin 2) R) * X 1 ^ j.1) =
        if j.1 + k = i.1 then ((r - j.1).choose k : R) * t ^ k else 0 := by
    intro k hk
    have hkj : k ≤ r - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsmul : (t • X 1 : MvPolynomial (Fin 2) R) ^ k =
        C (t ^ k) * X 1 ^ k := by
      rw [Algebra.smul_def, mul_pow, ← map_pow]; rfl
    have hexp : (t • X 1) ^ k * X 0 ^ (r - j.1 - k) *
          ((r - j.1).choose k : MvPolynomial (Fin 2) R) * X 1 ^ j.1 =
        monomial (Finsupp.single 0 (r - (j.1 + k)) + Finsupp.single 1 (j.1 + k))
          (((r - j.1).choose k : R) * t ^ k) := by
      rw [hsmul]
      have hrk : r - j.1 - k = r - (j.1 + k) := by omega
      calc C (t ^ k) * X 1 ^ k * X 0 ^ (r - j.1 - k) *
              ((r - j.1).choose k : MvPolynomial (Fin 2) R) * X 1 ^ j.1
          = C (((r - j.1).choose k : R) * t ^ k) *
              (X 0 ^ (r - j.1 - k) * X 1 ^ (j.1 + k)) := by
            rw [map_mul, map_natCast, pow_add]; ring
        _ = monomial (Finsupp.single 0 (r - (j.1 + k)) + Finsupp.single 1 (j.1 + k))
              (((r - j.1).choose k : R) * t ^ k) := by
            rw [hrk, X_pow_eq_monomial, X_pow_eq_monomial,
              monomial_mul, C_mul_monomial, mul_one, mul_one]
    rw [hexp, coeff_monomial]
    have hiff : Finsupp.single 0 (r - (j.1 + k)) + Finsupp.single 1 (j.1 + k) = degIdx r i ↔
        j.1 + k = i.1 := by
      constructor
      · intro h
        have h1 := congr_arg (fun d => d 1) h
        simpa [degIdx] using h1
      · intro h
        rw [h]; rfl
    exact if_congr hiff rfl rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hji : j.1 ≤ i.1
  · rw [if_pos hji]
    have hmem : i.1 - j.1 ∈ Finset.range (r - j.1 + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (i.1 - j.1)]
    · rw [if_pos (by omega)]
    · intro k _ hne
      rw [if_neg (by omega)]
    · intro h
      exact absurd hmem h
  · rw [if_neg hji, Finset.sum_eq_zero]
    intro k _
    rw [if_neg (by omega)]

lemma symMat_matL_det (r : ℕ) {R : Type*} [CommRing R] (t : R) :
    (symMat r (matL t)).det = 1 := by
  have htri : (symMat r (matL t)).IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    rw [symMat_matL_apply, if_neg (by omega)]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  rw [symMat_matL_apply, if_pos le_rfl, Nat.sub_self, Nat.choose_zero_right, pow_zero, mul_one,
    Nat.cast_one]

lemma symMat_det_of_det_eq_one {K : Type*} [Field K] (r : ℕ) (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M.det = 1) : (symMat r M).det = 1 := by
  have hcase : ∀ N : Matrix (Fin 2) (Fin 2) K, N.det = 1 → N 1 0 ≠ 0 → (symMat r N).det = 1 := by
    intro N hN hc
    have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by simpa [Matrix.det_fin_two] using hN
    have hfac : N = matU ((N 0 0 - 1) / N 1 0) * matL (N 1 0) * matU ((N 1 1 - 1) / N 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matU, matL, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hc]; ring
      · field_simp [hc]; linear_combination -hdet
      · field_simp [hc]; ring
    rw [hfac, symMat_mul, symMat_mul, Matrix.det_mul, Matrix.det_mul,
      symMat_matU_det, symMat_matL_det, symMat_matU_det, one_mul, one_mul]
  by_cases hc : M 1 0 ≠ 0
  · exact hcase M hM hc
  · push Not at hc
    have hdet : M 0 0 * M 1 1 = 1 := by
      have := Matrix.det_fin_two M
      rw [hM, hc, mul_zero, sub_zero] at this
      exact this.symm
    have ha : M 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    let M' := matL (1 : K) * M
    have hM'det : M'.det = 1 := by
      rw [Matrix.det_mul, hM, mul_one]
      simp [matL, Matrix.det_fin_two]
    have hM'c : M' 1 0 ≠ 0 := by
      have h10 : M' 1 0 = M 0 0 := by
        change (matL (1 : K) * M) 1 0 = M 0 0
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [matL, hc]
      rw [h10]
      exact ha
    have h1 := hcase M' hM'det hM'c
    rw [show M' = matL 1 * M from rfl, symMat_mul, Matrix.det_mul, symMat_matL_det, one_mul] at h1
    exact h1

lemma coeff_linear_pow {R : Type*} [CommRing R] (u v : R) (r : ℕ) (i : Fin (r + 1)) :
    coeff (degIdx r i)
      ((u • X 0 + v • X 1 : MvPolynomial (Fin 2) R) ^ r) =
      (r.choose i.1 : R) * u ^ (r - i.1) * v ^ i.1 := by
  rw [add_comm (u • X 0) (v • X 1), add_pow, coeff_sum]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      coeff (degIdx r i)
        ((v • X 1 : MvPolynomial (Fin 2) R) ^ k *
          (u • X 0) ^ (r - k) * (r.choose k : MvPolynomial (Fin 2) R)) =
        if k = i.1 then (r.choose i.1 : R) * u ^ (r - i.1) * v ^ i.1 else 0 := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (v • X 1 : MvPolynomial (Fin 2) R) ^ k =
        C (v ^ k) * X 1 ^ k := by
      rw [Algebra.smul_def, mul_pow, ← map_pow]; rfl
    have h2 : (u • X 0 : MvPolynomial (Fin 2) R) ^ (r - k) =
        C (u ^ (r - k)) * X 0 ^ (r - k) := by
      rw [Algebra.smul_def, mul_pow, ← map_pow]; rfl
    have hexp : (v • X 1 : MvPolynomial (Fin 2) R) ^ k *
          (u • X 0) ^ (r - k) * (r.choose k : MvPolynomial (Fin 2) R) =
        monomial (Finsupp.single 0 (r - k) + Finsupp.single 1 k)
          ((r.choose k : R) * u ^ (r - k) * v ^ k) := by
      rw [h1, h2]
      calc C (v ^ k) * X 1 ^ k *
              (C (u ^ (r - k)) * X 0 ^ (r - k)) *
              (r.choose k : MvPolynomial (Fin 2) R)
          = C ((r.choose k : R) * u ^ (r - k) * v ^ k) *
              (X 0 ^ (r - k) * X 1 ^ k) := by
            rw [map_mul, map_mul, map_natCast]; ring
        _ = monomial (Finsupp.single 0 (r - k) + Finsupp.single 1 k)
              ((r.choose k : R) * u ^ (r - k) * v ^ k) := by
            rw [X_pow_eq_monomial, X_pow_eq_monomial,
              monomial_mul, C_mul_monomial, mul_one, mul_one]
    rw [hexp, coeff_monomial]
    have hiff : Finsupp.single 0 (r - k) + Finsupp.single 1 k = degIdx r i ↔ k = i.1 := by
      constructor
      · intro h
        have h1' := congr_arg (fun d => d 1) h
        simpa [degIdx] using h1'
      · intro h; subst h; rfl
    rw [if_congr hiff rfl rfl]
    split_ifs with hA
    · rw [hA]
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range, i.2]

lemma symMat_ker_subset {r : ℕ} (hr : 1 ≤ r) (g : SL(2, ℂ)) (hg : symMat r g.1 = 1) :
    g.1 = 1 ∨ g.1 = -1 := by
  have hcol : ∀ (i j : Fin (r + 1)),
      coeff (degIdx r i) (symAlgHom g.1 (monom ℂ r j)) = if i = j then 1 else 0 := by
    intro i j
    have := congr_fun (congr_fun hg i) j
    simpa [symMat, Matrix.one_apply] using this
  let a := g.1 0 0
  let b := g.1 0 1
  let c := g.1 1 0
  let d := g.1 1 1
  have h0 : symAlgHom g.1 (monom ℂ r 0) = (a • X 0 + c • X 1) ^ r := by
    simp [monom_eq_X_pow, symAlgHom_X, a, c]
  have hr_col : symAlgHom g.1 (monom ℂ r ⟨r, Nat.lt_succ_self r⟩) =
      (b • X 0 + d • X 1) ^ r := by
    simp [monom_eq_X_pow, symAlgHom_X, b, d]
  have ha_pow : a ^ r = 1 := by
    have := hcol 0 0
    rw [h0, coeff_linear_pow] at this
    simpa using this
  have ha_ne : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at ha_pow
    exact zero_ne_one ha_pow
  have hc0 : c = 0 := by
    have := hcol ⟨1, by omega⟩ 0
    rw [h0, coeff_linear_pow] at this
    have hne : (⟨1, by omega⟩ : Fin (r + 1)) ≠ 0 := by simp [Fin.ext_iff]
    rw [if_neg hne, Nat.choose_one_right, pow_one] at this
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : a ^ (r - 1) ≠ 0 := pow_ne_zero _ ha_ne
    have hmul : ((r : ℂ) * a ^ (r - 1)) * c = 0 := this
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hrC hpow)
  have hd_pow : d ^ r = 1 := by
    have := hcol ⟨r, Nat.lt_succ_self r⟩ ⟨r, Nat.lt_succ_self r⟩
    rw [hr_col, coeff_linear_pow] at this
    simpa using this
  have hd_ne : d ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hd_pow
    exact zero_ne_one hd_pow
  have hb0 : b = 0 := by
    have := hcol ⟨r - 1, by omega⟩ ⟨r, Nat.lt_succ_self r⟩
    rw [hr_col, coeff_linear_pow] at this
    have hne : (⟨r - 1, by omega⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
      simp only [ne_eq, Fin.mk.injEq]; omega
    rw [if_neg hne] at this
    have hsub : r - (r - 1) = 1 := by omega
    rw [hsub, pow_one] at this
    have hch : r.choose (r - 1) = r := by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r), hsub, Nat.choose_one_right]
    rw [hch] at this
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : d ^ (r - 1) ≠ 0 := pow_ne_zero _ hd_ne
    have hmul : ((r : ℂ) * d ^ (r - 1)) * b = 0 := by linear_combination this
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hrC hpow)
  have had_pow : a ^ (r - 1) * d = 1 := by
    have := hcol ⟨1, by omega⟩ ⟨1, by omega⟩
    rw [if_pos rfl] at this
    have h1 : symAlgHom g.1 (monom ℂ r ⟨1, by omega⟩) =
        (a ^ (r - 1) * d) • monom ℂ r ⟨1, by omega⟩ := by
      rw [monom_eq_X_pow, map_mul, map_pow, map_pow, symAlgHom_X, symAlgHom_X]
      change (a • X 0 + c • X 1) ^ (r - 1) *
          (b • X 0 + d • X 1) ^ 1 = _
      rw [hb0, hc0, zero_smul, zero_smul, add_zero, zero_add, pow_one]
      simp only [Algebra.smul_def, mul_pow, ← map_pow, map_mul, pow_one]
      ring
    rw [h1, coeff_smul, smul_eq_mul, monom, coeff_monomial,
      if_pos rfl, mul_one] at this
    exact this
  have hda : d = a := by
    have h1 : a * (a ^ (r - 1) * d) = a ^ r * d := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
    rw [had_pow, mul_one, ha_pow, one_mul] at h1
    exact h1.symm
  have had : a * d = 1 := by
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    change a * d - b * c = 1 at hdet
    rw [hb0, hc0, mul_zero, sub_zero] at hdet
    exact hdet
  rw [hda] at had
  have ha1 : a = 1 ∨ a = -1 := sq_eq_one_iff.mp (by rw [sq]; exact had)
  rcases ha1 with ha1 | ha1
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hda, hb0, hc0]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hda, hb0, hc0]

/-! ### Part 2: Cyclic nilpotent block of `symMat r (matU 1) - 1` over `ℚ` -/

/-- Model single-block nilpotent matrix `Sym^r(T) - I` over `ℚ`. -/
noncomputable def nilpModel (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
  symMat r (matU (1 : ℚ)) - 1

lemma nilpModel_apply (r : ℕ) (i j : Fin (r + 1)) :
    nilpModel r i j = if i.1 < j.1 then (j.1.choose i.1 : ℚ) else 0 := by
  simp only [nilpModel, Matrix.sub_apply, symMat_matU_apply, one_pow, mul_one, Matrix.one_apply]
  by_cases hlt : i.1 < j.1
  · have hle : i.1 ≤ j.1 := Nat.le_of_lt hlt
    have hne : i ≠ j := fun h => by subst h; omega
    simp [hlt, hle, hne]
  · by_cases heq : i = j
    · subst heq; simp
    · have hgt : ¬ i.1 ≤ j.1 := by
        intro hle
        exact heq (Fin.ext (by omega))
      simp [hlt, heq, hgt]

lemma nilpModel_pow_eq_zero_of_lt (r : ℕ) :
    ∀ (k : ℕ) (i j : Fin (r + 1)), j.1 < i.1 + k → (nilpModel r ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp [pow_zero, hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases him : i.1 < m.1
    · rw [ih m j (by omega), mul_zero]
    · rw [nilpModel_apply, if_neg him, zero_mul]

lemma nilpModel_pow_succ_eq_zero (r : ℕ) : nilpModel r ^ (r + 1) = 0 := by
  ext i j
  exact nilpModel_pow_eq_zero_of_lt r (r + 1) i j (by omega)

lemma nilpModel_pow_ne_zero (r : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r),
      (nilpModel r ^ k) ⟨r - k, by omega⟩ ⟨r, Nat.lt_succ_self r⟩ ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [pow_zero]
  | succ k ih =>
    intro hk
    rw [pow_succ', Matrix.mul_apply]
    let m₀ : Fin (r + 1) := ⟨r - k, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · apply mul_ne_zero
      · rw [nilpModel_apply, if_pos (show r - (k + 1) < r - k by omega)]
        have hch : (r - k).choose (r - (k + 1)) = r - k := by
          rw [← Nat.choose_symm (by omega : r - (k + 1) ≤ r - k)]
          have hsub : r - k - (r - (k + 1)) = 1 := by omega
          rw [hsub, Nat.choose_one_right]
        rw [hch]
        exact Nat.cast_ne_zero.mpr (by omega)
      · exact ih (by omega)
    · intro m _ hne
      by_cases h1 : r - (k + 1) < m.1
      · have h2 : r < m.1 + k := by
          have hmne : m.1 ≠ r - k := fun h => hne (Fin.ext h)
          omega
        rw [nilpModel_pow_eq_zero_of_lt r k m ⟨r, Nat.lt_succ_self r⟩ h2, mul_zero]
      · rw [nilpModel_apply, if_neg h1, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ m₀) h

/-- Cyclic linear independence lemma: if `f^(r+1) = 0` and `f^r v ≠ 0`, then
`v, f v, ..., f^r v` are linearly independent. -/
lemma linearIndependent_iter_of_nilpotent {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (r : ℕ) (v : V) (hf0 : f ^ (r + 1) = 0) (hv : (f ^ r) v ≠ 0) :
    LinearIndependent ℚ (fun j : Fin (r + 1) => (f ^ j.1) v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : ∀ m : ℕ, (hm : m ≤ r) → c ⟨m, by omega⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hact := congr_arg (f ^ (r - m)) hc
      rw [map_zero, map_sum] at hact
      have hterm : ∀ j : Fin (r + 1),
          (f ^ (r - m)) (c j • (f ^ j.1) v) =
            if j.1 = m then c ⟨m, by omega⟩ • (f ^ r) v else 0 := by
        intro j
        rw [map_smul, ← Module.End.mul_apply, ← pow_add]
        by_cases hlt : j.1 < m
        · rw [if_neg (by omega), ih j.1 hlt (by omega), zero_smul]
        · by_cases heq : j.1 = m
          · have hj : j = ⟨m, by omega⟩ := Fin.ext heq
            rw [hj, if_pos rfl, Nat.sub_add_cancel hm]
          · rw [if_neg heq]
            have hge : r + 1 ≤ r - m + j.1 := by omega
            have hpow : f ^ (r - m + j.1) = 0 := by
              rw [← Nat.add_sub_of_le hge, pow_add, hf0, zero_mul]
            rw [hpow, LinearMap.zero_apply, smul_zero]
      simp_rw [hterm] at hact
      rw [Finset.sum_eq_single ⟨m, by omega⟩] at hact
      · rw [if_pos rfl] at hact
        exact (smul_eq_zero.mp hact).resolve_right hv
      · intro j _ hne
        rw [if_neg (fun h => hne (Fin.ext h))]
      · intro h
        exact absurd (Finset.mem_univ _) h
  intro j
  exact hzero j.1 (Nat.le_of_lt_succ j.2)

/-- Basis of `Fin (r + 1) → ℚ` given by the cyclic orbit of `e_r` under `nilpModel r`. -/
noncomputable def nilpModelBasis (r : ℕ) : Module.Basis (Fin (r + 1)) ℚ (Fin (r + 1) → ℚ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (by
      have hind := linearIndependent_iter_of_nilpotent
        (Matrix.toLin' (nilpModel r)) r (Pi.single ⟨r, Nat.lt_succ_self r⟩ (1 : ℚ))
        (by rw [← Matrix.toLin'_pow, nilpModel_pow_succ_eq_zero, map_zero])
        (by
          rw [← Matrix.toLin'_pow]
          intro h
          have h0 := congr_fun h ⟨0, Nat.zero_lt_succ r⟩
          simp only [Matrix.toLin'_apply, Matrix.mulVec_single, Pi.zero_apply] at h0
          exact nilpModel_pow_ne_zero r r le_rfl (by simpa using h0))
      exact hind)
    (by simp)

lemma nilpModelBasis_apply (r : ℕ) (j : Fin (r + 1)) :
    nilpModelBasis r j = (nilpModel r ^ j.1).mulVec (Pi.single ⟨r, Nat.lt_succ_self r⟩ 1) := by
  simp only [nilpModelBasis, coe_basisOfLinearIndependentOfCardEqFinrank, ← Matrix.toLin'_pow,
    Matrix.toLin'_apply]

/-! ### Part 3: Jordan decomposition of nilpotent endomorphisms over `ℚ` -/

lemma exists_functional_eq_one {V : Type} [AddCommGroup V] [Module ℚ V] {w : V} (hw : w ≠ 0) :
    ∃ α : V →ₗ[ℚ] ℚ, α w = 1 := by
  let b := Module.Basis.ofVectorSpace ℚ V
  have hrepr : b.repr w ≠ 0 := by
    intro h
    exact hw (b.repr.injective (by simpa using h))
  obtain ⟨ι₀, hι₀⟩ : ∃ i, b.repr w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr (Finsupp.ext h)
  refine ⟨(b.repr w ι₀)⁻¹ • b.coord ι₀, ?_⟩
  simp [Module.Basis.coord_apply, inv_mul_cancel₀ hι₀]

lemma nilpotent_sym_decomp :
    ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
      Module.finrank ℚ V = d →
      ∀ (f : Module.End ℚ V), IsNilpotent f →
        ∃ (r : ℕ) (rs : Fin r → ℕ)
          (e : V ≃ₗ[ℚ] ((s : Fin r) → (Fin (rs s + 1) → ℚ))),
          ∀ (v : V) (s : Fin r),
            e (f v) s = (nilpModel (rs s)).mulVec (e v s) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd f hf
    by_cases hd0 : d = 0
    · subst hd0
      have : Subsingleton V := Module.finrank_zero_iff.mp hd
      refine ⟨0, Fin.elim0,
        { toFun := fun _ s => Fin.elim0 s
          invFun := fun _ => 0
          left_inv := fun v => Subsingleton.elim _ _
          right_inv := fun g => funext fun s => Fin.elim0 s
          map_add' := fun _ _ => funext fun s => Fin.elim0 s
          map_smul' := fun _ _ => funext fun s => Fin.elim0 s },
        fun _ s => Fin.elim0 s⟩
    · have hdpos : 0 < Module.finrank ℚ V := by omega
      have : Nontrivial V := Module.finrank_pos_iff.mp hdpos
      classical
      let k := Nat.find hf
      have hk : f ^ k = 0 := Nat.find_spec hf
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hk
        obtain ⟨x, hx⟩ := exists_ne (0 : V)
        have : x = 0 := by
          have := congr_arg (fun g : Module.End ℚ V => g x) hk
          simpa using this
        exact hx this
      let r₀ := k - 1
      have hr₀_succ : r₀ + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      have hf_succ : f ^ (r₀ + 1) = 0 := by rwa [hr₀_succ]
      have hf_r₀ : f ^ r₀ ≠ 0 := Nat.find_min hf (by omega : r₀ < k)
      obtain ⟨v, hv⟩ : ∃ v : V, (f ^ r₀) v ≠ 0 := by
        by_contra h
        push Not at h
        exact hf_r₀ (LinearMap.ext h)
      have hv_indep := linearIndependent_iter_of_nilpotent f r₀ v hf_succ hv
      let W : Submodule ℚ V := Submodule.span ℚ (Set.range (fun j : Fin (r₀ + 1) => (f ^ j.1) v))
      let bW : Module.Basis (Fin (r₀ + 1)) ℚ W := Module.Basis.span hv_indep
      have hW_finrank : Module.finrank ℚ W = r₀ + 1 := by
        rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
      have hW_inv : ∀ w ∈ W, f w ∈ W := by
        intro w hw
        have hw' : (⟨w, hw⟩ : W) = ∑ j : Fin (r₀ + 1), bW.repr ⟨w, hw⟩ j • bW j :=
          (bW.sum_repr ⟨w, hw⟩).symm
        have hval : w = ∑ j : Fin (r₀ + 1), bW.repr ⟨w, hw⟩ j • (f ^ j.1) v := by
          have h := congr_arg Subtype.val hw'
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
          refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
          congr 1
          exact Module.Basis.coe_span_apply hv_indep j
        rw [hval, map_sum]
        refine Submodule.sum_mem W fun j _ => ?_
        rw [map_smul]
        refine Submodule.smul_mem W _ ?_
        rw [← Module.End.mul_apply, ← pow_succ']
        by_cases hj : j.1 + 1 < r₀ + 1
        · exact Submodule.subset_span ⟨⟨j.1 + 1, hj⟩, rfl⟩
        · have hj' : j.1 + 1 = r₀ + 1 := by omega
          rw [hj', hf_succ, LinearMap.zero_apply]
          exact W.zero_mem
      obtain ⟨α, hα⟩ := exists_functional_eq_one hv
      let Φ : V →ₗ[ℚ] (Fin (r₀ + 1) → ℚ) :=
        { toFun := fun x j => α ((f ^ j.1) x)
          map_add' := fun x y => by ext j; simp
          map_smul' := fun c x => by ext j; simp }
      let U : Submodule ℚ V := LinearMap.ker Φ
      have hU_inv : ∀ u ∈ U, f u ∈ U := by
        intro u hu
        rw [LinearMap.mem_ker] at hu ⊢
        ext j
        change α ((f ^ j.1) (f u)) = 0
        rw [← Module.End.mul_apply, ← pow_succ]
        by_cases hj : j.1 + 1 < r₀ + 1
        · exact congr_fun hu ⟨j.1 + 1, hj⟩
        · have hj' : j.1 + 1 = r₀ + 1 := by omega
          rw [hj', hf_succ, LinearMap.zero_apply, map_zero]
      have hWU_disj : Disjoint W U := by
        rw [Submodule.disjoint_def]
        intro w hwW hwU
        let c := bW.repr ⟨w, hwW⟩
        have hval : w = ∑ j : Fin (r₀ + 1), c j • (f ^ j.1) v := by
          have h := congr_arg Subtype.val (bW.sum_repr ⟨w, hwW⟩).symm
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
          refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
          congr 1
          exact Module.Basis.coe_span_apply hv_indep j
        have hc0 : ∀ m : ℕ, (hm : m ≤ r₀) → c ⟨m, by omega⟩ = 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | h m ihm =>
            intro hm
            have hΦ : α ((f ^ (r₀ - m)) w) = 0 := congr_fun (LinearMap.mem_ker.mp hwU) ⟨r₀ - m, by omega⟩
            rw [hval, map_sum, map_sum] at hΦ
            have hterm : ∀ j : Fin (r₀ + 1),
                α ((f ^ (r₀ - m)) (c j • (f ^ j.1) v)) =
                  if j.1 = m then c ⟨m, by omega⟩ else 0 := by
              intro j
              rw [map_smul, map_smul, smul_eq_mul, ← Module.End.mul_apply, ← pow_add]
              by_cases hlt : j.1 < m
              · rw [if_neg (by omega), ihm j.1 hlt (by omega), zero_mul]
              · by_cases heq : j.1 = m
                · have hj : j = ⟨m, by omega⟩ := Fin.ext heq
                  rw [hj, if_pos rfl, Nat.sub_add_cancel hm, hα, mul_one]
                · rw [if_neg heq]
                  have hge : r₀ + 1 ≤ r₀ - m + j.1 := by omega
                  have hpow : f ^ (r₀ - m + j.1) = 0 := by
                    rw [← Nat.add_sub_of_le hge, pow_add, hf_succ, zero_mul]
                  rw [hpow, LinearMap.zero_apply, map_zero, mul_zero]
            simp_rw [hterm] at hΦ
            rw [Finset.sum_eq_single ⟨m, by omega⟩] at hΦ
            · simpa using hΦ
            · intro j _ hne
              rw [if_neg (fun h => hne (Fin.ext h))]
            · intro h
              exact absurd (Finset.mem_univ _) h
        rw [hval]
        apply Finset.sum_eq_zero
        intro j _
        rw [hc0 j.1 (Nat.le_of_lt_succ j.2), zero_smul]
      have hWU_top : W ⊔ U = ⊤ := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Φ
        have hrange_le : Module.finrank ℚ (LinearMap.range Φ) ≤ r₀ + 1 := by
          have := Submodule.finrank_le (LinearMap.range Φ)
          simpa using this
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W U
        have hinf : Module.finrank ℚ ↥(W ⊓ U) = 0 := by
          rw [hWU_disj.eq_bot, finrank_bot]
        have hle_V : Module.finrank ℚ ↥(W ⊔ U) ≤ Module.finrank ℚ V := Submodule.finrank_le (W ⊔ U)
        have hge_V : Module.finrank ℚ V ≤ Module.finrank ℚ ↥(W ⊔ U) := by
          change Module.finrank ℚ (LinearMap.range Φ) + Module.finrank ℚ U = Module.finrank ℚ V at hrn
          omega
        exact Submodule.eq_top_of_finrank_eq (le_antisymm hle_V hge_V)
      have hcompl : IsCompl W U := ⟨hWU_disj, codisjoint_iff.mpr hWU_top⟩
      have hU_lt : Module.finrank ℚ U < d := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W U
        rw [hWU_top, finrank_top, hWU_disj.eq_bot, finrank_bot, add_zero, hW_finrank] at hsup
        omega
      let fU : Module.End ℚ U := f.restrict hU_inv
      have hfU : IsNilpotent fU := by
        refine ⟨r₀ + 1, ?_⟩
        ext ⟨u, hu⟩
        have hpow : ∀ m (x : U), ((fU ^ m) x).1 = (f ^ m) x.1 := by
          intro m
          induction m with
          | zero => intro x; rfl
          | succ m ihm =>
            intro x
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            exact congr_arg f (ihm x)
        change ((fU ^ (r₀ + 1)) ⟨u, hu⟩).1 = 0
        rw [hpow, hf_succ, LinearMap.zero_apply]
      obtain ⟨r', rs', eU, heU⟩ := ih (Module.finrank ℚ U) hU_lt U rfl fU hfU
      let eW : W ≃ₗ[ℚ] (Fin (r₀ + 1) → ℚ) := bW.equiv (nilpModelBasis r₀) (Equiv.refl _)
      have heW : ∀ w : W, eW ⟨f w.1, hW_inv w.1 w.2⟩ = (nilpModel r₀).mulVec (eW w) := by
        intro w
        have hw_sum : w = ∑ j : Fin (r₀ + 1), bW.repr w j • bW j := (bW.sum_repr w).symm
        have hfw : (⟨f w.1, hW_inv w.1 w.2⟩ : W) =
            ∑ j : Fin (r₀ + 1), bW.repr w j • ⟨f (bW j).1, hW_inv (bW j).1 (bW j).2⟩ := by
          apply Subtype.ext
          change f w.1 = (∑ j : Fin (r₀ + 1), bW.repr w j • (⟨f (bW j).1, hW_inv (bW j).1 (bW j).2⟩ : W)).1
          have hwval : w.1 = ∑ j : Fin (r₀ + 1), bW.repr w j • (bW j).1 := by
            have := congr_arg Subtype.val hw_sum
            simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
          rw [hwval, map_sum, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]; rfl
        rw [hfw, map_sum]
        conv_rhs => rw [hw_sum, map_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, Matrix.mulVec_smul]
        congr 1
        have hbj : (bW j).1 = (f ^ j.1) v := Module.Basis.coe_span_apply hv_indep j
        have heW_bj : eW (bW j) = (nilpModel r₀ ^ j.1).mulVec (Pi.single ⟨r₀, Nat.lt_succ_self r₀⟩ 1) := by
          simp [eW, nilpModelBasis_apply]
        rw [heW_bj, Matrix.mulVec_mulVec, ← pow_succ']
        by_cases hj : j.1 + 1 < r₀ + 1
        · have hstep : (⟨f (bW j).1, hW_inv (bW j).1 (bW j).2⟩ : W) = bW ⟨j.1 + 1, hj⟩ := by
            apply Subtype.ext
            change f (bW j).1 = (bW ⟨j.1 + 1, hj⟩).1
            rw [hbj, Module.Basis.coe_span_apply hv_indep ⟨j.1 + 1, hj⟩,
              ← Module.End.mul_apply, ← pow_succ']
          rw [hstep]
          simp [eW, nilpModelBasis_apply]
        · have hj' : j.1 + 1 = r₀ + 1 := by omega
          have hstep : (⟨f (bW j).1, hW_inv (bW j).1 (bW j).2⟩ : W) = 0 := by
            apply Subtype.ext
            change f (bW j).1 = 0
            rw [hbj, ← Module.End.mul_apply, ← pow_succ', hj', hf_succ, LinearMap.zero_apply]
          rw [hstep, map_zero, hj', nilpModel_pow_succ_eq_zero, Matrix.zero_mulVec]
      let eWU : V ≃ₗ[ℚ] W × U := (Submodule.prodEquivOfIsCompl W U hcompl).symm
      have heWU_f : ∀ x : V,
          eWU (f x) = (⟨f (eWU x).1.1, hW_inv _ (eWU x).1.2⟩, fU (eWU x).2) := by
        intro x
        apply (Submodule.prodEquivOfIsCompl W U hcompl).injective
        rw [LinearEquiv.apply_symm_apply, Submodule.coe_prodEquivOfIsCompl']
        have hx : (eWU x).1.1 + (eWU x).2.1 = x := by
          have := (Submodule.prodEquivOfIsCompl W U hcompl).apply_symm_apply x
          simpa [eWU, Submodule.coe_prodEquivOfIsCompl'] using this
        change f x = f (eWU x).1.1 + (fU (eWU x).2).1
        conv_lhs => rw [← hx]
        rw [map_add]
        rfl
      let rs : Fin (r' + 1) → ℕ := Fin.cons r₀ rs'
      let eProd : (W × U) ≃ₗ[ℚ] ((s : Fin (r' + 1)) → (Fin (rs s + 1) → ℚ)) :=
        { toFun := fun wu s =>
            Fin.cases (motive := fun s => Fin (rs s + 1) → ℚ)
              (eW wu.1) (fun s' => eU wu.2 s') s
          invFun := fun g =>
            (eW.symm (g 0), eU.symm (fun s' => g s'.succ))
          left_inv := fun ⟨w, u⟩ => by
            apply Prod.ext
            · change eW.symm (eW w) = w
              exact eW.symm_apply_apply w
            · change eU.symm (fun s' => eU u s') = u
              exact eU.symm_apply_apply u
          right_inv := fun g => by
            funext s
            refine Fin.cases ?_ ?_ s
            · change eW (eW.symm (g 0)) = g 0
              exact eW.apply_symm_apply (g 0)
            · intro s'
              exact congr_fun (eU.apply_symm_apply (fun t : Fin r' => g t.succ)) s'
          map_add' := fun x y => by
            funext s
            refine Fin.cases ?_ ?_ s
            · change eW (x.1 + y.1) = eW x.1 + eW y.1
              exact map_add eW x.1 y.1
            · intro s'
              change eU (x.2 + y.2) s' = eU x.2 s' + eU y.2 s'
              rw [map_add]; rfl
          map_smul' := fun c x => by
            funext s
            refine Fin.cases ?_ ?_ s
            · change eW (c • x.1) = c • eW x.1
              exact map_smul eW c x.1
            · intro s'
              change eU (c • x.2) s' = c • eU x.2 s'
              rw [map_smul]; rfl }
      refine ⟨r' + 1, rs, eWU.trans eProd, fun x s => ?_⟩
      simp only [LinearEquiv.trans_apply, heWU_f]
      refine Fin.cases ?_ ?_ s
      · exact heW (eWU x).1
      · intro s'
        exact heU (eWU x).2 s'

/-! ### Part 4: Block-diagonal `Sym` representation and conjugation -/

/-- Block-diagonal direct sum of symmetric powers `⊕_s Sym^(rs s)`, reindexed to `Fin n`. -/
noncomputable def blockSym {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n)
    {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.blockDiagonal' (fun s => symMat (rs s) M)).reindex eIdx eIdx

lemma blockSym_one {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n) {R : Type*} [CommRing R] :
    blockSym rs eIdx (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases h1 : eIdx.symm i with ⟨s, a⟩
    simp [blockSym, h1, symMat_one]
  · rcases h1 : eIdx.symm i with ⟨s₁, i₁⟩
    rcases h2 : eIdx.symm j with ⟨s₂, i₂⟩
    simp only [blockSym, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2,
      Matrix.one_apply, if_neg hij]
    by_cases hs : s₁ = s₂
    · subst hs
      have hne : i₁ ≠ i₂ := fun h => hij (eIdx.symm.injective (by rw [h1, h2, h]))
      simp [Matrix.blockDiagonal'_apply_eq, symMat_one, hne]
    · exact Matrix.blockDiagonal'_apply_ne (fun s => symMat (rs s) (1 : Matrix (Fin 2) (Fin 2) R)) i₁ i₂ hs

lemma blockSym_mul {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n) {R : Type*} [CommRing R]
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    blockSym rs eIdx (M₁ * M₂) = blockSym rs eIdx M₁ * blockSym rs eIdx M₂ := by
  simp only [blockSym, symMat_mul, ← Matrix.blockDiagonal'_mul, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]

lemma blockSym_map {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (blockSym rs eIdx M).map f = blockSym rs eIdx (M.map f) := by
  ext i j
  rcases h1 : eIdx.symm i with ⟨s₁, i₁⟩
  rcases h2 : eIdx.symm j with ⟨s₂, i₂⟩
  simp only [blockSym, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    h1, h2, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simpa using congr_fun (congr_fun (symMat_map (rs s₁) f M) i₁) i₂
  · simp

lemma blockSym_det {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n) {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det = 1) :
    (blockSym rs eIdx M).det = 1 := by
  rw [blockSym, Matrix.det_reindex_self]
  let B := Matrix.blockDiagonal' (fun s => symMat (rs s) M)
  have htri := Matrix.blockTriangular_blockDiagonal' (fun s => symMat (rs s) M)
  rw [htri.det_fintype]
  apply Finset.prod_eq_one
  intro s _
  let es : Fin (rs s + 1) ≃ { x : Σ s' : Fin r, Fin (rs s' + 1) // x.1 = s } :=
    { toFun := fun i => ⟨⟨s, i⟩, rfl⟩
      invFun := fun x => x.2 ▸ x.1.2
      left_inv := fun i => rfl
      right_inv := fun ⟨⟨s', i'⟩, hs'⟩ => by subst hs'; rfl }
  have hblk : (B.toSquareBlock Sigma.fst s).reindex es.symm es.symm = symMat (rs s) M := by
    ext i j
    simp [B, es, Matrix.toSquareBlock_def]
  rw [← Matrix.det_reindex_self es.symm, hblk]
  exact symMat_det_of_det_eq_one (rs s) M hM

/-! ### Part 5: Scaling automorphism `ψ_k`, denominator clearing, and main proof -/

/-- Conjugation by `diag(1, k)` on `M₂(ℂ)`: sends `![![a, b], ![c, d]]` to `![![a, b/k], ![kc, d]]`. -/
noncomputable def scaleMat (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 0 0, M 0 1 / (k : ℂ); (k : ℂ) * M 1 0, M 1 1]

lemma scaleMat_one (k : ℕ) : scaleMat k 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleMat]

lemma scaleMat_mul {k : ℕ} (hk : k ≠ 0) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    scaleMat k (M₁ * M₂) = scaleMat k M₁ * scaleMat k M₂ := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hkC]

lemma scaleMat_det {k : ℕ} (hk : k ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (scaleMat k M).det = M.det := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [scaleMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hkC]

lemma exists_int_multiple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (D : ℕ) (Aint : Matrix (Fin n) (Fin n) ℤ),
      0 < D ∧ (D : ℚ) • A = Aint.map (ic ℚ) := by
  let D : ℕ := ∏ p : Fin n × Fin n, (A p.1 p.2).den
  have hD : 0 < D := Finset.prod_pos fun p _ => (A p.1 p.2).pos
  let Aint : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => ((D / (A i j).den : ℕ) : ℤ) * (A i j).num
  refine ⟨D, Aint, hD, ?_⟩
  ext i j
  have hdvd : (A i j).den ∣ D :=
    Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (A p.1 p.2).den) (Finset.mem_univ (i, j))
  have hmul : (D / (A i j).den) * (A i j).den = D := Nat.div_mul_cancel hdvd
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Aint, of_apply,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
  calc (D : ℚ) * A i j
      = (((D / (A i j).den) * (A i j).den : ℕ) : ℚ) * A i j := by rw [hmul]
    _ = ((D / (A i j).den : ℕ) : ℚ) * (A i j * ((A i j).den : ℚ)) := by push_cast; ring
    _ = ((D / (A i j).den : ℕ) : ℚ) * ((A i j).num : ℚ) := by
        rw [Rat.mul_den_eq_num]

lemma sl_map_int_injective {n : ℕ} :
    Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin n) (ic ℂ)) := by
  intro A B h
  ext i j
  have hij := congr_arg (fun X : SL(n, ℂ) => X.1 i j) h
  simpa using hij

lemma exists_conj_blockSym {n : ℕ} (m : SL(n, ℤ)) (hm : IsNilpotent (m.1 - 1)) :
    ∃ (r : ℕ) (rs : Fin r → ℕ) (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n)
      (P Pinv : Matrix (Fin n) (Fin n) ℚ),
      P * Pinv = 1 ∧ Pinv * P = 1 ∧
        P * blockSym rs eIdx (matU (1 : ℚ)) * Pinv = m.1.map (ic ℚ) := by
  let mQ : Matrix (Fin n) (Fin n) ℚ := m.1.map (ic ℚ)
  let N : Matrix (Fin n) (Fin n) ℚ := mQ - 1
  have hN_nilp : IsNilpotent (Matrix.toLin' N) := by
    rcases hm with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← Matrix.toLin'_pow]
    have hNt : N ^ t = 0 := by
      have hmap : N = (m.1 - 1).map (ic ℚ) := by
        ext i j; simp [N, mQ, Matrix.one_apply]
      rw [hmap, ← Matrix.map_pow, ht]
      ext i j; simp
    rw [hNt, map_zero]
  obtain ⟨r, rs, e, he⟩ := nilpotent_sym_decomp n (Fin n → ℚ) (by simp) (Matrix.toLin' N) hN_nilp
  let eSigma : ((s : Fin r) → (Fin (rs s + 1) → ℚ)) ≃ₗ[ℚ] ((Σ s : Fin r, Fin (rs s + 1)) → ℚ) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g s i => g ⟨s, i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcard : Fintype.card (Σ s : Fin r, Fin (rs s + 1)) = Fintype.card (Fin n) := by
    have h1 := (e.trans eSigma).finrank_eq
    simpa [Module.finrank_pi] using h1.symm
  let eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let eFin : ((Σ s : Fin r, Fin (rs s + 1)) → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    LinearEquiv.funCongrLeft ℚ ℚ eIdx.symm
  let E : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := (e.trans eSigma).trans eFin
  let P : Matrix (Fin n) (Fin n) ℚ := LinearMap.toMatrix' E.symm.toLinearMap
  let Pinv : Matrix (Fin n) (Fin n) ℚ := LinearMap.toMatrix' E.toLinearMap
  have hPPinv : P * Pinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; simp
    rw [this, LinearMap.toMatrix'_id]
  have hPinvP : Pinv * P = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; simp
    rw [this, LinearMap.toMatrix'_id]
  have hconj_N : P * (blockSym rs eIdx (matU (1 : ℚ)) - 1) * Pinv = N := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hE_apply : ∀ (w : Fin n → ℚ) (s : Fin r) (a : Fin (rs s + 1)),
        E w (eIdx ⟨s, a⟩) = e w s a := by
      intro w s a
      change eSigma (e w) (eIdx.symm (eIdx ⟨s, a⟩)) = e w s a
      rw [eIdx.symm_apply_apply]
      rfl
    have hE_inter : E (N.mulVec v) = (blockSym rs eIdx (matU (1 : ℚ)) - 1).mulVec (E v) := by
      ext i
      rcases hi : eIdx.symm i with ⟨s, a⟩
      have hi' : i = eIdx ⟨s, a⟩ := (Equiv.symm_apply_eq eIdx).mp hi
      subst hi'
      rw [hE_apply, show N.mulVec v = Matrix.toLin' N v from rfl, he v s]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, nilpModel, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply]
      rw [hE_apply]
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      rw [← eIdx.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [hE_apply]
        simp [blockSym]
      · intro s' _ hs'
        apply Finset.sum_eq_zero
        intro b _
        have hzero : blockSym rs eIdx (matU (1 : ℚ)) (eIdx ⟨s, a⟩) (eIdx ⟨s', b⟩) = 0 := by
          simp only [blockSym, Matrix.reindex_apply, Matrix.submatrix_apply, eIdx.symm_apply_apply]
          exact Matrix.blockDiagonal'_apply_ne
            (fun t => symMat (rs t) (matU (1 : ℚ))) a b hs'.symm
        rw [hzero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ s) h
    have h1 : E.symm ((blockSym rs eIdx (matU (1 : ℚ)) - 1).mulVec (E v)) = N.mulVec v := by
      rw [← hE_inter, LinearEquiv.symm_apply_apply]
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, P, Pinv, Matrix.toLin'_toMatrix']
    exact h1
  have hconj : P * blockSym rs eIdx (matU (1 : ℚ)) * Pinv = mQ := by
    have hsub : P * (blockSym rs eIdx (matU (1 : ℚ)) - 1) * Pinv =
        P * blockSym rs eIdx (matU (1 : ℚ)) * Pinv - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPPinv]
    rw [hsub] at hconj_N
    have : P * blockSym rs eIdx (matU (1 : ℚ)) * Pinv - 1 + 1 = N + 1 := congr_arg (· + 1) hconj_N
    simpa [N] using this
  exact ⟨r, rs, eIdx, P, Pinv, hPPinv, hPinvP, hconj⟩

/-- Conjugated symmetric-power representation `g ↦ P_ℂ * blockSym(g) * Pinv_ℂ` on `SL(2, ℂ)`. -/
noncomputable def conjSymHom {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n)
    (P Pinv : Matrix (Fin n) (Fin n) ℚ) (hPPinv : P * Pinv = 1) (hPinvP : Pinv * P = 1) :
    SL(2, ℂ) →* SL(n, ℂ) where
  toFun g :=
    ⟨P.map (rc) * blockSym rs eIdx g.1 * Pinv.map (rc), by
      have hPC : P.map (rc) * Pinv.map (rc) = 1 := by
        rw [← Matrix.map_mul, hPPinv, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [Matrix.det_mul, Matrix.det_mul, blockSym_det rs eIdx g.1 g.2, mul_one,
        ← Matrix.det_mul, hPC, Matrix.det_one]⟩
  map_one' := by
    ext i j
    have hPC : P.map (rc) * Pinv.map (rc) = 1 := by
      rw [← Matrix.map_mul, hPPinv, Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : P.map (rc) * blockSym rs eIdx (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        Pinv.map (rc) = 1 := by
      rw [blockSym_one, Matrix.mul_one, hPC]
    exact congr_fun (congr_fun h1 i) j
  map_mul' g₁ g₂ := by
    ext i j
    have hPinvC : Pinv.map (rc) * P.map (rc) = 1 := by
      rw [← Matrix.map_mul, hPinvP, Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : P.map (rc) * blockSym rs eIdx (g₁.1 * g₂.1) * Pinv.map (rc) =
        (P.map (rc) * blockSym rs eIdx g₁.1 * Pinv.map (rc)) *
          (P.map (rc) * blockSym rs eIdx g₂.1 * Pinv.map (rc)) := by
      rw [blockSym_mul]
      calc P.map (rc) * (blockSym rs eIdx g₁.1 * blockSym rs eIdx g₂.1) *
              Pinv.map (rc)
          = P.map (rc) * blockSym rs eIdx g₁.1 * 1 * blockSym rs eIdx g₂.1 *
              Pinv.map (rc) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = P.map (rc) * blockSym rs eIdx g₁.1 *
              (Pinv.map (rc) * P.map (rc)) * blockSym rs eIdx g₂.1 *
              Pinv.map (rc) := by rw [hPinvC]
        _ = (P.map (rc) * blockSym rs eIdx g₁.1 * Pinv.map (rc)) *
              (P.map (rc) * blockSym rs eIdx g₂.1 * Pinv.map (rc)) := by
            simp only [Matrix.mul_assoc]
    exact congr_fun (congr_fun h1 i) j

/-- Scaling automorphism `g ↦ diag(1, k) * g * diag(1, k⁻¹)` of `SL(2, ℂ)`. -/
noncomputable def scaleHom (k : ℕ) (hk : k ≠ 0) : SL(2, ℂ) →* SL(2, ℂ) where
  toFun g := ⟨scaleMat k g.1, (scaleMat_det hk g.1).trans g.2⟩
  map_one' := by ext i j; exact congr_fun (congr_fun (scaleMat_one k) i) j
  map_mul' g₁ g₂ := by ext i j; exact congr_fun (congr_fun (scaleMat_mul hk g₁.1 g₂.1) i) j

lemma conjSymHom_T {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n)
    (P Pinv : Matrix (Fin n) (Fin n) ℚ) (hPPinv : P * Pinv = 1) (hPinvP : Pinv * P = 1)
    (m : SL(n, ℤ))
    (hconj : P * blockSym rs eIdx (matU (1 : ℚ)) * Pinv = m.1.map (ic ℚ)) :
    conjSymHom rs eIdx P Pinv hPPinv hPinvP
        (Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T) =
      Matrix.SpecialLinearGroup.map (ic ℂ) m := by
  have hT : (Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T).1 = matU (1 : ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ModularGroup.coe_T, matU]
  have hconjC : P.map (rc) * blockSym rs eIdx (matU (1 : ℂ)) * Pinv.map (rc) =
      m.1.map (ic ℂ) := by
    have h1 := congr_arg (Matrix.map · (rc)) hconj
    simp only [Matrix.map_mul, blockSym_map] at h1
    have hU : (matU (1 : ℚ)).map (rc) = matU (1 : ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [matU]
    have hmC : (m.1.map (ic ℚ)).map (rc) = m.1.map (ic ℂ) := by
      ext a b; simp
    rw [hU, hmC] at h1
    exact h1
  ext i j
  change (P.map (rc) *
    blockSym rs eIdx (Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T).1 *
    Pinv.map (rc)) i j = (m.1.map (ic ℂ)) i j
  rw [hT, hconjC]

lemma isAlgebraicHom_rho {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n)
    (P Pinv : Matrix (Fin n) (Fin n) ℚ) (hPPinv : P * Pinv = 1) (hPinvP : Pinv * P = 1)
    (k : ℕ) (hk : k ≠ 0) :
    OMA.S_mo_360902.IsAlgebraicHom
      ((conjSymHom rs eIdx P Pinv hPPinv hPinvP).comp (scaleHom k hk)) := by
  let PC := P.map (rc)
  let PinvC := Pinv.map (rc)
  let Gscaled : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) ℂ) :=
    !![X (0, 0), C ((k : ℂ)⁻¹) * X (0, 1);
       C (k : ℂ) * X (1, 0), X (1, 1)]
  let PolyMat := PC.map C * blockSym rs eIdx Gscaled * PinvC.map C
  intro i j
  refine ⟨PolyMat i j, fun g => ?_⟩
  let ev : MvPolynomial (Fin 2 × Fin 2) ℂ →+* ℂ := MvPolynomial.eval (fun ab => g.1 ab.1 ab.2)
  have hmap : PolyMat.map ev = ((conjSymHom rs eIdx P Pinv hPPinv hPinvP) (scaleHom k hk g)).1 := by
    simp only [PolyMat, Matrix.map_mul, blockSym_map]
    have hP : (PC.map C).map ev = PC := by ext a b; simp [ev]
    have hPi : (PinvC.map C).map ev = PinvC := by ext a b; simp [ev]
    have hG : Gscaled.map ev = scaleMat k g.1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Gscaled, scaleMat, ev, div_eq_inv_mul]
    rw [hP, hPi, hG]
    rfl
  exact (congr_fun (congr_fun hmap i) j).symm

lemma gamma_integrality {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n)
    (P Pinv : Matrix (Fin n) (Fin n) ℚ) (hPPinv : P * Pinv = 1) (hPinvP : Pinv * P = 1)
    (m : SL(n, ℤ))
    (hconj : P * blockSym rs eIdx (matU (1 : ℚ)) * Pinv = m.1.map (ic ℚ))
    (D : ℕ) (_hD_pos : 0 < D) (Pint PinvInt : Matrix (Fin n) (Fin n) ℤ)
    (hDP : (D : ℚ) • P = Pint.map (ic ℚ))
    (hDPinv : (D : ℚ) • Pinv = PinvInt.map (ic ℚ))
    (k : ℕ) (hk_eq : k = 3 * D * D) (hk_ne : k ≠ 0) :
    ∀ g : CongruenceSubgroup.Gamma k,
      ∃ y : SL(n, ℤ),
        Matrix.SpecialLinearGroup.map (ic ℂ) y =
          ((conjSymHom rs eIdx P Pinv hPPinv hPinvP).comp (scaleHom k hk_ne))
            (Matrix.SpecialLinearGroup.map (ic ℂ) g.1) := by
  let ρ₀ := conjSymHom rs eIdx P Pinv hPPinv hPinvP
  let ψ := scaleHom k hk_ne
  let ρ := ρ₀.comp ψ
  have hρ₀_T := conjSymHom_T rs eIdx P Pinv hPPinv hPinvP m hconj
  intro g
  have hmem := CongruenceSubgroup.Gamma_mem.mp g.2
  have hd00 : (k : ℤ) ∣ g.1 0 0 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hmem.1, sub_self]
  have hd01 : (k : ℤ) ∣ g.1 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hmem.2.1
  have hd10 : (k : ℤ) ∣ g.1 1 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hmem.2.2.1
  have hd11 : (k : ℤ) ∣ g.1 1 1 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hmem.2.2.2, sub_self]
  obtain ⟨a', ha'⟩ := hd00
  obtain ⟨b', hb'⟩ := hd01
  obtain ⟨c', hc'⟩ := hd10
  obtain ⟨d', hd'⟩ := hd11
  have hg00 : g.1 0 0 = 1 + (k : ℤ) * a' := by linarith
  have hg01 : g.1 0 1 = (k : ℤ) * b' := hb'
  have hg10 : g.1 1 0 = (k : ℤ) * c' := hc'
  have hg11 : g.1 1 1 = 1 + (k : ℤ) * d' := by linarith
  let hmat : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1 + (k : ℤ) * a', -((k : ℤ) * a' * b');
       (k : ℤ) * (k : ℤ) * c', 1 + (k : ℤ) * d' - (k : ℤ) * (k : ℤ) * b' * c']
  have hhdet : hmat.det = 1 := by
    have hgdet : g.1.1.det = 1 := g.1.2
    rw [Matrix.det_fin_two] at hgdet ⊢
    simp only [hmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (1 + (k : ℤ) * a') * (1 + (k : ℤ) * d') - (k : ℤ) * b' * ((k : ℤ) * c') = 1 := by
      simpa [hg00, hg01, hg10, hg11] using hgdet
    linarith
  let h : SL(2, ℤ) := ⟨hmat, hhdet⟩
  have hh_mem : h ∈ CongruenceSubgroup.Gamma k := by
    rw [CongruenceSubgroup.Gamma_mem]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h, hmat]
  have hψ_fac : ψ (Matrix.SpecialLinearGroup.map (ic ℂ) g.1) =
      Matrix.SpecialLinearGroup.map (ic ℂ) h *
        (Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T) ^ b' := by
    have hTb : (Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T) ^ b' =
        Matrix.SpecialLinearGroup.map (ic ℂ) (ModularGroup.T ^ b') :=
      (map_zpow _ _ _).symm
    rw [hTb]
    ext i j
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    change scaleMat k ((Matrix.SpecialLinearGroup.map (ic ℂ) g.1).1) i j =
      ((Matrix.SpecialLinearGroup.map (ic ℂ) h).1 *
        (Matrix.SpecialLinearGroup.map (ic ℂ) (ModularGroup.T ^ b')).1) i j
    have hgC : (Matrix.SpecialLinearGroup.map (ic ℂ) g.1).1 =
        !![(1 : ℂ) + (k : ℂ) * (a' : ℂ), (k : ℂ) * (b' : ℂ);
           (k : ℂ) * (c' : ℂ), (1 : ℂ) + (k : ℂ) * (d' : ℂ)] := by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [hg00, hg01, hg10, hg11]
    have hhC : (Matrix.SpecialLinearGroup.map (ic ℂ) h).1 =
        !![(1 : ℂ) + (k : ℂ) * (a' : ℂ), -((k : ℂ) * (a' : ℂ) * (b' : ℂ));
           (k : ℂ) * (k : ℂ) * (c' : ℂ),
           (1 : ℂ) + (k : ℂ) * (d' : ℂ) - (k : ℂ) * (k : ℂ) * (b' : ℂ) * (c' : ℂ)] := by
      rw [Matrix.SpecialLinearGroup.map_apply_coe]
      ext r c
      fin_cases r <;> fin_cases c <;> simp [h, hmat]
    have hTbC : (Matrix.SpecialLinearGroup.map (ic ℂ) (ModularGroup.T ^ b')).1 =
        !![(1 : ℂ), (b' : ℂ); 0, 1] := by
      rw [Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
      ext r c
      fin_cases r <;> fin_cases c <;> simp
    rw [hgC, hhC, hTbC]
    fin_cases i <;> fin_cases j <;>
      simp [scaleMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hkC] <;> ring
  have hmod : (blockSym rs eIdx h.1).map (ic (ZMod k)) = 1 := by
    rw [blockSym_map]
    have hh1 : h.1.map (ic (ZMod k)) = 1 :=
      congr_arg Subtype.val (CongruenceSubgroup.Gamma_mem'.mp hh_mem)
    rw [hh1, blockSym_one]
  have hdvd_blk : ∀ i j : Fin n, (k : ℤ) ∣ (blockSym rs eIdx h.1 - 1) i j := by
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hij := congr_fun (congr_fun hmod i) j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, Int.coe_castRingHom] at hij ⊢
    split_ifs at hij ⊢ <;> simp [hij]
  let Mint : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => (blockSym rs eIdx h.1 - 1) i j / (k : ℤ)
  have hblk_eq : blockSym rs eIdx h.1 = 1 + Matrix.of fun i j => (k : ℤ) * Mint i j := by
    ext i j
    simp only [Matrix.add_apply, Mint, of_apply]
    have := Int.mul_ediv_cancel' (hdvd_blk i j)
    have hsub : (blockSym rs eIdx h.1 - 1) i j =
        blockSym rs eIdx h.1 i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j := rfl
    linarith
  let Aint : Matrix (Fin n) (Fin n) ℤ := 1 + Matrix.of fun i j => (3 : ℤ) * (Pint * Mint * PinvInt) i j
  have hρ₀_h : (ρ₀ (Matrix.SpecialLinearGroup.map (ic ℂ) h)).1 =
      Aint.map (ic ℂ) := by
    have hQ : P * blockSym rs eIdx (h.1.map (ic ℚ)) * Pinv =
        Aint.map (ic ℚ) := by
      rw [← blockSym_map, hblk_eq]
      have hmap1 : (1 + Matrix.of fun i j => (k : ℤ) * Mint i j).map (ic ℚ) =
          1 + (k : ℚ) • (Mint.map (ic ℚ)) := by
        ext i j; simp [Matrix.one_apply]
      rw [hmap1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPPinv,
        Matrix.mul_smul, Matrix.smul_mul]
      have hk_split : (k : ℚ) = (3 : ℚ) * (D : ℚ) * (D : ℚ) := by
        rw [hk_eq]; push_cast; ring
      have hterm : (k : ℚ) • (P * Mint.map (ic ℚ) * Pinv) =
          (3 : ℚ) • (((D : ℚ) • P) * Mint.map (ic ℚ) * ((D : ℚ) • Pinv)) := by
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hk_split]
      rw [hterm, hDP, hDPinv]
      ext i j
      simp only [Aint, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.one_apply, Matrix.mul_apply, of_apply,
        Int.cast_add, Int.cast_mul, Int.cast_sum]
      split_ifs <;> simp
    have hC := congr_arg (Matrix.map · (rc)) hQ
    simp only [Matrix.map_mul, blockSym_map] at hC
    have h1 : (h.1.map (ic ℚ)).map (rc) = h.1.map (ic ℂ) := by
      ext a b; simp
    have h2 : (Aint.map (ic ℚ)).map (rc) = Aint.map (ic ℂ) := by
      ext a b; simp
    rw [h1, h2] at hC
    exact hC
  let ymat : Matrix (Fin n) (Fin n) ℤ := Aint * (m ^ b').1
  have hy_eq : ymat.map (ic ℂ) =
      (ρ (Matrix.SpecialLinearGroup.map (ic ℂ) g.1)).1 := by
    have h1 : ρ (Matrix.SpecialLinearGroup.map (ic ℂ) g.1) =
        ρ₀ (Matrix.SpecialLinearGroup.map (ic ℂ) h) *
          (Matrix.SpecialLinearGroup.map (ic ℂ) m) ^ b' := by
      change ρ₀ (ψ (Matrix.SpecialLinearGroup.map (ic ℂ) g.1)) = _
      rw [hψ_fac, map_mul, map_zpow, hρ₀_T]
    rw [h1, Matrix.SpecialLinearGroup.coe_mul, hρ₀_h]
    have hmb : ((Matrix.SpecialLinearGroup.map (ic ℂ) m) ^ b').1 =
        (m ^ b').1.map (ic ℂ) := by
      rw [← map_zpow]; rfl
    rw [hmb, ← Matrix.map_mul]
  have hydet : ymat.det = 1 := by
    apply Int.cast_injective (α := ℂ)
    have hdet_map : (ymat.det : ℂ) = (ymat.map (ic ℂ)).det := by
      simpa using RingHom.map_det (ic ℂ) ymat
    rw [hdet_map, hy_eq, Int.cast_one]
    exact (ρ (Matrix.SpecialLinearGroup.map (ic ℂ) g.1)).2
  refine ⟨⟨ymat, hydet⟩, ?_⟩
  ext i j
  exact congr_fun (congr_fun hy_eq i) j

lemma ker_subset_of_ne_one {r n : ℕ} (rs : Fin r → ℕ)
    (eIdx : (Σ s : Fin r, Fin (rs s + 1)) ≃ Fin n)
    (P Pinv : Matrix (Fin n) (Fin n) ℚ) (hPPinv : P * Pinv = 1) (hPinvP : Pinv * P = 1)
    (m : SL(n, ℤ))
    (hconj : P * blockSym rs eIdx (matU (1 : ℚ)) * Pinv = m.1.map (ic ℚ))
    (k : ℕ) (hk_ne : k ≠ 0) (hm1 : m ≠ 1) :
    ∀ g : SL(2, ℂ),
      ((conjSymHom rs eIdx P Pinv hPPinv hPinvP).comp (scaleHom k hk_ne)) g = 1 →
      g.1 = 1 ∨ g.1 = -1 := by
  have hex_rs : ∃ s₀ : Fin r, 1 ≤ rs s₀ := by
    by_contra h
    push Not at h
    have hblk1 : blockSym rs eIdx (matU (1 : ℚ)) = 1 := by
      have hzero : ∀ s : Fin r, rs s = 0 := fun s => Nat.lt_one_iff.mp (h s)
      have hsym : ∀ s : Fin r, symMat (rs s) (matU (1 : ℚ)) = 1 := by
        intro s
        ext i j
        have hi : i.1 = 0 := by have h1 := i.2; have h2 := hzero s; omega
        have hj : j.1 = 0 := by have h1 := j.2; have h2 := hzero s; omega
        have hij : i = j := Fin.ext (hi.trans hj.symm)
        subst hij
        simp [symMat_matU_apply]
      have h1 : blockSym rs eIdx (matU (1 : ℚ)) =
          blockSym rs eIdx (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        simp only [blockSym, hsym, symMat_one]
      rw [h1, blockSym_one]
    rw [hblk1, Matrix.mul_one, hPPinv] at hconj
    apply hm1
    ext i j
    apply Int.cast_injective (α := ℚ)
    have := congr_fun (congr_fun hconj.symm i) j
    simpa [Matrix.one_apply] using this
  obtain ⟨s₀, hs₀⟩ := hex_rs
  have hPinvCPC : Pinv.map (rc) * P.map (rc) = 1 := by
    rw [← Matrix.map_mul, hPinvP, Matrix.map_one _ (map_zero _) (map_one _)]
  intro g hg
  let ψg := scaleHom k hk_ne g
  have h1 : P.map (rc) * blockSym rs eIdx ψg.1 * Pinv.map (rc) = 1 :=
    congr_arg Subtype.val hg
  have h2 : blockSym rs eIdx ψg.1 = 1 := by
    calc blockSym rs eIdx ψg.1
        = (Pinv.map (rc) * P.map (rc)) * blockSym rs eIdx ψg.1 *
            (Pinv.map (rc) * P.map (rc)) := by
          rw [hPinvCPC, Matrix.one_mul, Matrix.mul_one]
      _ = Pinv.map (rc) *
            (P.map (rc) * blockSym rs eIdx ψg.1 * Pinv.map (rc)) *
            P.map (rc) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hPinvCPC]
  have hsym1 : symMat (rs s₀) ψg.1 = 1 := by
    ext i j
    have hij := congr_fun (congr_fun h2 (eIdx ⟨s₀, i⟩)) (eIdx ⟨s₀, j⟩)
    simpa [blockSym, Matrix.one_apply] using hij
  have hψ1 := symMat_ker_subset hs₀ ψg hsym1
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
  rcases hψ1 with hψ1 | hψ1
  · left
    ext i j
    have hij : scaleMat k g.1 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      congr_fun (congr_fun hψ1 i) j
    fin_cases i <;> fin_cases j <;>
      simp [scaleMat, hkC] at hij ⊢ <;> exact hij
  · right
    ext i j
    have hij : scaleMat k g.1 i j = (-1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
      congr_fun (congr_fun hψ1 i) j
    fin_cases i <;> fin_cases j <;>
      simp [scaleMat, hkC] at hij ⊢ <;> exact hij

end OMA.P_mo_360902

open OMA.P_mo_360902 in
theorem OMA.solution : type_of% @OMA.S_mo_360902.main := by
  intro n m hm
  obtain ⟨r, rs, eIdx, P, Pinv, hPPinv, hPinvP, hconj⟩ := exists_conj_blockSym m hm
  obtain ⟨D₁, Pint₁, hD₁, hPint₁⟩ := exists_int_multiple P
  obtain ⟨D₂, PinvInt₂, hD₂, hPinvInt₂⟩ := exists_int_multiple Pinv
  let D : ℕ := D₁ * D₂
  have hD_pos : 0 < D := Nat.mul_pos hD₁ hD₂
  let Pint : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (D₂ : ℤ) * Pint₁ i j
  let PinvInt : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (D₁ : ℤ) * PinvInt₂ i j
  have hDP : (D : ℚ) • P = Pint.map (ic ℚ) := by
    calc (D : ℚ) • P = (D₂ : ℚ) • ((D₁ : ℚ) • P) := by
          rw [smul_smul]; congr 1; simp [D, mul_comm]
      _ = (D₂ : ℚ) • (Pint₁.map (ic ℚ)) := by rw [hPint₁]
      _ = Pint.map (ic ℚ) := by ext i j; simp [Pint]
  have hDPinv : (D : ℚ) • Pinv = PinvInt.map (ic ℚ) := by
    calc (D : ℚ) • Pinv = (D₁ : ℚ) • ((D₂ : ℚ) • Pinv) := by
          rw [smul_smul]; congr 1; simp [D]
      _ = (D₁ : ℚ) • (PinvInt₂.map (ic ℚ)) := by rw [hPinvInt₂]
      _ = PinvInt.map (ic ℚ) := by ext i j; simp [PinvInt]
  let k : ℕ := 3 * D * D
  have hk_pos : 0 < k := by positivity
  have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
  let ρ : SL(2, ℂ) →* SL(n, ℂ) :=
    (conjSymHom rs eIdx P Pinv hPPinv hPinvP).comp (scaleHom k hk_ne)
  have hAlg : OMA.S_mo_360902.IsAlgebraicHom ρ :=
    isAlgebraicHom_rho rs eIdx P Pinv hPPinv hPinvP k hk_ne
  have hInt := gamma_integrality rs eIdx P Pinv hPPinv hPinvP m hconj
    D hD_pos Pint PinvInt hDP hDPinv k rfl hk_ne
  let φfun : CongruenceSubgroup.Gamma k → SL(n, ℤ) := fun g => Classical.choose (hInt g)
  have hφ_spec : ∀ g : CongruenceSubgroup.Gamma k,
      Matrix.SpecialLinearGroup.map (ic ℂ) (φfun g) =
        ρ (Matrix.SpecialLinearGroup.map (ic ℂ) g.1) :=
    fun g => Classical.choose_spec (hInt g)
  let φ : CongruenceSubgroup.Gamma k →* SL(n, ℤ) :=
    { toFun := φfun
      map_one' := sl_map_int_injective (by rw [hφ_spec, map_one]; simp)
      map_mul' := fun g₁ g₂ => sl_map_int_injective (by
        rw [hφ_spec, map_mul, hφ_spec, hφ_spec, ← map_mul, ← map_mul]; rfl) }
  have hφ_Tk : φ ⟨ModularGroup.T ^ (k : ℤ),
      by simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (k : ℤ) (k : ℤ) dvd_rfl⟩ = m := by
    apply sl_map_int_injective
    change Matrix.SpecialLinearGroup.map (ic ℂ) (φfun _) = _
    rw [hφ_spec]
    have hψ_Tk : scaleHom k hk_ne
        (Matrix.SpecialLinearGroup.map (ic ℂ) (ModularGroup.T ^ (k : ℤ))) =
        Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T := by
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
      have hTk : (Matrix.SpecialLinearGroup.map (ic ℂ)
          (ModularGroup.T ^ (k : ℤ))).1 = !![(1 : ℂ), (k : ℂ); 0, 1] := by
        rw [Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T_zpow]
        ext a b
        fin_cases a <;> fin_cases b <;> simp
      have hT1 : (Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T).1 =
          !![(1 : ℂ), 1; 0, 1] := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [ModularGroup.coe_T]
      ext i j
      change scaleMat k (Matrix.SpecialLinearGroup.map (ic ℂ)
        (ModularGroup.T ^ (k : ℤ))).1 i j =
        (Matrix.SpecialLinearGroup.map (ic ℂ) ModularGroup.T).1 i j
      rw [hTk, hT1]
      fin_cases i <;> fin_cases j <;> simp [scaleMat, hkC]
    change conjSymHom rs eIdx P Pinv hPPinv hPinvP
      (scaleHom k hk_ne (Matrix.SpecialLinearGroup.map (ic ℂ) (ModularGroup.T ^ (k : ℤ)))) = _
    rw [hψ_Tk]
    exact conjSymHom_T rs eIdx P Pinv hPPinv hPinvP m hconj
  have hker_inj : m ≠ 1 →
      (∀ g : SL(2, ℂ), ρ g = 1 → g.1 = 1 ∨ g.1 = -1) ∧ Function.Injective φ := by
    intro hm1
    have hker := ker_subset_of_ne_one rs eIdx P Pinv hPPinv hPinvP m hconj k hk_ne hm1
    refine ⟨hker, ?_⟩
    rw [injective_iff_map_eq_one]
    intro g hg
    have hρ1 : ρ (Matrix.SpecialLinearGroup.map (ic ℂ) g.1) = 1 := by
      rw [← hφ_spec g, show φfun g = φ g from rfl, hg, map_one]
    rcases hker _ hρ1 with h1 | hm1'
    · ext i j
      apply Int.cast_injective (α := ℂ)
      have hij := congr_fun (congr_fun h1 i) j
      simpa [Matrix.one_apply] using hij
    · exfalso
      have hg00 : g.1 0 0 = -1 := by
        apply Int.cast_injective (α := ℂ)
        have := congr_fun (congr_fun hm1' 0) 0
        simpa using this
      have hmem := (CongruenceSubgroup.Gamma_mem.mp g.2).1
      rw [hg00] at hmem
      have h20 : ((2 : ℤ) : ZMod k) = 0 := by
        have h2 : ((2 : ℤ) : ZMod k) = 1 - ((-1 : ℤ) : ZMod k) := by
          push_cast; ring
        rw [h2, hmem, sub_self]
      have hdvd2 : (k : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 k).mp h20
      have hle2 : (k : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2
      have hk3 : 3 ≤ k := by
        have h1 : 1 ≤ D := hD_pos
        change 3 ≤ 3 * D * D
        nlinarith
      omega
  exact ⟨k, hk_pos, ρ, φ, hAlg, hφ_spec, hφ_Tk, hker_inj⟩
