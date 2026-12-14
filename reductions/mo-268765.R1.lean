import OMAStatements.S_mo_268765
import Mathlib.Tactic

-- Credit: @bigdegenenergy
namespace OMA.R_mo_268765_R1

open OMA.S_mo_268765 LaurentPolynomial

/-- The constant rank-two cell is the ordinary nonzero-pivot cell. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)),
    inFiltration 0 M →
    ((∃ u b, inUMinus u ∧ inBMin b ∧ M = u * b) ↔ evalZero M 0 0 ≠ 0)

/-- The two-stage criterion away from constant rank two, and the comparison of
half-line tests with Birkhoff factorization decorated by the finite minors. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)),
    M.det = 1 →
    let P := ∃ g p, inGMinus g ∧ inGPlus p ∧ M = g * p ∧
      ∀ k : Fin n, (leadingSubmatrix (evalZero p) k).det ≠ 0
    ((n ≠ 2 ∨ ¬ inFiltration 0 M) → ((∃ u b, inUMinus u ∧ inBMin b ∧ M = u * b) ↔ P)) ∧
    (P ↔ ∀ k : ℕ, k ≤ n → Function.Bijective (toeplitzW k M))

/-- The unflagged Toeplitz test and the periodic realization. -/
def H3 : Prop :=
  (∀ (F : Type) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)),
    M.det = 1 →
    ((∃ g p, inGMinus g ∧ inGPlus p ∧ M = g * p) ↔ Function.Bijective (toeplitzPos M))) ∧
  (∀ (F : Type) [Field F] (n : ℕ) (hn : 0 < n),
    (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F), ∀ i j : ℤ,
      toPeriodic hn M (i + n) (j + n) = toPeriodic hn M i j) ∧
    (∀ M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      toPeriodic hn M = toPeriodic hn N → M = N) ∧
    (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inBMin M ↔ (M.det = 1 ∧ ∀ i j : ℤ, j < i → toPeriodic hn M i j = 0)) ∧
    (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inUMinus M ↔ (M.det = 1 ∧ (∀ i j : ℤ, i < j → toPeriodic hn M i j = 0) ∧
        ∀ i : ℤ, toPeriodic hn M i i = 1)))

/-- Closure and the support bounds for the filtration. -/
def H4 : Prop :=
  (∀ (F : Type) [Field F] (n : ℕ),
    (∀ u v : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inUMinus u → inUMinus v → inUMinus (u * v) ∧ inUMinus u.adjugate) ∧
    (∀ b c : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inBMin b → inBMin c → inBMin (b * c) ∧ inBMin b.adjugate)) ∧
  (∀ (F : Type) [Field F] (n : ℕ),
    (∀ d e : ℕ, ∀ M N : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inFiltration d M → inFiltration e N → inFiltration (d + e) (M * N)) ∧
    (∀ d : ℕ, ∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      inFiltration d M → inFiltration ((n - 1) * d) M.adjugate) ∧
    (∀ M : Matrix (Fin n) (Fin n) (LaurentPolynomial F),
      M.det = 1 → ∃ d : ℕ, inFiltration d M))

variable {F : Type} [Field F] {n : ℕ}

private lemma constant_matrix {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hp : isPosLoop M) (hn : isNegLoop M) : M = (evalZero M).map C := by
  apply Matrix.ext
  intro i j
  apply LaurentPolynomial.ext
  intro k
  change (M i j).coeff k = (C ((M i j).coeff 0)).coeff k
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [C_apply, ne_of_lt h, hp i j k h]
  · simp [C_apply]
  · simp [C_apply, ne_of_gt h, hn i j k h]

private lemma constant_of_filtration {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (h : inFiltration 0 M) : M = (evalZero M).map C :=
  constant_matrix (fun i j k hk => h.2 i j k (by simpa [abs_of_neg hk] using hk))
    (fun i j k hk => h.2 i j k (by simpa [abs_of_pos hk] using hk))

private lemma eval_map (A : Matrix (Fin n) (Fin n) F) : evalZero (A.map C) = A := by
  ext i j
  simp [evalZero, Matrix.map_apply, C_apply]

private lemma constant_pos (A : Matrix (Fin n) (Fin n) F) : isPosLoop (A.map C) := by
  intro i j k hk
  simp [C_apply, ne_of_lt hk]

private lemma constant_neg (A : Matrix (Fin n) (Fin n) F) : isNegLoop (A.map C) := by
  intro i j k hk
  simp [C_apply, ne_of_gt hk]

private lemma det_constant (A : Matrix (Fin n) (Fin n) F) : (A.map C).det = C A.det :=
  (RingHom.map_det C A).symm

private lemma pos_mul_constant {P : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hp : isPosLoop P) (A : Matrix (Fin n) (Fin n) F) : isPosLoop (A.map C * P) := by
  intro i j k hk
  have hs (l : Fin n) : (C (A i l) * P l j).coeff k = 0 := by
    change (AddMonoidAlgebra.single 0 (A i l) * P l j).coeff k = 0
    rw [AddMonoidAlgebra.coeff_single_zero_mul, hp l j k hk, mul_zero]
  rw [Matrix.mul_apply]
  simp [hs]

private lemma pos_adjugate_two {P : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)}
    (hp : isPosLoop P) : isPosLoop P.adjugate := by
  intro i j k hk
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [hp _ _ _ hk]

private lemma mul_adj_one {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (h : M.det = 1) : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, h, one_smul]

private lemma adj_mul_one {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (h : M.det = 1) : M.adjugate * M = 1 := by rw [Matrix.adjugate_mul, h, one_smul]

/-- A negative factor of a constant rank-two loop is constant: multiply by
 the positive adjugate on the right, then compare the supports. -/
private lemma constant_left {M N P : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)}
    (hm : inFiltration 0 M) (he : M = N * P) (hn : isNegLoop N)
    (hp : inGPlus P) : N = (evalZero N).map C := by
  apply constant_matrix _ hn
  have h : N = M * P.adjugate := by rw [he, mul_assoc, mul_adj_one hp.1, mul_one]
  rw [h, constant_of_filtration hm]
  exact pos_mul_constant (pos_adjugate_two hp.2) _

private lemma eval_one : evalZero (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial F)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [evalZero, Matrix.one_apply, h]

private lemma map_one_matrix : (1 : Matrix (Fin n) (Fin n) F).map C = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma eval_det_const {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hm : inFiltration 0 M) : (evalZero M).det = 1 := by
  have h : ((evalZero M).map C).det = 1 := (congrArg Matrix.det (constant_of_filtration hm)).symm.trans hm.1
  rw [det_constant, ← C.map_one] at h
  exact C.injective h

/-- This special case needs no Toeplitz or filtration theorem: it is a
single pivot elimination after showing that the factors are constant. -/
theorem constant_rank_two : H1 := by
  intro K _ M hm
  let φ : Matrix (Fin 2) (Fin 2) K →+* Matrix (Fin 2) (Fin 2) (LaurentPolynomial K) := C.mapMatrix
  have hφ (A : Matrix (Fin 2) (Fin 2) K) : evalZero (φ A) = A := eval_map A
  constructor
  · rintro ⟨u, b, hu, hb, he⟩
    have hU : u = φ (evalZero u) := constant_left hm he hu.2.1 ⟨hb.1, hb.2.1⟩
    have hB : b = φ ((evalZero u).adjugate * evalZero M) := by
      calc
        b = u.adjugate * M := by rw [he, ← mul_assoc, adj_mul_one hu.1, one_mul]
        _ = (φ (evalZero u)).adjugate * φ (evalZero M) :=
          congrArg₂ (· * ·) (congrArg Matrix.adjugate hU) (constant_of_filtration hm)
        _ = _ := by
          rw [φ.map_mul]
          exact congrArg (· * φ (evalZero M)) (RingHom.map_adjugate C _).symm
    have hB' : b = φ (evalZero b) :=
      hB.trans (congrArg φ ((congrArg evalZero hB).trans (hφ _))).symm
    have he' : M = φ (evalZero u * evalZero b) :=
      he.trans ((congrArg₂ (· * ·) hU hB').trans (φ.map_mul _ _).symm)
    have hpivot : evalZero M 0 0 = evalZero b 0 0 := by
      rw [congrArg evalZero he', hφ, Matrix.mul_apply, Fin.sum_univ_two,
        hu.2.2.2, hu.2.2.1 0 1 (by decide), one_mul, zero_mul, add_zero]
    have hdet : (evalZero b).det = 1 := by
      have h : (φ (evalZero b)).det = 1 := (congrArg Matrix.det hB').symm.trans hb.1
      change ((evalZero b).map C).det = 1 at h
      rw [det_constant, ← C.map_one] at h
      exact C.injective h
    rw [hpivot]
    intro hzero
    rw [Matrix.det_fin_two, hzero, hb.2.2 1 0 (by decide), zero_mul, mul_zero, sub_zero] at hdet
    exact zero_ne_one hdet
  · intro ha
    let A := evalZero M
    have ha' : A 0 0 ≠ 0 := ha
    let l := A 1 0 / A 0 0
    let L : Matrix (Fin 2) (Fin 2) K := !![1, 0; l, 1]
    let B : Matrix (Fin 2) (Fin 2) K := !![A 0 0, A 0 1; 0, A 1 1 - l * A 0 1]
    have he : A = L * B := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [L, B, Matrix.mul_apply, Fin.sum_univ_two, l, ha']
    have hL : L.det = 1 := by simp [L, Matrix.det_fin_two_of]
    have hB : B.det = 1 := by
      have h : A.det = 1 := eval_det_const hm
      rwa [he, Matrix.det_mul, hL, one_mul] at h
    refine ⟨φ L, φ B, ⟨by change (L.map C).det = 1; simp [det_constant, hL], constant_neg L, ?_⟩,
      ⟨by change (B.map C).det = 1; simp [det_constant, hB], constant_pos B, ?_⟩, ?_⟩
    · rw [hφ]
      refine ⟨?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hij; decide) | rfl
      · intro i
        fin_cases i <;> rfl
    · rw [hφ]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; revert hij; decide) | rfl
    · exact (constant_of_filtration hm).trans ((congrArg φ he).trans (φ.map_mul _ _))

private lemma constant_minors {M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)}
    (hm : inFiltration 0 M) :
    (∃ g p, inGMinus g ∧ inGPlus p ∧ M = g * p ∧
      ∀ k : Fin 2, (leadingSubmatrix (evalZero p) k).det ≠ 0) ↔ evalZero M 0 0 ≠ 0 := by
  have hfirst : (leadingSubmatrix (evalZero M) (0 : Fin 2)).det = evalZero M 0 0 := by
    rw [Matrix.det_fin_one]
    rfl
  constructor
  · rintro ⟨g, p, hg, hp, he, hmnr⟩
    have hg1 : g = 1 := (constant_left hm he hg.2.1 hp).trans (by rw [hg.2.2, map_one_matrix])
    rw [hg1, one_mul] at he
    simpa only [← he, hfirst] using hmnr 0
  · intro h
    refine ⟨1, M, ⟨Matrix.det_one, ?_, eval_one⟩, ⟨hm.1, ?_⟩, (one_mul M).symm, ?_⟩
    · rw [← map_one_matrix]
      exact constant_neg _
    · rw [constant_of_filtration hm]
      exact constant_pos _
    · intro k
      fin_cases k
      · exact hfirst.symm ▸ h
      · have hh : leadingSubmatrix (evalZero M) (1 : Fin 2) = evalZero M := by
          ext i j
          rfl
        change (leadingSubmatrix (evalZero M) (1 : Fin 2)).det ≠ 0
        rw [hh, eval_det_const hm]
        exact one_ne_zero

private lemma intersection {M : Matrix (Fin n) (Fin n) (LaurentPolynomial F)}
    (hu : inUMinus M) (hb : inBMin M) : M = 1 := by
  have h : evalZero M = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hu.2.2.1 _ _ hij, Matrix.one_apply_ne hij.ne]
    · rw [hu.2.2.2, Matrix.one_apply_eq]
    · rw [hb.2.2 _ _ hij, Matrix.one_apply_ne hij.ne.symm]
  exact (constant_matrix hb.2.1 hu.2.1).trans (h ▸ map_one_matrix)

private lemma uniqueness (h4 : H4) (u v b c : Matrix (Fin n) (Fin n) (LaurentPolynomial F))
    (hu : inUMinus u) (hv : inUMinus v) (hb : inBMin b) (hc : inBMin c)
    (he : u * b = v * c) : u = v ∧ b = c := by
  obtain ⟨clu, clb⟩ := h4.1 F n
  have h : v.adjugate * u = c * b.adjugate := by
    calc
      v.adjugate * u = (v.adjugate * (u * b)) * b.adjugate := by
        rw [mul_assoc v.adjugate (u * b), mul_assoc u b,
          mul_adj_one hb.1, mul_one]
      _ = c * b.adjugate := by rw [he, ← mul_assoc v.adjugate v, adj_mul_one hv.1, one_mul]
  have hi := intersection (clu _ _ (clu _ _ hv hv).2 hu).1
    (h ▸ (clb _ _ hc (clb _ _ hb hb).2).1 : inBMin (v.adjugate * u))
  have huv : u = v := by
    calc
      u = v * (v.adjugate * u) := by rw [← mul_assoc, mul_adj_one hv.1, one_mul]
      _ = v := by rw [hi, mul_one]
  subst u
  have hc' := congrArg (fun A => v.adjugate * A) he
  change v.adjugate * (v * b) = v.adjugate * (v * c) at hc'
  rw [← mul_assoc, ← mul_assoc, adj_mul_one hv.1, one_mul, one_mul] at hc'
  exact ⟨rfl, hc'⟩

private lemma coeff_one (k : ℤ) : (1 : LaurentPolynomial F).coeff k = if k = 0 then 1 else 0 := by
  rw [← C.map_one, C_apply]

private lemma witnesses (h1 : H1) (h3 : H3) (hchar : (2 : F) ≠ 0) :
    (inFiltration 1 (witnessGood (F := F)) ∧
      ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inUMinus u ∧ inBMin b ∧ witnessGood = u * b) ∧
    (inFiltration 1 (witnessBirkhoffFail (F := F)) ∧
      ¬ ∃ g p : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inGMinus g ∧ inGPlus p ∧ witnessBirkhoffFail = g * p) ∧
    (inFiltration 0 (witnessGaussianFail (F := F)) ∧
      (∃ g p : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inGMinus g ∧ inGPlus p ∧ witnessGaussianFail = g * p) ∧
      ¬ ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inUMinus u ∧ inBMin b ∧ witnessGaussianFail = u * b) := by
  have ht : (T (-1) : LaurentPolynomial F) * T 1 = 1 := by rw [← T_add]; simp
  have htwo : C (2 : F) = (2 : LaurentPolynomial F) := map_natCast C 2
  have hd : (witnessBirkhoffFail (F := F)).det = 1 := by
    simp [witnessBirkhoffFail, Matrix.det_fin_two_of, mul_comm (T (1 : ℤ)) (T (-1)), ht]
  have hf : inFiltration 0 (witnessGaussianFail (F := F)) := by
    refine ⟨by simp [witnessGaussianFail, Matrix.det_fin_two_of], ?_⟩
    intro i j k hk
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    fin_cases i <;> fin_cases j <;> simp [witnessGaussianFail, coeff_one, hk0]
  refine ⟨⟨?_, ?_⟩, ⟨⟨hd, ?_⟩, ?_⟩, hf, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [witnessGood, Matrix.det_fin_two_of, one_mul, ht, htwo]
      ring
    · intro i j k hk
      have h0 : k ≠ 0 := by rintro rfl; simp at hk
      have h1' : (1 : ℤ) ≠ k := by rintro rfl; simp at hk
      have hm1 : (-1 : ℤ) ≠ k := by rintro rfl; simp at hk
      fin_cases i <;> fin_cases j <;> simp [witnessGood, coeff_one, C_apply, T_apply, h0, h1', hm1]
  · let a : LaurentPolynomial F := C ((2 : F)⁻¹)
    let u : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) := !![1, a * T (-1); 0, 1]
    let b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) := !![a, 0; T 1, C 2]
    have ha : a * C 2 = 1 := by
      change C ((2 : F)⁻¹) * C (2 : F) = 1
      rw [← C.map_mul, inv_mul_cancel₀ hchar, C.map_one]
    have haa : a + a = 1 := by rw [← mul_two, ← htwo, ha]
    have hat (k : ℤ) : (a * T (-1)).coeff k = (2 : F)⁻¹ * (T (-1) : LaurentPolynomial F).coeff k :=
      AddMonoidAlgebra.coeff_single_zero_mul _ _ _
    refine ⟨u, b, ⟨by simp [u, Matrix.det_fin_two_of], ?_, ?_⟩,
      ⟨by simp [b, Matrix.det_fin_two_of, ha], ?_, ?_⟩, ?_⟩
    · intro i j k hk
      fin_cases i <;> fin_cases j <;> simp [u, coeff_one, hat, T_apply, show k ≠ 0 by omega,
        show -1 ≠ k by omega]
    · refine ⟨?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hij; decide) | simp [evalZero, u, hat, T_apply]
      · intro i
        fin_cases i <;> simp [evalZero, u]
    · intro i j k hk
      fin_cases i <;> fin_cases j <;> simp [b, a, C_apply, T_apply, show k ≠ 0 by omega,
        show 1 ≠ k by omega]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; revert hij; decide) | simp [evalZero, b, T_apply]
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [u, b, witnessGood, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc a, ht, haa]
      rw [← mul_assoc, ha, one_mul]
  · intro i j k hk
    have h1' : (1 : ℤ) ≠ k := by rintro rfl; simp at hk
    have hm1 : (-1 : ℤ) ≠ k := by rintro rfl; simp at hk
    fin_cases i <;> fin_cases j <;> simp [witnessBirkhoffFail, T_apply, h1', hm1]
  · intro h
    have hi := ((h3.1 F 2 _ hd).mp h).1
    let v : PosVec F 2 := ⟨![0, 1], by
      intro i k hk
      fin_cases i <;> simp [coeff_one, ne_of_lt hk]⟩
    let z : PosVec F 2 := ⟨0, by intro i k hk; simp⟩
    have hz : toeplitzPos witnessBirkhoffFail v = toeplitzPos witnessBirkhoffFail z := by
      apply Subtype.ext
      funext i
      apply LaurentPolynomial.ext
      intro k
      fin_cases i <;> simp [toeplitzPos, truncPos, Finsupp.filter_apply, v, z,
        witnessBirkhoffFail, Matrix.mulVec, dotProduct, Fin.sum_univ_two, T_apply]
      omega
    have h10 := congrArg (fun w : PosVec F 2 => (w.val 1).coeff 0) (hi hz)
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [v, z, coeff_one] using h10)
  · refine ⟨1, witnessGaussianFail, ⟨Matrix.det_one, ?_, eval_one⟩, ⟨hf.1, ?_⟩, by simp⟩
    · rw [← map_one_matrix]
      exact constant_neg _
    · rw [constant_of_filtration hf]
      exact constant_pos _
  · intro h
    have hp := (h1 F _ hf).mp h
    exact hp (by simp [witnessGaussianFail, evalZero])

/-- On the missing constant rank-two case the Birkhoff negative factor is
trivial, hence both tests reduce to the same scalar pivot. The projection
comparison then transfers the two-stage criterion to every half-line. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_268765.main := by
  intro h1 h2 h3 h4
  have stages (K : Type) [Field K] (m : ℕ) (M : Matrix (Fin m) (Fin m) (LaurentPolynomial K))
      (hd : M.det = 1) :
      (∃ u b, inUMinus u ∧ inBMin b ∧ M = u * b) ↔
      (∃ g p, inGMinus g ∧ inGPlus p ∧ M = g * p ∧
        ∀ k : Fin m, (leadingSubmatrix (evalZero p) k).det ≠ 0) := by
    by_cases hn : m = 2
    · subst m
      by_cases hf : inFiltration 0 M
      · exact (h1 K M hf).trans (constant_minors hf).symm
      · exact (h2 K 2 M hd).1 (Or.inr hf)
    · exact (h2 K m M hd).1 (Or.inl hn)
  refine ⟨?_, h4.2, h3.1, stages, ?_, h3.2, ?_⟩
  · intro K _ m
    exact ⟨(h4.1 K m).1, (h4.1 K m).2, fun _ => intersection, uniqueness h4⟩
  · intro K _ m M hd
    exact (stages K m M hd).trans (h2 K m M hd).2
  · intro K _ hchar
    exact witnesses h1 h3 hchar

end OMA.R_mo_268765_R1
