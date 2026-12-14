import OMAReductions.R_oeis_a243366_R2

/-!
Proof of `oeis-a243366.R2.H1`.

We connect the truncated formal logarithm of the inverse suffix-automaton determinant
`∑ j < 2n+1, (j+1)⁻¹ S^(j+1)` to `T n k` (Dyck paths of semilength `n` with `k` occurrences of
`UDUUDU`) via three clean algebraic/combinatorial steps:
1. Purely algebraic Jacobi determinant-derivative formula in `Polynomial (MvPolynomial (Fin 3) ℝ)`:
   `derivative (det A) = trace (adjugate A * A.map derivative)` gives
   `(∑ j < m, (j+1)⁻¹ S_t^(j+1)).coeff m = m⁻¹ * trace (M^m)` for `1 - S_t = det (1 - t • M)`.
2. Exact trace expansion of `M^(2n+1)` for the 6-state `UDUUDU` suffix automaton over all binary
   words `w : Fin (2n+1) → Bool` and fixed states `s` (`runState s w = s`).
3. The Cycle Lemma (unique earliest minimum prefix height) plus the synchronizing word `DD`
   (which sends all 6 states to `0`) gives a bijection between `Dyck(n, k) × Fin (2n+1)` and
   valid pairs `(w, s)` with `n` `U`s, `n+1` `D`s, and `k` cyclic `UDUUDU` matches.
-/

open Finset MvPolynomial OMA.S_oeis_a243366

private abbrev R3 := MvPolynomial (Fin 3) ℝ

/-! ### Part 1: Algebraic Jacobi identity for `det (1 - t • M)` -/

private lemma derivative_det {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix n n (Polynomial R)) :
    Polynomial.derivative A.det = Matrix.trace (A.adjugate * A.map Polynomial.derivative) := by
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm n,
      Polynomial.derivative (Equiv.Perm.sign σ • ∏ i : n, A (σ i) i) =
        ∑ j : n, Equiv.Perm.sign σ •
          ((∏ i ∈ Finset.univ.erase j, A (σ i) i) * Polynomial.derivative (A (σ j) j)) := by
    intro σ
    rw [Units.smul_def, map_zsmul, Polynomial.derivative_prod_finset, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Units.smul_def]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hcol : (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
      ((∏ i ∈ Finset.univ.erase j, A (σ i) i) * Polynomial.derivative (A (σ j) j))) =
      (A.updateCol j (fun i => Polynomial.derivative (A i j))).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    congr 1
    rw [← Finset.prod_erase_mul Finset.univ (fun i => A.updateCol j (fun k => Polynomial.derivative (A k j)) (σ i) i)
      (Finset.mem_univ j)]
    rw [Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl (fun i hi => ?_)
    exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)).symm
  rw [hcol, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma polynomial_cancel_of_coeff_zero_eq_one {R : Type*} [CommRing R]
    {P G : Polynomial R} (hP0 : P.coeff 0 = 1) (m : ℕ)
    (hzero : ∀ d < m, (P * G).coeff d = 0) : ∀ d < m, G.coeff d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdm
    have h0 := hzero d hdm
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, d)] at h0
    · rw [hP0, one_mul] at h0; exact h0
    · intro x hx hne
      have hsum : x.1 + x.2 = d := by simpa using hx
      have hlt : x.2 < d := by
        rcases eq_or_lt_of_le (show x.2 ≤ d by omega) with h | h
        · exfalso; apply hne; ext <;> omega
        · exact h
      rw [ih x.2 hlt (lt_trans hlt hdm), mul_zero]
    · intro h; exact absurd (by simp) h

private lemma geometric_matrix_sum {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R) (m : ℕ) :
    ((1 : Matrix n n (Polynomial R)) - (Polynomial.X : Polynomial R) • M.map Polynomial.C) *
      (∑ r ∈ Finset.range m, ((Polynomial.X : Polynomial R) ^ r) • (M ^ r).map Polynomial.C) =
    (1 : Matrix n n (Polynomial R)) - ((Polynomial.X : Polynomial R) ^ m) • (M ^ m).map Polynomial.C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep : ((1 : Matrix n n (Polynomial R)) - (Polynomial.X : Polynomial R) • M.map Polynomial.C) *
        (((Polynomial.X : Polynomial R) ^ m) • (M ^ m).map Polynomial.C) =
        ((Polynomial.X : Polynomial R) ^ m) • (M ^ m).map Polynomial.C -
        ((Polynomial.X : Polynomial R) ^ (m + 1)) • (M ^ (m + 1)).map Polynomial.C := by
      rw [sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
      congr 2
      rw [pow_succ', ← Matrix.map_mul]
    rw [hstep]
    abel

private lemma jacobi_log_det_coeff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R3) (St : Polynomial R3)
    (hdet : ((1 : Matrix n n (Polynomial R3)) - (Polynomial.X : Polynomial R3) • M.map Polynomial.C).det = 1 - St)
    (hSt0 : St.coeff 0 = 0) (m : ℕ) (hm : 0 < m) :
    (∑ j ∈ Finset.range m, Polynomial.C (C ((j + 1 : ℝ)⁻¹)) * St ^ (j + 1)).coeff m =
      C ((m : ℝ)⁻¹) * Matrix.trace (M ^ m) := by
  let A : Matrix n n (Polynomial R3) :=
    (1 : Matrix n n (Polynomial R3)) - (Polynomial.X : Polynomial R3) • M.map Polynomial.C
  have hAderiv : A.map Polynomial.derivative = -(M.map Polynomial.C) := by
    ext i j
    dsimp [A]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hSt_deriv : Polynomial.derivative St = Matrix.trace (A.adjugate * M.map Polynomial.C) := by
    have h1 := congr_arg Polynomial.derivative hdet
    rw [derivative_det A, hAderiv, map_sub, Polynomial.derivative_one, zero_sub,
      Matrix.mul_neg, Matrix.trace_neg] at h1
    exact neg_inj.mp h1.symm
  let Fm : Matrix n n (Polynomial R3) :=
    ∑ r ∈ Finset.range m, ((Polynomial.X : Polynomial R3) ^ r) • (M ^ r).map Polynomial.C
  have hgeom : A * Fm = 1 - ((Polynomial.X : Polynomial R3) ^ m) • (M ^ m).map Polynomial.C :=
    geometric_matrix_sum M m
  have hadj_geom : (1 - St) • Fm =
      A.adjugate - ((Polynomial.X : Polynomial R3) ^ m) • (A.adjugate * (M ^ m).map Polynomial.C) := by
    have h1 := congr_arg (fun B => A.adjugate * B) hgeom
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at h1
    exact h1
  let Fpoly : Polynomial R3 :=
    ∑ r ∈ Finset.range m, Polynomial.C (Matrix.trace (M ^ (r + 1))) * Polynomial.X ^ r
  have htr_Fm : Matrix.trace (Fm * M.map Polynomial.C) = Fpoly := by
    dsimp [Fm, Fpoly]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, ← Matrix.map_mul, ← pow_succ]
    have htr : ((M ^ (r + 1)).map Polynomial.C).trace = Polynomial.C (M ^ (r + 1)).trace := by
      simp [Matrix.trace]
    rw [htr, smul_eq_mul, mul_comm]
  have hF_eq : (1 - St) * Fpoly =
      Polynomial.derivative St -
        Polynomial.X ^ m * Matrix.trace (A.adjugate * (M ^ m).map Polynomial.C * M.map Polynomial.C) := by
    have h1 := congr_arg (fun B => Matrix.trace (B * M.map Polynomial.C)) hadj_geom
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_Fm, Matrix.sub_mul, Matrix.trace_sub,
      ← hSt_deriv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h1
    exact h1
  let Q : Polynomial R3 :=
    ∑ j ∈ Finset.range m, Polynomial.C (C ((j + 1 : ℝ)⁻¹)) * St ^ (j + 1)
  have hQ_deriv : Polynomial.derivative Q =
      Polynomial.derivative St * ∑ j ∈ Finset.range m, St ^ j := by
    dsimp [Q]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow]
    have hne : ((j + 1 : ℝ)) ≠ 0 := by positivity
    have hc : Polynomial.C (C ((j + 1 : ℝ)⁻¹)) * ((j + 1 : ℕ) : Polynomial R3) = 1 := by
      have hcast : ((j + 1 : ℕ) : Polynomial R3) = Polynomial.C (C ((j + 1 : ℝ))) := by simp
      rw [hcast, ← map_mul, ← map_mul, inv_mul_cancel₀ hne, map_one, map_one]
    calc
      Polynomial.C (C ((j + 1 : ℝ)⁻¹)) * (((j + 1 : ℕ) : Polynomial R3) * St ^ j * Polynomial.derivative St)
          = (Polynomial.C (C ((j + 1 : ℝ)⁻¹)) * ((j + 1 : ℕ) : Polynomial R3)) *
              (St ^ j * Polynomial.derivative St) := by ring
      _ = 1 * (St ^ j * Polynomial.derivative St) := by rw [hc]
      _ = Polynomial.derivative St * St ^ j := by ring
  have hQ_eq : (1 - St) * Polynomial.derivative Q = Polynomial.derivative St * (1 - St ^ m) := by
    rw [hQ_deriv]
    have hgeomS : ∀ k : ℕ, (1 - St) * (∑ j ∈ Finset.range k, St ^ j) = 1 - St ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    calc
      (1 - St) * (Polynomial.derivative St * ∑ j ∈ Finset.range m, St ^ j)
          = Polynomial.derivative St * ((1 - St) * ∑ j ∈ Finset.range m, St ^ j) := by ring
      _ = Polynomial.derivative St * (1 - St ^ m) := by rw [hgeomS m]
  have hXdvd : Polynomial.X ∣ St := by
    rw [Polynomial.X_dvd_iff]
    exact hSt0
  have hXmdvd : Polynomial.X ^ m ∣ St ^ m := pow_dvd_pow_of_dvd hXdvd m
  have hzero : ∀ d < m, ((1 - St) * (Polynomial.derivative Q - Fpoly)).coeff d = 0 := by
    intro d hdm
    rw [mul_sub, hQ_eq, hF_eq]
    have hdiff : Polynomial.derivative St * (1 - St ^ m) -
        (Polynomial.derivative St -
          Polynomial.X ^ m * Matrix.trace (A.adjugate * (M ^ m).map Polynomial.C * M.map Polynomial.C)) =
        Polynomial.X ^ m * Matrix.trace (A.adjugate * (M ^ m).map Polynomial.C * M.map Polynomial.C) -
          Polynomial.derivative St * St ^ m := by ring
    rw [hdiff, Polynomial.coeff_sub]
    obtain ⟨U, hU⟩ := hXmdvd
    have h1 : (Polynomial.X ^ m * Matrix.trace (A.adjugate * (M ^ m).map Polynomial.C * M.map Polynomial.C)).coeff d = 0 :=
      Polynomial.coeff_X_pow_mul' _ _ _ |>.trans (if_neg (not_le.mpr hdm))
    have h2 : (Polynomial.derivative St * St ^ m).coeff d = 0 := by
      rw [hU, show Polynomial.derivative St * (Polynomial.X ^ m * U) =
          Polynomial.X ^ m * (Polynomial.derivative St * U) by ring]
      exact (Polynomial.coeff_X_pow_mul' _ _ _).trans (if_neg (not_le.mpr hdm))
    rw [h1, h2, sub_self]
  have hP0 : (1 - St).coeff 0 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, hSt0, sub_zero]
  have hcancel := polynomial_cancel_of_coeff_zero_eq_one hP0 m hzero (m - 1) (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_derivative] at hcancel
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [hm1] at hcancel
  have hFcoeff : Fpoly.coeff (m - 1) = Matrix.trace (M ^ m) := by
    dsimp [Fpoly]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (m - 1)]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, hm1]
    · intro r _ hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hFcoeff] at hcancel
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hmul := congr_arg (fun z => C ((m : ℝ)⁻¹) * z) hcancel
  have hcast_m : ((m - 1 : ℕ) : R3) + 1 = C (m : ℝ) := by
    have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
    rw [← h1]
    simp
  rw [hcast_m, ← mul_assoc, mul_comm (C ((m : ℝ)⁻¹)), mul_assoc, ← map_mul,
    inv_mul_cancel₀ hm_ne, map_one, mul_one] at hmul
  exact hmul

/-! ### Part 2: Grading homomorphism `gradePoly : R3 →+* Polynomial R3` -/

private noncomputable def gradePoly : R3 →+* Polynomial R3 :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp C)
    ![Polynomial.C (X 0) * Polynomial.X, Polynomial.C (X 1) * Polynomial.X, Polynomial.C (X 2)]

private lemma gradePoly_X0 : gradePoly (X 0) = Polynomial.C (X 0) * Polynomial.X := by
  simp [gradePoly]

private lemma gradePoly_X1 : gradePoly (X 1) = Polynomial.C (X 1) * Polynomial.X := by
  simp [gradePoly]

private lemma gradePoly_X2 : gradePoly (X 2) = Polynomial.C (X 2) := by
  simp [gradePoly]

private lemma gradePoly_C (r : ℝ) : gradePoly (C r) = Polynomial.C (C r) := by
  simp [gradePoly]

private lemma gradePoly_monomial (d : Fin 3 →₀ ℕ) (r : ℝ) :
    gradePoly (monomial d r) = Polynomial.C (monomial d r) * Polynomial.X ^ (d 0 + d 1) := by
  rw [monomial_eq, map_mul, gradePoly_C]
  have hprod : gradePoly (d.prod fun i k => (X i : R3) ^ k) =
      Polynomial.C (d.prod fun i k => (X i : R3) ^ k) * Polynomial.X ^ (d 0 + d 1) := by
    simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
      map_mul, map_pow, gradePoly_X0, gradePoly_X1, gradePoly_X2, mul_pow]
    ring
  rw [hprod, ← mul_assoc, ← map_mul]

private lemma coeff_gradePoly_coeff (f : R3) (e : Fin 3 →₀ ℕ) :
    ((gradePoly f).coeff (e 0 + e 1)).coeff e = f.coeff e := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [gradePoly_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h : e 0 + e 1 = d 0 + d 1
    · rw [if_pos h]
    · rw [if_neg h, coeff_zero, coeff_monomial, if_neg]
      intro hde
      apply h
      rw [hde]
  | add f g ihf ihg =>
    rw [map_add, Polynomial.coeff_add, coeff_add, coeff_add, ihf, ihg]

/-! ### Part 3: The 6-state `UDUUDU` suffix automaton and trace expansion -/

private def nextState : Fin 6 → Bool → Fin 6
  | 0, false => 0
  | 0, true  => 1
  | 1, false => 2
  | 1, true  => 1
  | 2, false => 0
  | 2, true  => 3
  | 3, false => 2
  | 3, true  => 4
  | 4, false => 5
  | 4, true  => 1
  | 5, false => 0
  | 5, true  => 3

private noncomputable def stepWeight (s : Fin 6) (b : Bool) : R3 :=
  if b then (if s = 5 then X 0 * X 2 else X 0) else X 1

private noncomputable def autMat : Matrix (Fin 6) (Fin 6) R3 :=
  fun s t => ∑ b : Bool, if nextState s b = t then stepWeight s b else 0

private def runState : Fin 6 → List Bool → Fin 6
  | s, [] => s
  | s, b :: bs => runState (nextState s b) bs

private def runMatches : Fin 6 → List Bool → ℕ
  | _, [] => 0
  | s, b :: bs => (if s = 5 ∧ b = true then 1 else 0) + runMatches (nextState s b) bs

private lemma runState_append (s : Fin 6) (l₁ l₂ : List Bool) :
    runState s (l₁ ++ l₂) = runState (runState s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b bs ih => exact ih (nextState s b)

private lemma runMatches_append (s : Fin 6) (l₁ l₂ : List Bool) :
    runMatches s (l₁ ++ l₂) = runMatches s l₁ + runMatches (runState s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [runMatches, runState]
  | cons b bs ih =>
    simp only [List.cons_append, runMatches, runState, ih (nextState s b)]
    omega

private lemma runState_dd (s : Fin 6) : runState s [false, false] = 0 := by
  fin_cases s <;> rfl

private lemma autMat_grade :
    autMat.map gradePoly = (Polynomial.X : Polynomial R3) • autMat.map Polynomial.C := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp [autMat]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs with h
  · cases b
    · simp only [stepWeight, Bool.false_eq_true, ite_false, gradePoly_X1]; ring
    · by_cases h5 : i = 5
      · simp only [stepWeight, ite_true, h5, map_mul, gradePoly_X0, gradePoly_X2]; ring
      · simp only [stepWeight, ite_true, h5, ite_false, gradePoly_X0]; ring
  · simp

private lemma det_one_sub_X_autMat :
    let p : R3 := X 0
    let q : R3 := X 1
    let u : R3 := X 2
    let S : R3 := p + q - (1 - u) * ((1 - p - q) * (p ^ 2 * q + p ^ 3 * q ^ 2) + p ^ 4 * q ^ 2)
    ((1 : Matrix (Fin 6) (Fin 6) (Polynomial R3)) - (Polynomial.X : Polynomial R3) • autMat.map Polynomial.C).det =
      1 - gradePoly S := by
  intro p q u S
  have h1 : gradePoly.mapMatrix (1 - autMat) =
      (1 : Matrix (Fin 6) (Fin 6) (Polynomial R3)) - (Polynomial.X : Polynomial R3) • autMat.map Polynomial.C := by
    rw [map_sub, map_one]
    exact congr_arg (1 - ·) autMat_grade
  rw [← h1, ← RingHom.map_det gradePoly]
  have hmat : 1 - autMat = !![1 - q, -p, 0, 0, 0, 0;
      0, 1 - p, -q, 0, 0, 0;
      -q, 0, 1, -p, 0, 0;
      0, 0, -q, 1, -p, 0;
      0, -p, 0, 0, 1, -q;
      -q, 0, 0, -(p * u), 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [autMat, nextState, stepWeight, p, q, u]
  rw [hmat, OMA.R_oeis_a243366_R2.word_determinant p q u]
  have hS : 1 - p - q + (1 - u) * ((1 - p - q) * (p ^ 2 * q + p ^ 3 * q ^ 2) + p ^ 4 * q ^ 2) =
      1 - S := by dsimp [S]; ring
  rw [hS, map_sub, map_one]

private def countTrue {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i => w i = true)).card

private def countFalse {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i => w i = false)).card

private lemma autMat_pow_apply (L : ℕ) (s t : Fin 6) :
    (autMat ^ L) s t =
      ∑ w : Fin L → Bool,
        if runState s (List.ofFn w) = t
        then (X 0 : R3) ^ countTrue w * (X 1 : R3) ^ countFalse w *
          (X 2 : R3) ^ runMatches s (List.ofFn w)
        else 0 := by
  induction L generalizing s with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    simp [runState, runMatches, countTrue, countFalse, Matrix.one_apply]
  | succ L ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hrow : ∀ r : Fin 6,
        autMat s r * (∑ w : Fin L → Bool,
          if runState r (List.ofFn w) = t
          then (X 0 : R3) ^ countTrue w * (X 1 : R3) ^ countFalse w *
            (X 2 : R3) ^ runMatches r (List.ofFn w)
          else 0) =
        ∑ b : Bool, if nextState s b = r then
          stepWeight s b * (∑ w : Fin L → Bool,
            if runState r (List.ofFn w) = t
            then (X 0 : R3) ^ countTrue w * (X 1 : R3) ^ countFalse w *
              (X 2 : R3) ^ runMatches r (List.ofFn w)
            else 0) else 0 := by
      intro r
      dsimp [autMat]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs <;> simp
    simp_rw [hrow]
    rw [Finset.sum_comm]
    have hcollapse : ∀ b : Bool,
        (∑ r : Fin 6, if nextState s b = r then
          stepWeight s b * (∑ w : Fin L → Bool,
            if runState r (List.ofFn w) = t
            then (X 0 : R3) ^ countTrue w * (X 1 : R3) ^ countFalse w *
              (X 2 : R3) ^ runMatches r (List.ofFn w)
            else 0) else 0) =
        ∑ w : Fin L → Bool,
          if runState s (b :: List.ofFn w) = t
          then (X 0 : R3) ^ countTrue (Fin.cons b w) * (X 1 : R3) ^ countFalse (Fin.cons b w) *
            (X 2 : R3) ^ runMatches s (b :: List.ofFn w)
          else 0 := by
      intro b
      rw [Finset.sum_ite_eq Finset.univ (nextState s b), if_pos (Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have hct : countTrue (Fin.cons b w) = (if b = true then 1 else 0) + countTrue w := by
        dsimp [countTrue]
        rw [Fin.card_filter_univ_succ]
        cases b <;> simp [Fin.cons_zero, Fin.cons_succ, add_comm]
      have hcf : countFalse (Fin.cons b w) = (if b = false then 1 else 0) + countFalse w := by
        dsimp [countFalse]
        rw [Fin.card_filter_univ_succ]
        cases b <;> simp [Fin.cons_zero, Fin.cons_succ, add_comm]
      simp only [runState, runMatches, hct, hcf]
      by_cases hst : runState (nextState s b) (List.ofFn w) = t
      · rw [if_pos hst, if_pos hst]
        cases b <;> by_cases hs5 : s = 5 <;>
          simp [stepWeight, hs5, pow_add] <;> ring
      · rw [if_neg hst, if_neg hst, mul_zero]
    simp_rw [hcollapse]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ (fun ⟨b, w⟩ => ?_)
    simp [Fin.consEquiv, List.ofFn_succ]

/-! ### Part 4: Suffix automaton correctness via reversed lists -/

private def stateOfRev : List Bool → Fin 6
  | false :: true :: true :: false :: true :: _ => 5
  | true :: true :: false :: true :: _ => 4
  | true :: false :: true :: _ => 3
  | false :: true :: _ => 2
  | true :: _ => 1
  | _ => 0

private lemma nextState_stateOfRev (r : List Bool) (b : Bool) :
    nextState (stateOfRev r) b = stateOfRev (b :: r) := by
  rcases r with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, t⟩⟩⟩⟩⟩ <;>
    cases b <;>
    (try cases a1) <;> (try cases a2) <;> (try cases a3) <;> (try cases a4) <;> (try cases a5) <;>
    rfl

private lemma match_iff_take6 (r : List Bool) (b : Bool) :
    (stateOfRev r = 5 ∧ b = true) ↔
      (b :: r).take 6 = [true, false, true, true, false, true] := by
  rcases r with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, t⟩⟩⟩⟩⟩ <;>
    cases b <;>
    (try cases a1) <;> (try cases a2) <;> (try cases a3) <;> (try cases a4) <;> (try cases a5) <;>
    simp [stateOfRev]

private lemma runState_zero_eq_stateOfRev (p : List Bool) :
    runState 0 p = stateOfRev p.reverse := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [runState_append, ih, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact nextState_stateOfRev l.reverse b

private lemma occurrences_append_singleton (l : List Bool) (b : Bool) :
    occurrences (l ++ [b]) =
      occurrences l + (if stateOfRev l.reverse = 5 ∧ b = true then 1 else 0) := by
  unfold occurrences
  rw [List.length_append, List.length_singleton]
  by_cases hl : l.length < 5
  · have h1 : l.length + 1 - 5 = 0 := by omega
    have h2 : l.length - 5 = 0 := by omega
    rw [h1, h2]
    have hno : ¬(stateOfRev l.reverse = 5 ∧ b = true) := by
      intro h
      have htake := (match_iff_take6 l.reverse b).mp h
      have hlen := congr_arg List.length htake
      simp only [List.length_take, List.length_cons, List.length_reverse] at hlen
      omega
    simp [hno]
  · have hlen5 : l.length + 1 - 5 = (l.length - 5) + 1 := by omega
    rw [hlen5, Finset.range_add_one, Finset.filter_insert]
    have hfilt_eq :
        (Finset.range (l.length - 5)).filter
          (fun i => ((l ++ [b]).drop i).take 6 = [true, false, true, true, false, true]) =
        (Finset.range (l.length - 5)).filter
          (fun i => (l.drop i).take 6 = [true, false, true, true, false, true]) := by
      refine Finset.filter_congr (fun i hi => ?_)
      have hi' : i < l.length - 5 := Finset.mem_range.mp hi
      have hdrop : ((l ++ [b]).drop i).take 6 = (l.drop i).take 6 := by
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      rw [hdrop]
    have hnotmem : l.length - 5 ∉ (Finset.range (l.length - 5)).filter
        (fun i => (l.drop i).take 6 = [true, false, true, true, false, true]) := by
      intro h
      exact (lt_irrefl _) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    have hlast : (((l ++ [b]).drop (l.length - 5)).take 6 = [true, false, true, true, false, true]) ↔
        (stateOfRev l.reverse = 5 ∧ b = true) := by
      rw [match_iff_take6]
      have hlen_sub : ((l ++ [b]).drop (l.length - 5)).length = 6 := by
        simp; omega
      have htake_eq : ((l ++ [b]).drop (l.length - 5)).take 6 = (l ++ [b]).drop (l.length - 5) :=
        List.take_of_length_le (le_of_eq hlen_sub)
      rw [htake_eq]
      have hrev_eq : ((b :: l.reverse).take 6).reverse = (l ++ [b]).drop (l.length - 5) := by
        have h1 : b :: l.reverse = (l ++ [b]).reverse := by simp
        rw [h1, List.take_reverse, List.reverse_reverse, List.length_append, List.length_singleton]
        congr 1
      have hpal : ([true, false, true, true, false, true] : List Bool).reverse =
          [true, false, true, true, false, true] := rfl
      constructor
      · intro h
        have h2 := congr_arg List.reverse h
        rw [← hrev_eq, List.reverse_reverse, hpal] at h2
        exact h2
      · intro h
        rw [← hrev_eq, h, hpal]
    rw [hfilt_eq]
    by_cases h1 : ((l ++ [b]).drop (l.length - 5)).take 6 = [true, false, true, true, false, true]
    · rw [if_pos h1, if_pos (hlast.mp h1), Finset.card_insert_of_notMem hnotmem]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hlast.mpr h2)), add_zero]

private lemma runMatches_zero_eq_occurrences (p : List Bool) :
    runMatches 0 p = occurrences p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [runMatches_append, ih, runState_zero_eq_stateOfRev, occurrences_append_singleton]
    simp [runMatches]

/-! ### Part 5: Cycle Lemma and bijection between `Dyck(n, k) × Fin (2n+1)` and trace pairs -/

private lemma height_append (l₁ l₂ : List Bool) :
    height (l₁ ++ l₂) = height l₁ + height l₂ := by
  simp [height, List.map_append, List.sum_append]

private lemma height_ofFn_counts {L : ℕ} (w : Fin L → Bool) :
    height (List.ofFn w) = (countTrue w : ℤ) - (countFalse w : ℤ) := by
  induction L with
  | zero => simp [height, countTrue, countFalse]
  | succ L ih =>
    rw [List.ofFn_succ, height, List.map_cons, List.sum_cons]
    have hrest : height (List.ofFn (fun i : Fin L => w i.succ)) =
        (countTrue (fun i : Fin L => w i.succ) : ℤ) - (countFalse (fun i : Fin L => w i.succ) : ℤ) :=
      ih (fun i => w i.succ)
    have hct : countTrue w = (if w 0 = true then 1 else 0) + countTrue (fun i : Fin L => w i.succ) := by
      dsimp [countTrue]
      rw [Fin.card_filter_univ_succ]
      cases w 0 <;> simp [add_comm]
    have hcf : countFalse w = (if w 0 = false then 1 else 0) + countFalse (fun i : Fin L => w i.succ) := by
      dsimp [countFalse]
      rw [Fin.card_filter_univ_succ]
      cases w 0 <;> simp [add_comm]
    change (if w 0 = true then (1 : ℤ) else -1) + height (List.ofFn (fun i : Fin L => w i.succ)) = _
    rw [hrest, hct, hcf]
    cases w 0 <;> simp <;> ring

private lemma countTrue_add_countFalse {L : ℕ} (w : Fin L → Bool) :
    countTrue w + countFalse w = L := by
  dsimp [countTrue, countFalse]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin L => w i = true)
      (Finset.univ.filter fun i : Fin L => w i = false) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; rw [h1] at h2; cases h2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i : Fin L => w i = true) ∪
      (Finset.univ.filter fun i : Fin L => w i = false) = Finset.univ := by
    ext i; cases w i <;> simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

private lemma dyck_snoc_unique_fixed (n : ℕ) (d : Fin (2 * n) → Bool)
    (h0 : height (List.ofFn d) = 0)
    (hnn : ∀ i : ℕ, 0 ≤ height ((List.ofFn d).take i)) :
    ∀ s : Fin 6, runState s (List.ofFn d ++ [false]) = s ↔ s = 0 := by
  rcases n with _ | n
  · have hd : List.ofFn d = [] := by simp
    rw [hd]
    intro s; fin_cases s <;> decide
  · have hlen : (List.ofFn d).length = 2 * n + 2 := by simp
    have hne : List.ofFn d ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hlast_false : (List.ofFn d).getLast hne = false := by
      have hsplit := List.dropLast_append_getLast hne
      have htake : (List.ofFn d).take (2 * n + 1) = (List.ofFn d).dropLast := by
        rw [List.dropLast_eq_take, hlen]; rfl
      have hge : 0 ≤ height (List.ofFn d).dropLast := by rw [← htake]; exact hnn (2 * n + 1)
      have hsum : height (List.ofFn d) = height (List.ofFn d).dropLast +
          (if (List.ofFn d).getLast hne then (1 : ℤ) else -1) := by
        conv_lhs => rw [← hsplit, height_append]
        simp [height]
      cases hb : (List.ofFn d).getLast hne
      · rfl
      · rw [hb, if_pos rfl] at hsum; omega
    have hdd : List.ofFn d ++ [false] = (List.ofFn d).dropLast ++ [false, false] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, hlast_false]
      simp [List.append_assoc]
    intro s
    rw [hdd, runState_append, runState_dd]
    exact eq_comm

private def rotWord {L : ℕ} (w : Fin L → Bool) (r : Fin L) : Fin L → Bool :=
  fun i => w (i + r)

private lemma list_ofFn_rotWord {L : ℕ} [NeZero L] (w : Fin L → Bool) (r : Fin L) :
    List.ofFn (rotWord w r) = (List.ofFn w).drop r.val ++ (List.ofFn w).take r.val := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, rotWord, List.getElem_append, List.length_drop,
      List.length_ofFn, List.getElem_drop, List.getElem_take]
    by_cases h : i < L - r.val
    · rw [dif_pos h]
      congr 1
      ext
      simp only [Fin.val_add]
      rw [Nat.mod_eq_of_lt (by omega), add_comm]
    · rw [dif_neg h]
      congr 1
      ext
      simp only [Fin.val_add]
      have hsum : i + r.val = L + (i - (L - r.val)) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private def snocFalse {m : ℕ} (f : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) f false

private lemma list_ofFn_snoc {n : ℕ} {α : Type*} (f : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc (α := fun _ => α) f a) = List.ofFn f ++ [a] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
    by_cases h : i < n
    · rw [dif_pos h]
      have hcast : (⟨i, hi1⟩ : Fin (n + 1)) = (⟨i, h⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · rw [dif_neg h]
      have hi : (⟨i, hi1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
      rw [hi, Fin.snoc_last]

private lemma countTrue_rotWord {L : ℕ} [NeZero L] (w : Fin L → Bool) (r : Fin L) :
    countTrue (rotWord w r) = countTrue w := by
  unfold countTrue
  refine Finset.card_bij (fun i _ => i + r) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ h; exact add_right_cancel h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨j - r, ?_, sub_add_cancel j r⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [rotWord, sub_add_cancel] using hj.2⟩

private lemma countFalse_rotWord {L : ℕ} [NeZero L] (w : Fin L → Bool) (r : Fin L) :
    countFalse (rotWord w r) = countFalse w := by
  have h1 := countTrue_add_countFalse (rotWord w r)
  have h2 := countTrue_add_countFalse w
  rw [countTrue_rotWord] at h1
  omega

private lemma dyck_rot_min_idx (n : ℕ) (d : Fin (2 * n) → Bool)
    (h0 : height (List.ofFn d) = 0)
    (hnn : ∀ i : ℕ, 0 ≤ height ((List.ofFn d).take i))
    (r : Fin (2 * n + 1)) :
    let d' : Fin (2 * n + 1) → Bool := snocFalse d
    let w : Fin (2 * n + 1) → Bool := rotWord d' r
    let jstar : Fin (2 * n + 1) := -r
    (∀ i : Fin (2 * n + 1), height ((List.ofFn w).take jstar.val) ≤ height ((List.ofFn w).take i.val)) ∧
    (∀ i : Fin (2 * n + 1), i < jstar →
      height ((List.ofFn w).take jstar.val) < height ((List.ofFn w).take i.val)) := by
  intro d' w jstar
  have hd'_list : List.ofFn d' = List.ofFn d ++ [false] := by
    dsimp [d', snocFalse]; exact list_ofFn_snoc d false
  have hd'_height : height (List.ofFn d') = -1 := by
    rw [hd'_list, height_append, h0]; simp [height]
  have hd'_nn : ∀ t ≤ 2 * n, 0 ≤ height ((List.ofFn d').take t) := by
    intro t ht
    rw [hd'_list, List.take_append_of_le_length (by simp; omega)]
    exact hnn t
  have hw_list : List.ofFn w = (List.ofFn d').drop r.val ++ (List.ofFn d').take r.val :=
    list_ofFn_rotWord d' r
  by_cases hr0 : r.val = 0
  · have hr : r = 0 := Fin.ext hr0
    have hj : jstar = 0 := by dsimp [jstar]; rw [hr, neg_zero]
    have hw_eq : List.ofFn w = List.ofFn d' := by rw [hw_list, hr0]; simp
    constructor
    · intro i
      rw [hj, hw_eq]
      simp only [Fin.val_zero, List.take_zero, height, List.map_nil, List.sum_nil]
      exact hd'_nn i.val (by omega)
    · intro i hi
      rw [hj] at hi
      exact absurd hi (Fin.not_lt_zero i)
  · have hrne : r ≠ 0 := fun h => hr0 (by simp [h])
    have hj_val : jstar.val = 2 * n + 1 - r.val := by
      dsimp [jstar]
      rw [Fin.val_neg]
      simp [hrne]
    let A := (List.ofFn d').take r.val
    let B := (List.ofFn d').drop r.val
    have hAB : A ++ B = List.ofFn d' := List.take_append_drop r.val (List.ofFn d')
    have hlenB : B.length = 2 * n + 1 - r.val := by simp [B]
    have hheightB : height B = -1 - height A := by
      have h := congr_arg height hAB
      rw [height_append, hd'_height] at h
      linarith
    have hj_height : height ((List.ofFn w).take jstar.val) = -1 - height A := by
      rw [hw_list, hj_val, ← hlenB, List.take_left, hheightB]
    have hi_formula : ∀ i : Fin (2 * n + 1),
        (i.val < jstar.val → height ((List.ofFn w).take i.val) =
          height ((List.ofFn d').take (r.val + i.val)) - height A) ∧
        (jstar.val ≤ i.val → height ((List.ofFn w).take i.val) =
          -1 - height A + height ((List.ofFn d').take (i.val - jstar.val))) := by
      intro i
      constructor
      · intro hilt
        rw [hw_list, List.take_append_of_le_length (by rw [hlenB]; omega)]
        have h1 : A ++ B.take i.val = (List.ofFn d').take (r.val + i.val) := by
          dsimp [A, B]
          rw [← List.take_append_drop r.val ((List.ofFn d').take (r.val + i.val)),
            List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
            Nat.add_sub_cancel_left]
        have h2 := congr_arg height h1
        rw [height_append] at h2
        linarith
      · intro hige
        rw [hw_list, List.take_append, hlenB, ← hj_val]
        have h1 : B.take i.val = B := List.take_of_length_le (by rw [hlenB]; omega)
        rw [h1, height_append, hheightB, List.take_take, Nat.min_eq_left (by omega)]
    constructor
    · intro i
      rw [hj_height]
      by_cases hlt : i.val < jstar.val
      · rw [(hi_formula i).1 hlt]
        have hge := hd'_nn (r.val + i.val) (by omega)
        linarith
      · rw [(hi_formula i).2 (not_lt.mp hlt)]
        have hge := hd'_nn (i.val - jstar.val) (by omega)
        linarith
    · intro i hi
      rw [hj_height, (hi_formula i).1 hi]
      have hge := hd'_nn (r.val + i.val) (by omega)
      linarith

private lemma exists_unique_dyck_of_word (n : ℕ) (w : Fin (2 * n + 1) → Bool)
    (hct : countTrue w = n) (hcf : countFalse w = n + 1) :
    ∃! dr : {d : Fin (2 * n) → Bool //
      height (List.ofFn d) = 0 ∧ ∀ i : ℕ, 0 ≤ height ((List.ofFn d).take i)} × Fin (2 * n + 1),
      rotWord (snocFalse dr.1.1) dr.2 = w := by
  have hmin_exists : ∃ j : Fin (2 * n + 1),
      (∀ i : Fin (2 * n + 1), height ((List.ofFn w).take j.val) ≤ height ((List.ofFn w).take i.val)) ∧
      (∀ i : Fin (2 * n + 1), i < j →
        height ((List.ofFn w).take j.val) < height ((List.ofFn w).take i.val)) := by
    let m : ℤ := (Finset.univ : Finset (Fin (2 * n + 1))).inf' Finset.univ_nonempty
      (fun i => height ((List.ofFn w).take i.val))
    let S : Finset (Fin (2 * n + 1)) :=
      Finset.univ.filter (fun i => height ((List.ofFn w).take i.val) = m)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin (2 * n + 1) => height ((List.ofFn w).take i.val))
    have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀.symm⟩⟩
    let j : Fin (2 * n + 1) := S.min' hSne
    have hjS : j ∈ S := Finset.min'_mem S hSne
    have hjm : height ((List.ofFn w).take j.val) = m := (Finset.mem_filter.mp hjS).2
    refine ⟨j, ?_, ?_⟩
    · intro i
      rw [hjm]
      exact Finset.inf'_le (fun i : Fin (2 * n + 1) => height ((List.ofFn w).take i.val)) (Finset.mem_univ i)
    · intro i hi
      have hle : m ≤ height ((List.ofFn w).take i.val) :=
        Finset.inf'_le (fun i : Fin (2 * n + 1) => height ((List.ofFn w).take i.val)) (Finset.mem_univ i)
      rw [hjm]
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
        exact not_le_of_gt hi (Finset.min'_le S i hiS)
      · exact hlt
  obtain ⟨j, hj_min, hj_first⟩ := hmin_exists
  let w' : Fin (2 * n + 1) → Bool := rotWord w j
  have hw_height : height (List.ofFn w) = -1 := by
    rw [height_ofFn_counts, hct, hcf]; push_cast; ring
  have hw'_list : List.ofFn w' = (List.ofFn w).drop j.val ++ (List.ofFn w).take j.val :=
    list_ofFn_rotWord w j
  have hw'_nn : ∀ t ≤ 2 * n, 0 ≤ height ((List.ofFn w').take t) := by
    intro t ht
    let A := (List.ofFn w).take j.val
    let B := (List.ofFn w).drop j.val
    have hlenB : B.length = 2 * n + 1 - j.val := by simp [B]
    have hheightB : height B = -1 - height A := by
      have h := congr_arg height (List.take_append_drop j.val (List.ofFn w))
      rw [height_append, hw_height] at h
      linarith
    by_cases hlt : t ≤ B.length
    · rw [hw'_list, List.take_append_of_le_length hlt]
      have h1 : A ++ B.take t = (List.ofFn w).take (j.val + t) := by
        dsimp [A, B]
        rw [← List.take_append_drop j.val ((List.ofFn w).take (j.val + t)),
          List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
          Nat.add_sub_cancel_left]
      have h2 := congr_arg height h1
      rw [height_append] at h2
      by_cases hlast : j.val + t = 2 * n + 1
      · have hjpos : 0 < j := Fin.pos_iff_ne_zero.mpr (by intro h; simp [h] at hlast; omega)
        have hstrict0 := hj_first 0 hjpos
        rw [Fin.val_zero, List.take_zero] at hstrict0
        have hnil0 : height [] = 0 := rfl
        rw [hnil0] at hstrict0
        have hBtake : B.take t = B := List.take_of_length_le (by rw [hlenB]; omega)
        rw [hBtake, hheightB]
        dsimp [A]
        omega
      · have hle := hj_min ⟨j.val + t, by omega⟩
        dsimp [A] at h2 ⊢
        linarith
    · rw [hw'_list, List.take_append]
      have h1 : B.take t = B := List.take_of_length_le (le_of_not_ge hlt)
      have hlt_nat : t - B.length < j.val := by omega
      have hmin_eq : min (t - B.length) j.val = t - B.length := Nat.min_eq_left (le_of_lt hlt_nat)
      rw [h1, height_append, hheightB]
      dsimp only [A]
      change 0 ≤ -1 - height ((List.ofFn w).take j.val) +
        height (((List.ofFn w).take j.val).take (t - B.length))
      rw [List.take_take, hmin_eq]
      have hstrict := hj_first ⟨t - B.length, by omega⟩ hlt_nat
      dsimp only at hstrict
      omega
  have hw'_height : height (List.ofFn w') = -1 := by
    rw [height_ofFn_counts, countTrue_rotWord, countFalse_rotWord, hct, hcf]; push_cast; ring
  have hw'_last : w' (Fin.last (2 * n)) = false := by
    have hsplit : List.ofFn w' = (List.ofFn w').take (2 * n) ++ [w' (Fin.last (2 * n))] := by
      have h := list_ofFn_snoc (Fin.init w') (w' (Fin.last (2 * n)))
      rw [Fin.snoc_init_self] at h
      rw [h, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hge := hw'_nn (2 * n) le_rfl
    have hsum := congr_arg height hsplit
    rw [height_append, hw'_height] at hsum
    cases hb : w' (Fin.last (2 * n))
    · rfl
    · rw [hb] at hsum
      have htrue : height [true] = 1 := rfl
      rw [htrue] at hsum
      omega
  let d : Fin (2 * n) → Bool := Fin.init w'
  have hsnoc : snocFalse d = w' := by
    dsimp [snocFalse]
    rw [← hw'_last]; exact Fin.snoc_init_self w'
  have hd_h0 : height (List.ofFn d) = 0 := by
    have h := congr_arg height (list_ofFn_snoc d false)
    change height (List.ofFn (snocFalse d)) = height (List.ofFn d ++ [false]) at h
    rw [hsnoc, hw'_height, height_append] at h
    have hfalse : height [false] = -1 := rfl
    rw [hfalse] at h
    linarith
  have hd_nn : ∀ i : ℕ, 0 ≤ height ((List.ofFn d).take i) := by
    intro i
    by_cases hi : i ≤ 2 * n
    · have h1 : (List.ofFn w').take i = (List.ofFn d).take i := by
        rw [← hsnoc, snocFalse, list_ofFn_snoc, List.take_append_of_le_length (by simp; omega)]
      rw [← h1]
      exact hw'_nn i hi
    · rw [List.take_of_length_le (by simp; omega), hd_h0]
  have hrot_back : rotWord (snocFalse d) (-j) = w := by
    rw [hsnoc]
    funext i
    simp [rotWord, w', add_assoc]
  refine ⟨⟨⟨d, hd_h0, hd_nn⟩, -j⟩, hrot_back, ?_⟩
  rintro ⟨⟨d₁, hd₁_0, hd₁_nn⟩, r₁⟩ hrot₁
  dsimp only at hrot₁
  have hmin₁ := dyck_rot_min_idx n d₁ hd₁_0 hd₁_nn r₁
  dsimp only at hmin₁
  rw [hrot₁] at hmin₁
  have hj_eq : -r₁ = j := by
    rcases lt_trichotomy (-r₁) j with hlt | heq | hgt
    · exact absurd (hmin₁.1 j) (not_le_of_gt (hj_first (-r₁) hlt))
    · exact heq
    · exact absurd (hj_min (-r₁)) (not_le_of_gt (hmin₁.2 j hgt))
  have hr₁ : r₁ = -j := by rw [← hj_eq, neg_neg]
  have hd₁_eq : d₁ = d := by
    have hsnoc_eq : snocFalse d₁ = snocFalse d := by
      funext i
      have h := congr_fun (hrot₁.trans hrot_back.symm) (i - r₁)
      simpa [rotWord, hr₁] using h
    funext i
    have h := congr_fun hsnoc_eq i.castSucc
    simpa [snocFalse, Fin.snoc_castSucc] using h
  exact Prod.ext (Subtype.ext hd₁_eq) hr₁

private lemma trace_autMat_coeff (n k : ℕ) :
    (Matrix.trace (autMat ^ (2 * n + 1))).coeff
      ((Finsupp.single (0 : Fin 3) n + Finsupp.single 1 n + Finsupp.single 2 k) + Finsupp.single 1 1) =
    ((2 * n + 1 : ℕ) : ℝ) * (T n k : ℝ) := by
  classical
  let e : Fin 3 →₀ ℕ :=
    (Finsupp.single (0 : Fin 3) n + Finsupp.single 1 n + Finsupp.single 2 k) + Finsupp.single 1 1
  have he0 : e 0 = n := by simp [e]
  have he1 : e 1 = n + 1 := by simp [e]
  have he2 : e 2 = k := by simp [e]
  have hmon_coeff : ∀ a b c : ℕ,
      ((X 0 : R3) ^ a * (X 1 : R3) ^ b * (X 2 : R3) ^ c).coeff e =
        if a = n ∧ b = n + 1 ∧ c = k then 1 else 0 := by
    intro a b c
    have hm : (X 0 : R3) ^ a * (X 1 : R3) ^ b * (X 2 : R3) ^ c =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) (1 : ℝ) := by
      simp [X, monomial_pow, monomial_mul]
    rw [hm, coeff_monomial]
    have hiff : (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c = e) ↔
        (a = n ∧ b = n + 1 ∧ c = k) := by
      constructor
      · intro h
        have h0 := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h
        have h1 := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
        have h2 := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h
        simp [he0, he1, he2] at h0 h1 h2
        exact ⟨h0, h1, h2⟩
      · rintro ⟨rfl, rfl, rfl⟩
        ext i
        fin_cases i <;> simp [e]
    by_cases h : a = n ∧ b = n + 1 ∧ c = k
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, autMat_pow_apply]
  rw [coeff_sum]
  simp_rw [coeff_sum]
  have hterm : ∀ (s : Fin 6) (w : Fin (2 * n + 1) → Bool),
      (if runState s (List.ofFn w) = s
       then (X 0 : R3) ^ countTrue w * (X 1 : R3) ^ countFalse w *
         (X 2 : R3) ^ runMatches s (List.ofFn w)
       else 0).coeff e =
      if countTrue w = n ∧ countFalse w = n + 1 ∧
          runState s (List.ofFn w) = s ∧ runMatches s (List.ofFn w) = k
      then (1 : ℝ) else 0 := by
    intro s w
    split_ifs with h1 h2 h3
    · rw [hmon_coeff, if_pos ⟨h2.1, h2.2.1, h2.2.2.2⟩]
    · rw [hmon_coeff, if_neg]
      intro h; exact h2 ⟨h.1, h.2.1, h1, h.2.2⟩
    · exact absurd h3.2.2.1 h1
    · simp
  have hsum_eq :
      (∑ s : Fin 6, ∑ w : Fin (2 * n + 1) → Bool,
        (if runState s (List.ofFn w) = s
         then (X 0 : R3) ^ countTrue w * (X 1 : R3) ^ countFalse w *
           (X 2 : R3) ^ runMatches s (List.ofFn w)
         else 0).coeff e) =
      ∑ s : Fin 6, ∑ w : Fin (2 * n + 1) → Bool,
        if countTrue w = n ∧ countFalse w = n + 1 ∧
            runState s (List.ofFn w) = s ∧ runMatches s (List.ofFn w) = k
        then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun w _ => hterm s w))
  rw [hsum_eq]
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_boole]
  let Pset := {p : Fin 6 × (Fin (2 * n + 1) → Bool) //
    countTrue p.2 = n ∧ countFalse p.2 = n + 1 ∧
      runState p.1 (List.ofFn p.2) = p.1 ∧ runMatches p.1 (List.ofFn p.2) = k}
  let Dset := {w : Fin (2 * n) → Bool //
    let p := List.ofFn w
    height p = 0 ∧ (∀ i : ℕ, 0 ≤ height (p.take i)) ∧ occurrences p = k}
  have hcard_lhs : (Finset.univ.filter fun p : Fin 6 × (Fin (2 * n + 1) → Bool) =>
      countTrue p.2 = n ∧ countFalse p.2 = n + 1 ∧
        runState p.1 (List.ofFn p.2) = p.1 ∧ runMatches p.1 (List.ofFn p.2) = k).card =
      Fintype.card Pset := by
    rw [Fintype.card_subtype]
  rw [hcard_lhs]
  have hequiv : Fintype.card Pset = Fintype.card (Dset × Fin (2 * n + 1)) := by
    symm
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective (fun dr : Dset × Fin (2 * n + 1) =>
      let d' := snocFalse dr.1.1
      let s := runState 0 ((List.ofFn d').take dr.2.val)
      let w := rotWord d' dr.2
      ⟨(s, w), ?_⟩) ⟨?_, ?_⟩
    · dsimp only
      set d' := snocFalse dr.1.1
      have hd'_list : List.ofFn d' = List.ofFn dr.1.1 ++ [false] := list_ofFn_snoc dr.1.1 false
      have hct_d' : countTrue d' = n := by
        have hcard := countTrue_add_countFalse d'
        have hh : height (List.ofFn d') = -1 := by
          rw [hd'_list, height_append, dr.1.2.1]
          have hfalse : height [false] = -1 := rfl
          rw [hfalse]; ring
        have hh2 := height_ofFn_counts d'
        omega
      have hcf_d' : countFalse d' = n + 1 := by
        have hcard := countTrue_add_countFalse d'
        omega
      have hct_w : countTrue (rotWord d' dr.2) = n := by rw [countTrue_rotWord, hct_d']
      have hcf_w : countFalse (rotWord d' dr.2) = n + 1 := by rw [countFalse_rotWord, hcf_d']
      let A := (List.ofFn d').take dr.2.val
      let B := (List.ofFn d').drop dr.2.val
      have hAB : A ++ B = List.ofFn d' := List.take_append_drop dr.2.val (List.ofFn d')
      have hw_eq : List.ofFn (rotWord d' dr.2) = B ++ A := list_ofFn_rotWord d' dr.2
      have hfix0 : runState 0 (List.ofFn d') = 0 := by
        rw [hd'_list]
        exact (dyck_snoc_unique_fixed n dr.1.1 dr.1.2.1 dr.1.2.2.1 0).mpr rfl
      have hfix : runState (runState 0 A) (B ++ A) = runState 0 A := by
        calc
          runState (runState 0 A) (B ++ A) = runState (runState (runState 0 A) B) A :=
            runState_append _ _ _
          _ = runState (runState 0 (A ++ B)) A := by rw [runState_append]
          _ = runState 0 A := by rw [hAB, hfix0]
      have hmatch : runMatches (runState 0 A) (B ++ A) = k := by
        rw [runMatches_append, ← runState_append, hAB, hfix0, add_comm,
          ← runMatches_append, hAB, runMatches_zero_eq_occurrences, hd'_list,
          occurrences_append_singleton]
        simp [dr.1.2.2.2]
      exact ⟨hct_w, hcf_w, by rw [hw_eq]; exact hfix, by rw [hw_eq]; exact hmatch⟩
    · intro x y hxy
      have hw_eq : rotWord (snocFalse x.1.1) x.2 = rotWord (snocFalse y.1.1) y.2 :=
        congr_arg (fun p => p.1.2) hxy
      have hct_y : countTrue (rotWord (snocFalse y.1.1) y.2) = n := by
        have hh : height (List.ofFn (snocFalse y.1.1)) = -1 := by
          rw [snocFalse, list_ofFn_snoc, height_append, y.1.2.1]
          have hfalse : height [false] = -1 := rfl
          rw [hfalse]; ring
        have hh2 := height_ofFn_counts (snocFalse y.1.1)
        have hcard := countTrue_add_countFalse (snocFalse y.1.1)
        rw [countTrue_rotWord]; omega
      have hcf_y : countFalse (rotWord (snocFalse y.1.1) y.2) = n + 1 := by
        have hcard := countTrue_add_countFalse (rotWord (snocFalse y.1.1) y.2)
        omega
      obtain ⟨_, _, huniq⟩ := exists_unique_dyck_of_word n (rotWord (snocFalse y.1.1) y.2) hct_y hcf_y
      have hx := huniq ⟨⟨x.1.1, x.1.2.1, x.1.2.2.1⟩, x.2⟩ hw_eq
      have hy := huniq ⟨⟨y.1.1, y.1.2.1, y.1.2.2.1⟩, y.2⟩ rfl
      have hpair := hx.trans hy.symm
      have h1 : x.1.1 = y.1.1 := congr_arg (fun p => p.1.1) hpair
      have h2 : x.2 = y.2 := (Prod.mk.inj hpair).2
      exact Prod.ext (Subtype.ext h1) h2
    · rintro ⟨⟨s, w⟩, hct, hcf, hfix, hmatch⟩
      obtain ⟨⟨⟨d, hd0, hdnn⟩, r⟩, hrot, _⟩ := exists_unique_dyck_of_word n w hct hcf
      let d' := snocFalse d
      have hd'_list : List.ofFn d' = List.ofFn d ++ [false] := list_ofFn_snoc d false
      let A := (List.ofFn d').take r.val
      let B := (List.ofFn d').drop r.val
      have hAB : A ++ B = List.ofFn d' := List.take_append_drop r.val (List.ofFn d')
      have hw_eq : List.ofFn w = B ++ A := by rw [← hrot]; exact list_ofFn_rotWord d' r
      have hsB_fix : runState (runState s B) (List.ofFn d') = runState s B := by
        calc
          runState (runState s B) (List.ofFn d') = runState (runState s B) (A ++ B) := by rw [hAB]
          _ = runState (runState (runState s B) A) B := runState_append _ _ _
          _ = runState (runState s (B ++ A)) B := by rw [runState_append]
          _ = runState s B := by rw [← hw_eq, hfix]
      have hsB_zero : runState s B = 0 := by
        rw [hd'_list] at hsB_fix
        exact (dyck_snoc_unique_fixed n d hd0 hdnn (runState s B)).mp hsB_fix
      have hs_eq : s = runState 0 A := by
        rw [← hsB_zero, ← runState_append, ← hw_eq, hfix]
      have hocc : occurrences (List.ofFn d) = k := by
        rw [hw_eq, hs_eq, runMatches_append, ← runState_append, hAB] at hmatch
        have hfix0 : runState 0 (List.ofFn d') = 0 := by
          rw [hd'_list]; exact (dyck_snoc_unique_fixed n d hd0 hdnn 0).mpr rfl
        rw [hfix0, add_comm, ← runMatches_append, hAB, runMatches_zero_eq_occurrences, hd'_list,
          occurrences_append_singleton] at hmatch
        simpa using hmatch
      refine ⟨(⟨d, hd0, hdnn, hocc⟩, r), ?_⟩
      exact Subtype.ext (Prod.ext hs_eq.symm hrot)
  rw [hequiv, Fintype.card_prod, Fintype.card_fin]
  have hT : Fintype.card Dset = T n k := rfl
  rw [hT, Nat.cast_mul, mul_comm]

theorem OMA.solution : OMA.R_oeis_a243366_R2.H1 := by
  intro n k
  let p : R3 := X 0
  let q : R3 := X 1
  let u : R3 := X 2
  let S : R3 := p + q - (1 - u) * ((1 - p - q) * (p ^ 2 * q + p ^ 3 * q ^ 2) + p ^ 4 * q ^ 2)
  let e : Fin 3 →₀ ℕ :=
    (Finsupp.single (0 : Fin 3) n + Finsupp.single 1 n + Finsupp.single 2 k) + Finsupp.single 1 1
  have he_sum : e 0 + e 1 = 2 * n + 1 := by simp [e]; omega
  rw [← coeff_gradePoly_coeff _ e, he_sum]
  have hgrade_sum : gradePoly (∑ j ∈ Finset.range (2 * n + 1), C ((j + 1 : ℝ)⁻¹) * S ^ (j + 1)) =
      ∑ j ∈ Finset.range (2 * n + 1), Polynomial.C (C ((j + 1 : ℝ)⁻¹)) * (gradePoly S) ^ (j + 1) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [map_mul, gradePoly_C, map_pow])
  rw [hgrade_sum]
  have hSt0 : (gradePoly S).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [S, p, q, u]
    simp [gradePoly_X0, gradePoly_X1, gradePoly_X2]
  rw [jacobi_log_det_coeff autMat (gradePoly S) det_one_sub_X_autMat hSt0 (2 * n + 1) (by omega)]
  rw [coeff_C_mul, trace_autMat_coeff]
  have hne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
