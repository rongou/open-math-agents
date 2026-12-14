import OMAStatements.S_oeis_a353195

/-!
# Proof of OEIS A353195: open mirror map of P2 and Mikhalkin-Siegel recursion

Let `q42 := exp(F(z))` and `U := q42(z(Q)) = M(Q)^3`, where `M(Q) := E3(z(Q))` and
`Qz = X * q42` satisfies `subst zQ Qz = X`.

1. Using `derivative (subst f exp) = subst f exp * derivative f`, we verify
   `q42 * exp(-F) = 1`, `E3^3 = q42`, and `subst Qz zQ = X`, hence `subst Qz (U^n) = q42^n`.
2. Truncating `U^n` at degree `n`, substituting `Qz`, differentiating, and multiplying by
   `q42^(-n)` proves formal Lagrange inversion `[Q^n] (U^n) = n * [z^n] F = (-1)^n (3n)! / (n!)^3`:
   all terms `1 ≤ m < n` vanish via the identity
   `coeff n (X * derivative P - C n * P) = 0` applied to `P = X^m * q42^(-(n - m))`.
3. Setting `a(m) := (-1)^m [Q^m] M(Q)` and `A(Q) := ∑_{m ≥ 1} a(m) Q^m = M(-Q) - 1`,
   expanding `(1 + A)^(3n)` by the binomial theorem and identifying `[Q^n] (A^k)` as the
   sum over compositions of `n` of length `k` yields the exact Mikhalkin-Siegel identity
   `∑_{c : Composition n} (∏_{m ∈ c.blocks} a(m)) / (c.length! * (3n - c.length)!) = 1 / (n!)^3`.
4. Splitting off the unique length-1 composition `[n]` and inducting on `n ≥ 1` gives
   `a(n) = (3n - 1) * b(n)`.
-/

namespace OMA.OeisA353195Proof

open OMA.S_oeis_a353195 PowerSeries

/-! ### Section 1: Power series truncation, constant-term, and derivative helpers -/

private lemma q11 {f : PowerSeries ℚ} (h : derivative ℚ f = 0) :
    f = C (constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hn := congrArg (coeff n) h
    rw [coeff_derivative, map_zero] at hn
    have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h0 : coeff (n + 1) f = 0 := (mul_eq_zero.mp hn).resolve_right hpos
    rw [h0, coeff_C, if_neg (Nat.succ_ne_zero n)]

private lemma q1 (f : PowerSeries ℚ) (N : ℕ) :
    ∃ R : PowerSeries ℚ,
      f = (∑ d ∈ Finset.range N, C (coeff d f) * X ^ d) + X ^ N * R := by
  refine ⟨PowerSeries.mk (fun k => coeff (k + N) f), ?_⟩
  ext m
  rw [map_add, map_sum, coeff_X_pow_mul']
  by_cases hm : m < N
  · rw [if_neg (not_le.mpr hm), add_zero]
    rw [Finset.sum_eq_single m]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro d _ hdm
      rw [coeff_C_mul_X_pow, if_neg (Ne.symm hdm)]
    · intro hm_not
      exact (hm_not (Finset.mem_range.mpr hm)).elim
  · push Not at hm
    rw [if_pos hm, coeff_mk, Nat.sub_add_cancel hm]
    have hzero : ∑ d ∈ Finset.range N, coeff m (C (coeff d f) * X ^ d) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    rw [hzero, zero_add]

private lemma q8 {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    ∃ g : PowerSeries ℚ, f = X * g := by
  rcases q1 f 1 with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  simpa [Finset.range_one, hf] using hR

private lemma q5 {f : PowerSeries ℚ}
    (hf : constantCoeff f = 0) {d m : ℕ} (hmd : m < d) :
    coeff m (f ^ d) = 0 := by
  rcases q8 hf with ⟨g, rfl⟩
  rw [mul_pow, coeff_X_pow_mul', if_neg (not_le.mpr hmd)]

private lemma q19 {f₁ f₂ g₁ g₂ : PowerSeries ℚ} {N : ℕ}
    (hf : ∀ j ≤ N, coeff j f₁ = coeff j f₂) (hg : ∀ j ≤ N, coeff j g₁ = coeff j g₂)
    {m : ℕ} (hm : m ≤ N) :
    coeff m (f₁ * g₁) = coeff m (f₂ * g₂) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma q18 {u v : PowerSeries ℚ} {N : ℕ}
    (huv : ∀ j ≤ N, coeff j u = coeff j v) (d : ℕ) :
    ∀ m ≤ N, coeff m (u ^ d) = coeff m (v ^ d) := by
  induction d with
  | zero => intro m _; simp
  | succ d ih =>
    intro m hm
    rw [pow_succ, pow_succ]
    exact q19 ih huv hm

private lemma q13 (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = f * derivative ℚ g + derivative ℚ f * g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]

private lemma q26 (c : ℚ) (f : PowerSeries ℚ) :
    derivative ℚ (C c * f) = C c * derivative ℚ f := by
  rw [q13, derivative_C, zero_mul, add_zero]

private lemma q3 {u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (f : PowerSeries ℚ) :
    constantCoeff (subst u f) = constantCoeff f := by
  have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  rcases q1 f 1 with ⟨R, hR⟩
  have h1 : subst u f = C (constantCoeff f) + u * subst u R := by
    conv_lhs => rw [hR]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
      subst_add hsu, subst_C, subst_mul hsu, subst_X hsu, coeff_zero_eq_constantCoeff]
    rfl
  rw [h1, map_add, map_mul, constantCoeff_C, hu, zero_mul, add_zero]

private lemma q9 {w : PowerSeries ℚ} (hsw : HasSubst w) (N : ℕ) (c : ℕ → ℚ) :
    subst w (∑ d ∈ Finset.range N, C (c d) * X ^ d) = ∑ d ∈ Finset.range N, C (c d) * w ^ d := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero]
    rw [← map_zero (C : ℚ →+* PowerSeries ℚ), subst_C]
    rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, subst_add hsw, ih, subst_mul hsw,
      subst_C, subst_pow hsw, subst_X hsw]
    rfl

private lemma q30 (f : PowerSeries ℚ) : subst (X : PowerSeries ℚ) f = f := by
  have hsX : HasSubst (X : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' constantCoeff_X
  ext n
  rcases q1 f (n + 1) with ⟨R, hR⟩
  have h1 : subst (X : PowerSeries ℚ) f =
      (∑ d ∈ Finset.range (n + 1), C (coeff d f) * X ^ d) + X ^ (n + 1) * subst X R := by
    conv_lhs => rw [hR]
    rw [subst_add hsX, q9 hsX, subst_mul hsX, subst_pow hsX, subst_X hsX]
  rw [h1]
  conv_rhs => rw [hR]
  rw [map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', if_neg (by omega), if_neg (by omega)]

private lemma q17 {u v : PowerSeries ℚ}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    {N : ℕ} (huv : ∀ j ≤ N, coeff j u = coeff j v) (f : PowerSeries ℚ)
    {m : ℕ} (hm : m ≤ N) :
    coeff m (subst u f) = coeff m (subst v f) := by
  have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have hsv : HasSubst v := HasSubst.of_constantCoeff_zero' hv
  rcases q1 f (m + 1) with ⟨R, hR⟩
  have hsub : ∀ {w : PowerSeries ℚ} (hw : constantCoeff w = 0) (hsw : HasSubst w),
      coeff m (subst w f) = ∑ d ∈ Finset.range (m + 1), coeff d f * coeff m (w ^ d) := by
    intro w hw hsw
    have h1 : subst w f =
        (∑ d ∈ Finset.range (m + 1), C (coeff d f) * w ^ d) + w ^ (m + 1) * subst w R := by
      conv_lhs => rw [hR]
      rw [subst_add hsw, q9 hsw, subst_mul hsw, subst_pow hsw, subst_X hsw]
    rw [h1, map_add, map_sum]
    have hrem : coeff m (w ^ (m + 1) * subst w R) = 0 := by
      rcases q8 hw with ⟨g, rfl⟩
      rw [mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
    rw [hrem, add_zero]
    refine Finset.sum_congr rfl fun d _ => by rw [coeff_C_mul]
  rw [hsub hu hsu, hsub hv hsv]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [q18 huv d m hm]

private lemma q4 (f : PowerSeries ℚ) (n : ℕ) :
    derivative ℚ (f ^ n) = C (n : ℚ) * f ^ (n - 1) * derivative ℚ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, q13, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : f ^ m * f = f ^ (m + 1) := (pow_succ f m).symm
      calc
        f ^ (m + 1) * derivative ℚ f +
            C ((m : ℚ) + 1) * f ^ m * derivative ℚ f * f
            = f ^ (m + 1) * derivative ℚ f +
                C ((m : ℚ) + 1) * (f ^ m * f) * derivative ℚ f := by ring
        _ = f ^ (m + 1) * derivative ℚ f +
              C ((m : ℚ) + 1) * f ^ (m + 1) * derivative ℚ f := by rw [hpow]
        _ = C ((m : ℚ) + 1 + 1) * f ^ (m + 1) * derivative ℚ f := by
              simp only [map_add, map_one]; ring

private lemma q24 (P : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ P - C (n : ℚ) * P) = 0 := by
  rw [map_sub, coeff_C_mul]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-! ### Section 2: Identities for F, q42, E3, Qz, and zQ -/

private noncomputable def q42 : PowerSeries ℚ := subst F (exp ℚ)
private noncomputable def q2 : PowerSeries ℚ := subst (-F) (exp ℚ)

private lemma q6 : constantCoeff F = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [F]

private lemma q38 : HasSubst F := HasSubst.of_constantCoeff_zero' q6

private lemma q33 : HasSubst (-F) :=
  HasSubst.of_constantCoeff_zero' (by simp [q6])

private lemma q31 : HasSubst (C (1 / 3 : ℚ) * F) :=
  HasSubst.of_constantCoeff_zero' (by simp [q6])

private lemma q23 : constantCoeff q42 = 1 := by
  rw [q42, q3 q6, constantCoeff_exp]

private lemma q16 : constantCoeff q2 = 1 := by
  rw [q2, q3 (by simp [q6]), constantCoeff_exp]

private lemma q20 : constantCoeff E3 = 1 := by
  rw [E3, q3 (by simp [q6]), constantCoeff_exp]

private lemma q14 : constantCoeff Qz = 0 := by
  simp [Qz]

private lemma q7 : HasSubst Qz := HasSubst.of_constantCoeff_zero' q14

private lemma q34 : derivative ℚ q42 = q42 * derivative ℚ F := by
  rw [q42, derivative_subst q38, derivative_exp]

private lemma q29 : derivative ℚ q2 = -(q2 * derivative ℚ F) := by
  rw [q2, derivative_subst q33, derivative_exp, map_neg]
  ring

private lemma q39 : derivative ℚ E3 = C (1 / 3 : ℚ) * E3 * derivative ℚ F := by
  rw [E3, derivative_subst q31, derivative_exp, q26]
  ring

private lemma q22 : q42 * q2 = 1 := by
  have hd : derivative ℚ (q42 * q2) = 0 := by
    rw [q13, q34, q29]
    ring
  have hC := q11 hd
  rw [map_mul, q23, q16, mul_one, map_one] at hC
  exact hC

private lemma q41 : E3 ^ 3 = q42 := by
  have hd : derivative ℚ (E3 ^ 3 * q2) = 0 := by
    rw [q13, q4, q39, q29]
    have h3 : (C (3 : ℚ) : PowerSeries ℚ) * C (1 / 3 : ℚ) = 1 := by
      rw [← map_mul]; norm_num
    calc
      E3 ^ 3 * -(q2 * derivative ℚ F) +
          C (3 : ℚ) * E3 ^ 2 * (C (1 / 3 : ℚ) * E3 * derivative ℚ F) * q2
          = -E3 ^ 3 * q2 * derivative ℚ F +
              (C (3 : ℚ) * C (1 / 3 : ℚ)) * (E3 ^ 2 * E3) * q2 * derivative ℚ F := by ring
      _ = -E3 ^ 3 * q2 * derivative ℚ F + 1 * E3 ^ 3 * q2 * derivative ℚ F := by
            rw [h3, show E3 ^ 2 * E3 = E3 ^ 3 by ring]
      _ = 0 := by ring
  have hC := q11 hd
  rw [map_mul, map_pow, q20, q16, one_pow, mul_one, map_one] at hC
  calc
    E3 ^ 3 = (E3 ^ 3 * q2) * q42 := by rw [mul_assoc, mul_comm q2 q42, q22, mul_one]
    _ = 1 * q42 := by rw [hC]
    _ = q42 := one_mul q42

private lemma q37 : derivative ℚ Qz = q42 * (1 + X * derivative ℚ F) := by
  change derivative ℚ (X * q42) = q42 * (1 + X * derivative ℚ F)
  rw [q13, derivative_X, q34]
  ring

private lemma q28 {u v : PowerSeries ℚ}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (heq : subst u Qz = subst v Qz) : u = v := by
  have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have hsv : HasSubst v := HasSubst.of_constantCoeff_zero' hv
  have hQz_form : ∃ T : PowerSeries ℚ, Qz = X + X ^ 2 * T := by
    rcases q1 Qz 2 with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    have hc0 : coeff 0 Qz = 0 := by rw [coeff_zero_eq_constantCoeff, q14]
    have hc1 : coeff 1 Qz = 1 := by
      change coeff 1 (X * q42) = 1
      rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, q23]
    simpa [Finset.sum_range_succ, hc0, hc1] using hT
  rcases hQz_form with ⟨T, hT⟩
  have hsub_form : ∀ {w : PowerSeries ℚ} (hsw : HasSubst w),
      subst w Qz = w + w ^ 2 * subst w T := fun hsw => by
    conv_lhs => rw [hT]
    rw [subst_add hsw, subst_X hsw, subst_mul hsw, subst_pow hsw, subst_X hsw]
  have hcoeff : ∀ k : ℕ, coeff k u = coeff k v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [coeff_zero_eq_constantCoeff, hu, hv]
      | succ m =>
        have hstep := congrArg (coeff (m + 1)) heq
        rw [hsub_form hsu, hsub_form hsv, map_add, map_add] at hstep
        have hsq : ∀ j ≤ m + 1, coeff j (u ^ 2) = coeff j (v ^ 2) := by
          intro j hj
          rw [sq, sq, coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases eq_or_ne p.1 0 with hp1 | hp1
          · simp [hp1, coeff_zero_eq_constantCoeff, hu, hv]
          · rcases eq_or_ne p.2 0 with hp2 | hp2
            · simp [hp2, coeff_zero_eq_constantCoeff, hu, hv]
            · rw [ih p.1 (by omega), ih p.2 (by omega)]
        have hrem : coeff (m + 1) (u ^ 2 * subst u T) = coeff (m + 1) (v ^ 2 * subst v T) := by
          rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          by_cases hp1 : p.1 < 2
          · rw [q5 hu hp1,
              q5 hv hp1, zero_mul, zero_mul]
          · rw [hsq p.1 (by omega),
              q17 hu hv (fun j hj => ih j (by omega)) T (by omega : p.2 ≤ m)]
        linarith
  ext k
  exact hcoeff k

private lemma q36 {zQ : PowerSeries ℚ} (hz0 : constantCoeff zQ = 0)
    (hzQ : subst zQ Qz = X) :
    subst Qz zQ = X := by
  have hsz : HasSubst zQ := HasSubst.of_constantCoeff_zero' hz0
  apply q28 (q3 q14 zQ ▸ hz0)
    constantCoeff_X
  have hcomp := congrFun (subst_comp_subst (R := ℚ) (S := ℚ) (T := ℚ) hsz q7) Qz
  dsimp only [Function.comp_apply] at hcomp
  rw [← hcomp, hzQ, subst_X q7, q30]

/-! ### Section 3: Formal Lagrange inversion for [Q^n] (U^n) -/

private lemma q25 {zQ : PowerSeries ℚ} (hz0 : constantCoeff zQ = 0)
    (hzQ : subst zQ Qz = X) {n : ℕ} (hn : 1 ≤ n) :
    coeff n ((subst zQ q42) ^ n) = (n : ℚ) * coeff n F := by
  have hsz : HasSubst zQ := HasSubst.of_constantCoeff_zero' hz0
  let U : PowerSeries ℚ := subst zQ q42
  have hQz_U : subst Qz (U ^ n) = q42 ^ n := by
    rw [subst_pow q7]
    congr 1
    dsimp only [U]
    have hcomp := congrFun (subst_comp_subst (R := ℚ) (S := ℚ) (T := ℚ) hsz q7) q42
    dsimp only [Function.comp_apply] at hcomp
    rw [hcomp, q36 hz0 hzQ, q30]
  rcases q1 (U ^ n) (n + 1) with ⟨R, hR⟩
  have hH_eq :
      q42 ^ n =
        (∑ m ∈ Finset.range (n + 1), C (coeff m (U ^ n)) * Qz ^ m) +
          Qz ^ (n + 1) * subst Qz R := by
    rw [← hQz_U]
    conv_lhs => rw [hR]
    rw [subst_add q7, q9 q7, subst_mul q7,
      subst_pow q7, subst_X q7]
  have hderiv_eq := congrArg (fun f => derivative ℚ f * q2 ^ n) hH_eq
  have hLHS_deriv : derivative ℚ (q42 ^ n) * q2 ^ n = C (n : ℚ) * derivative ℚ F := by
    rw [q4, q34]
    have hHinv_pow : q42 ^ n * q2 ^ n = 1 := by rw [← mul_pow, q22, one_pow]
    have hHn : q42 ^ (n - 1) * q42 = q42 ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    calc
      C (n : ℚ) * q42 ^ (n - 1) * (q42 * derivative ℚ F) * q2 ^ n
          = C (n : ℚ) * ((q42 ^ (n - 1) * q42) * q2 ^ n) * derivative ℚ F := by ring
      _ = C (n : ℚ) * (q42 ^ n * q2 ^ n) * derivative ℚ F := by rw [hHn]
      _ = C (n : ℚ) * derivative ℚ F := by rw [hHinv_pow, mul_one]
  have hLHS_coeff : coeff (n - 1) (derivative ℚ (q42 ^ n) * q2 ^ n) =
      (n : ℚ) * ((n : ℚ) * coeff n F) := by
    rw [hLHS_deriv, coeff_C_mul, coeff_derivative, show n - 1 + 1 = n by omega]
    have hn1 : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [hn1, mul_comm (coeff n F)]
  have hrem_coeff : coeff (n - 1) (derivative ℚ (Qz ^ (n + 1) * subst Qz R) * q2 ^ n) = 0 := by
    rw [q13, q4]
    simp only [Nat.add_sub_cancel]
    have hfac :
        (Qz ^ (n + 1) * derivative ℚ (subst Qz R) +
            C ((n + 1 : ℕ) : ℚ) * Qz ^ n * derivative ℚ Qz * subst Qz R) * q2 ^ n =
          X ^ n * (q42 ^ n * (Qz * derivative ℚ (subst Qz R) +
            C ((n + 1 : ℕ) : ℚ) * derivative ℚ Qz * subst Qz R) * q2 ^ n) := by
      have hQpow : Qz ^ n = X ^ n * q42 ^ n := mul_pow X q42 n
      have hQpow1 : Qz ^ (n + 1) = X ^ n * q42 ^ n * Qz := by rw [pow_succ, hQpow]
      rw [hQpow1, hQpow]
      ring
    rw [hfac, coeff_X_pow_mul', if_neg (by omega)]
  have hterm_lt : ∀ m : ℕ, 1 ≤ m → m < n →
      coeff (n - 1) (derivative ℚ (C (coeff m (U ^ n)) * Qz ^ m) * q2 ^ n) = 0 := by
    intro m hm1 hmn
    rw [q26, q4]
    have hkey : coeff (n - 1) (Qz ^ (m - 1) * derivative ℚ Qz * q2 ^ n) = 0 := by
      let P : PowerSeries ℚ := X ^ m * q2 ^ (n - m)
      have hP0 := q24 P n
      have hdP : derivative ℚ (q2 ^ (n - m)) =
          -(C ((n - m : ℕ) : ℚ) * q2 ^ (n - m) * derivative ℚ F) := by
        rw [q4, q29]
        have hpow : q2 ^ (n - m - 1) * q2 = q2 ^ (n - m) := by
          conv_rhs => rw [show n - m = (n - m - 1) + 1 by omega, pow_succ]
        calc
          C ((n - m : ℕ) : ℚ) * q2 ^ (n - m - 1) * -(q2 * derivative ℚ F)
              = -(C ((n - m : ℕ) : ℚ) * (q2 ^ (n - m - 1) * q2) * derivative ℚ F) := by ring
          _ = -(C ((n - m : ℕ) : ℚ) * q2 ^ (n - m) * derivative ℚ F) := by rw [hpow]
      have hXP :
          X * derivative ℚ P - C (n : ℚ) * P =
            -(C ((n - m : ℕ) : ℚ) * (X * (Qz ^ (m - 1) * derivative ℚ Qz * q2 ^ n))) := by
        dsimp [P]
        rw [q13, hdP, q4, derivative_X, mul_one, q37]
        have hXm : (X : PowerSeries ℚ) * X ^ (m - 1) = X ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        have hQm : X * Qz ^ (m - 1) * q42 = X ^ m * q42 ^ m := by
          have h1 : Qz ^ (m - 1) = X ^ (m - 1) * q42 ^ (m - 1) := mul_pow X q42 (m - 1)
          have hHm : q42 ^ (m - 1) * q42 = q42 ^ m := by
            conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          rw [h1]
          calc
            X * (X ^ (m - 1) * q42 ^ (m - 1)) * q42 = (X * X ^ (m - 1)) * (q42 ^ (m - 1) * q42) := by ring
            _ = X ^ m * q42 ^ m := by rw [hXm, hHm]
        have hHHinv : q42 ^ m * q2 ^ n = q2 ^ (n - m) := by
          have hn_split : q2 ^ n = q2 ^ m * q2 ^ (n - m) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmn)]
          rw [hn_split, ← mul_assoc, ← mul_pow, q22, one_pow, one_mul]
        have hCsub : (C (m : ℚ) : PowerSeries ℚ) - C (n : ℚ) = -C ((n - m : ℕ) : ℚ) := by
          rw [← map_sub, ← map_neg]
          congr 1
          rw [Nat.cast_sub (le_of_lt hmn)]
          ring
        calc
          X * (X ^ m * -(C ((n - m : ℕ) : ℚ) * q2 ^ (n - m) * derivative ℚ F) +
              C (m : ℚ) * X ^ (m - 1) * q2 ^ (n - m)) - C (n : ℚ) * (X ^ m * q2 ^ (n - m))
              = (C (m : ℚ) - C (n : ℚ)) * (X ^ m * q2 ^ (n - m)) -
                  C ((n - m : ℕ) : ℚ) * (X ^ m * q2 ^ (n - m) * (X * derivative ℚ F)) := by
                have h1 : X * (C (m : ℚ) * X ^ (m - 1) * q2 ^ (n - m)) =
                    C (m : ℚ) * (X * X ^ (m - 1)) * q2 ^ (n - m) := by ring
                rw [mul_add, h1, hXm]
                ring
          _ = -(C ((n - m : ℕ) : ℚ) * (X ^ m * q2 ^ (n - m) * (1 + X * derivative ℚ F))) := by
                rw [hCsub]; ring
          _ = -(C ((n - m : ℕ) : ℚ) * (X ^ m * (q42 ^ m * q2 ^ n) * (1 + X * derivative ℚ F))) := by
                rw [hHHinv]
          _ = -(C ((n - m : ℕ) : ℚ) * (X * (Qz ^ (m - 1) * (q42 * (1 + X * derivative ℚ F)) *
                q2 ^ n))) := by
                have : X * (Qz ^ (m - 1) * (q42 * (1 + X * derivative ℚ F)) * q2 ^ n) =
                    (X * Qz ^ (m - 1) * q42) * q2 ^ n * (1 + X * derivative ℚ F) := by ring
                rw [this, hQm]
                ring
      rw [hXP, map_neg, coeff_C_mul] at hP0
      have hXcoeff : coeff n (X * (Qz ^ (m - 1) * derivative ℚ Qz * q2 ^ n)) =
          coeff (n - 1) (Qz ^ (m - 1) * derivative ℚ Qz * q2 ^ n) := by
        have h := coeff_succ_X_mul (n - 1) (Qz ^ (m - 1) * derivative ℚ Qz * q2 ^ n)
        rwa [show n - 1 + 1 = n by omega] at h
      rw [hXcoeff] at hP0
      have hnm_ne : ((n - m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - m ≠ 0)
      have hmul0 := neg_eq_zero.mp hP0
      exact (mul_eq_zero.mp hmul0).resolve_left hnm_ne
    have hrearr :
        C (coeff m (U ^ n)) * (C (m : ℚ) * Qz ^ (m - 1) * derivative ℚ Qz) * q2 ^ n =
          C (coeff m (U ^ n) * (m : ℚ)) * (Qz ^ (m - 1) * derivative ℚ Qz * q2 ^ n) := by
      rw [map_mul]; ring
    rw [hrearr, coeff_C_mul, hkey, mul_zero]
  have hterm_n :
      coeff (n - 1) (derivative ℚ (C (coeff n (U ^ n)) * Qz ^ n) * q2 ^ n) =
        (n : ℚ) * coeff n (U ^ n) := by
    rw [q26, q4, q37]
    have hQpow : Qz ^ (n - 1) = X ^ (n - 1) * q42 ^ (n - 1) := mul_pow X q42 (n - 1)
    have hHn : q42 ^ (n - 1) * q42 = q42 ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hHinv_pow : q42 ^ n * q2 ^ n = 1 := by rw [← mul_pow, q22, one_pow]
    have hsimp :
        C (coeff n (U ^ n)) * (C (n : ℚ) * Qz ^ (n - 1) * (q42 * (1 + X * derivative ℚ F))) * q2 ^ n =
          C ((n : ℚ) * coeff n (U ^ n)) * (X ^ (n - 1) * (1 + X * derivative ℚ F)) := by
      rw [hQpow, map_mul]
      calc
        C (coeff n (U ^ n)) *
            (C (n : ℚ) * (X ^ (n - 1) * q42 ^ (n - 1)) * (q42 * (1 + X * derivative ℚ F))) * q2 ^ n
            = C (n : ℚ) * C (coeff n (U ^ n)) *
                (X ^ (n - 1) * ((q42 ^ (n - 1) * q42) * q2 ^ n) * (1 + X * derivative ℚ F)) := by ring
        _ = C (n : ℚ) * C (coeff n (U ^ n)) * (X ^ (n - 1) * (1 + X * derivative ℚ F)) := by
              rw [hHn, hHinv_pow, mul_one]
    rw [hsimp, coeff_C_mul, coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
      coeff_zero_eq_constantCoeff, map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero,
      mul_one]
  have hRHS_coeff :
      coeff (n - 1) (derivative ℚ ((∑ m ∈ Finset.range (n + 1), C (coeff m (U ^ n)) * Qz ^ m) +
          Qz ^ (n + 1) * subst Qz R) * q2 ^ n) =
        (n : ℚ) * coeff n (U ^ n) := by
    rw [map_add, add_mul, map_add, hrem_coeff, add_zero, map_sum, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single n]
    · exact hterm_n
    · intro m hm hmn
      rw [Finset.mem_range] at hm
      cases m with
      | zero => simp
      | succ k => exact hterm_lt (k + 1) (by omega) (by omega)
    · intro hn_not
      exact (hn_not (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  have hmain := congrArg (coeff (n - 1)) hderiv_eq
  rw [hLHS_coeff, hRHS_coeff] at hmain
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact mul_left_cancel₀ hn_ne hmain.symm

/-! ### Section 4: Compositions, sign twist, and Mikhalkin-Siegel recursion -/

private lemma q27 {f g : PowerSeries ℚ}
    (h : ∀ m, coeff m g = (-1) ^ m * coeff m f) (k : ℕ) :
    ∀ m, coeff m (g ^ k) = (-1) ^ m * coeff m (f ^ k) := by
  induction k with
  | zero =>
    intro m
    cases m with
    | zero => simp
    | succ m => simp
  | succ k ih =>
    intro m
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih p.1, h p.2, ← hp, pow_add]
    ring

private lemma q15 (a : ℕ → ℚ) :
    ∀ (k n : ℕ),
      coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else a m) ^ k) =
        ∑ c : Composition n, if c.length = k then (c.blocks.map a).prod else 0 := by
  let A : PowerSeries ℚ := PowerSeries.mk fun m => if m = 0 then 0 else a m
  intro k
  induction k with
  | zero =>
    intro n
    cases n with
    | zero =>
      have huniq : (Finset.univ : Finset (Composition 0)) =
          {⟨[], fun h => (List.not_mem_nil h).elim, rfl⟩} := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext1
        cases hb : c.blocks with
        | nil => rfl
        | cons x xs =>
          have hpos : 0 < x := c.blocks_pos (hb ▸ List.mem_cons_self)
          have hsum := c.blocks_sum
          rw [hb, List.sum_cons] at hsum
          omega
      rw [pow_zero, coeff_one, if_pos rfl, huniq, Finset.sum_singleton]
      simp [Composition.length]
    | succ n =>
      rw [pow_zero, coeff_one, if_neg (Nat.succ_ne_zero n)]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : c.length ≠ 0 := by
        intro h0
        have hnil : c.blocks = [] := List.eq_nil_of_length_eq_zero h0
        have hsum := c.blocks_sum
        rw [hnil, List.sum_nil] at hsum
        omega
      rw [if_neg hne]
  | succ k ih =>
    intro n
    rw [pow_succ', coeff_mul]
    have hsplit :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 A * coeff p.2 (A ^ k) =
          ∑ r ∈ Finset.Icc 1 n,
            ∑ c' ∈ (Finset.univ : Finset (Composition (n - r))).filter (fun c' => c'.length = k),
              a r * (c'.blocks.map a).prod := by
      have h1 :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 A * coeff p.2 (A ^ k) =
            ∑ r ∈ Finset.Icc 1 n, a r * coeff (n - r) (A ^ k) := by
        rw [← Finset.sum_filter_of_ne (p := fun p => p.1 ≠ 0)]
        · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
            exact Prod.ext heq (by omega)
          · intro r hr
            rw [Finset.mem_Icc] at hr
            refine ⟨(r, n - r), Finset.mem_filter.mpr
              ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), by omega⟩, rfl⟩
          · intro p hp
            rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
            have h2 : p.2 = n - p.1 := by omega
            rw [h2]
            simp [A, hp.2]
        · intro p _ hne hp0
          apply hne
          simp [A, hp0]
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ih (n - r), ← Finset.sum_filter, Finset.mul_sum]
    rw [hsplit, ← Finset.sum_filter]
    symm
    have hsigma :
        (∑ r ∈ Finset.Icc 1 n,
          ∑ c' ∈ (Finset.univ : Finset (Composition (n - r))).filter (fun c' => c'.length = k),
            a r * (c'.blocks.map a).prod) =
        ∑ p ∈ (Finset.Icc 1 n).sigma (fun r =>
          (Finset.univ : Finset (Composition (n - r))).filter (fun c' => c'.length = k)),
            a p.1 * (p.2.blocks.map a).prod :=
      Finset.sum_sigma' _ _ (fun r (c' : Composition (n - r)) =>
        a r * (c'.blocks.map a).prod)
    rw [hsigma]
    refine Finset.sum_bij
      (fun c hc =>
        have hlen : c.length = k + 1 := (Finset.mem_filter.mp hc).2
        have hne : c.blocks ≠ [] := fun h => by
          have : c.length = 0 := by simp [Composition.length, h]
          omega
        let r := c.blocks.head hne
        let tl := c.blocks.tail
        have hr_sum : r + tl.sum = n := by
          have := c.blocks_sum
          rwa [← List.cons_head_tail hne, List.sum_cons] at this
        have htl_pos : ∀ {i}, i ∈ tl → 0 < i := fun hi =>
          c.blocks_pos (List.mem_of_mem_tail hi)
        ⟨r, ⟨tl, htl_pos, by omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      have hne : c.blocks ≠ [] := fun h => by
        have : c.length = 0 := by simp [Composition.length, h]
        omega
      have hr_pos : 0 < c.blocks.head hne := c.blocks_pos (List.head_mem hne)
      have hr_le : c.blocks.head hne ≤ n := by
        have := c.blocks_sum
        rw [← List.cons_head_tail hne, List.sum_cons] at this
        omega
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change c.blocks.tail.length = k
      have : c.blocks.length = k + 1 := hc.2
      rw [List.length_tail, this]
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      have hne₁ : c₁.blocks ≠ [] := fun h => by
        have : c₁.length = 0 := by simp [Composition.length, h]
        have := (Finset.mem_filter.mp hc₁).2
        omega
      have hne₂ : c₂.blocks ≠ [] := fun h => by
        have : c₂.length = 0 := by simp [Composition.length, h]
        have := (Finset.mem_filter.mp hc₂).2
        omega
      have hfst : c₁.blocks.head hne₁ = c₂.blocks.head hne₂ := congrArg Sigma.fst heq
      have hsnd : c₁.blocks.tail = c₂.blocks.tail := by
        have h1 := congrArg (fun p : Σ r : ℕ, Composition (n - r) => p.2.blocks) heq
        exact h1
      ext1
      rw [← List.cons_head_tail hne₁, ← List.cons_head_tail hne₂, hfst, hsnd]
    · rintro ⟨r, c'⟩ hrc
      rw [Finset.mem_sigma] at hrc
      rcases hrc with ⟨hr, hc'⟩
      dsimp only at hr hc'
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_filter] at hc'
      let c : Composition n :=
        { blocks := r :: c'.blocks
          blocks_pos := by
            intro i hi
            rcases List.mem_cons.mp hi with rfl | hi'
            · exact hr.1
            · exact c'.blocks_pos hi'
          blocks_sum := by
            rw [List.sum_cons, c'.blocks_sum]
            omega }
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change (r :: c'.blocks).length = k + 1
        rw [List.length_cons]
        exact congrArg (· + 1) hc'.2
      · refine Sigma.ext rfl ?_
        exact heq_of_eq (by ext1; rfl)
    · intro c hc
      have hne : c.blocks ≠ [] := fun h => by
        have : c.length = 0 := by simp [Composition.length, h]
        have := (Finset.mem_filter.mp hc).2
        omega
      dsimp only
      conv_lhs => rw [← List.cons_head_tail hne, List.map_cons, List.prod_cons]

private lemma q32 (n : ℕ) : (bs n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bs, ih]

private lemma q35 {m n : ℕ} (hmn : m ≤ n) : (bs n).getD m 0 = b m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    rw [bs, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [q32]; omega),
      ← List.getD_eq_getElem?_getD]
    exact ih

private lemma q40 (n : ℕ) : b (n + 1) = step (n + 1) (bs n) := by
  unfold b
  rw [bs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [q32]),
    q32, Nat.sub_self]
  rfl

private lemma q10 {n : ℕ} (c : Composition n) : c.length ≤ n := by
  have h1 : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      rw [List.length_cons, List.sum_cons]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega
  have := h1 c.blocks (fun x hx => c.blocks_pos hx)
  rw [c.blocks_sum] at this
  exact this

private lemma q21 {n : ℕ} (hn : 1 ≤ n) (c : Composition n) : 1 ≤ c.length := by
  by_contra h0
  have hlen : c.blocks.length = 0 := by
    change c.length = 0
    omega
  have hnil : c.blocks = [] := List.eq_nil_of_length_eq_zero hlen
  have hsum := c.blocks_sum
  rw [hnil, List.sum_nil] at hsum
  omega

private lemma q12 {n : ℕ} {c : Composition n}
    (hlen : 2 ≤ c.length) {m : ℕ} (hm : m ∈ c.blocks) : m < n := by
  have hne : c.blocks ≠ [m] := by
    intro heq
    have : c.length = 1 := by simp [Composition.length, heq]
    omega
  rcases List.append_of_mem hm with ⟨l₁, l₂, hl⟩
  have hsum := c.blocks_sum
  rw [hl, List.sum_append, List.sum_cons] at hsum
  have hpos_other : 0 < l₁.sum + l₂.sum := by
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact (hne (by simpa using hl)).elim
      | cons y ys =>
        have hy : 0 < y := c.blocks_pos (by rw [hl]; simp)
        rw [List.sum_nil, zero_add, List.sum_cons]
        omega
    | cons y ys =>
      have hy : 0 < y := c.blocks_pos (by rw [hl]; simp)
      rw [List.sum_cons]
      omega
  omega

end OMA.OeisA353195Proof

open OMA.S_oeis_a353195 OMA.OeisA353195Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a353195.main := by
  intro zQ hz0 hzQ
  let M : PowerSeries ℚ := subst zQ E3
  let a : ℕ → ℚ := fun m => (-1) ^ m * coeff m M
  let A : PowerSeries ℚ := PowerSeries.mk fun m => if m = 0 then 0 else a m
  have hM0 : constantCoeff M = 1 := by
    dsimp only [M]
    rw [q3 hz0, q20]
  have hM3 : M ^ 3 = subst zQ q42 := by
    have hsz : HasSubst zQ := HasSubst.of_constantCoeff_zero' hz0
    rw [← subst_pow hsz, q41]
  -- Core composition identity for a
  have ha_id : ∀ n : ℕ, 1 ≤ n →
      ∑ c : Composition n,
        (c.blocks.map a).prod /
          ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * n - c.length) : ℚ)) =
        1 / (Nat.factorial n : ℚ) ^ 3 := by
    intro n hn
    have h1A_coeff : ∀ m, coeff m (1 + A) = (-1) ^ m * coeff m M := by
      intro m
      cases m with
      | zero => simp [A, coeff_zero_eq_constantCoeff, hM0]
      | succ m => simp [A, a]
    have hpow_eq :
        coeff n ((1 + A) ^ (3 * n)) =
          (Nat.factorial (3 * n) : ℚ) / (Nat.factorial n : ℚ) ^ 3 := by
      rw [q27 h1A_coeff (3 * n) n, pow_mul, hM3,
        q25 hz0 hzQ hn]
      simp only [F, coeff_mk, show n ≠ 0 by omega, ↓reduceIte]
      have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      calc
        (-1 : ℚ) ^ n *
            ((n : ℚ) * ((-1) ^ n * (Nat.factorial (3 * n) : ℚ) /
              ((n : ℚ) * (Nat.factorial n : ℚ) ^ 3)))
            = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) *
                ((n : ℚ) / (n : ℚ)) * ((Nat.factorial (3 * n) : ℚ) / (Nat.factorial n : ℚ) ^ 3) := by
              ring
        _ = (Nat.factorial (3 * n) : ℚ) / (Nat.factorial n : ℚ) ^ 3 := by
              rw [hsign, div_self hn_ne, one_mul, one_mul]
    have hbinom :
        coeff n ((1 + A) ^ (3 * n)) =
          ∑ c : Composition n, (Nat.choose (3 * n) c.length : ℚ) * (c.blocks.map a).prod := by
      rw [add_comm, add_pow, map_sum]
      calc
        ∑ k ∈ Finset.range (3 * n + 1),
            coeff n (A ^ k * 1 ^ (3 * n - k) * (((3 * n).choose k : ℕ) : PowerSeries ℚ))
            = ∑ k ∈ Finset.range (3 * n + 1),
                ((3 * n).choose k : ℚ) *
                  ∑ c : Composition n, if c.length = k then (c.blocks.map a).prod else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [one_pow, mul_one, mul_comm, show (((3 * n).choose k : ℕ) : PowerSeries ℚ) =
                  C (((3 * n).choose k : ℕ) : ℚ) from by simp, coeff_C_mul]
              congr 1
              exact q15 a k n
        _ = ∑ c : Composition n, (Nat.choose (3 * n) c.length : ℚ) * (c.blocks.map a).prod := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              have hle : c.length < 3 * n + 1 := by
                have := q10 c
                omega
              rw [Finset.sum_eq_single c.length]
              · simp
              · intro k _ hkc
                simp [Ne.symm hkc]
              · intro hnot
                exact (hnot (Finset.mem_range.mpr hle)).elim
    have hfact_ne : (Nat.factorial (3 * n) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (3 * n)
    have hdiv := congrArg (· / (Nat.factorial (3 * n) : ℚ)) (hbinom.symm.trans hpow_eq)
    rw [Finset.sum_div] at hdiv
    have hRHS :
        (Nat.factorial (3 * n) : ℚ) / (Nat.factorial n : ℚ) ^ 3 / (Nat.factorial (3 * n) : ℚ) =
          1 / (Nat.factorial n : ℚ) ^ 3 := by
      field_simp [hfact_ne]
    rw [hRHS] at hdiv
    rw [← hdiv]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcle : c.length ≤ 3 * n := le_trans (q10 c) (by omega)
    have hch := Nat.choose_mul_factorial_mul_factorial hcle
    have hchQ : ((3 * n).choose c.length : ℚ) * (Nat.factorial c.length : ℚ) *
        (Nat.factorial (3 * n - c.length) : ℚ) = (Nat.factorial (3 * n) : ℚ) := by
      exact_mod_cast hch
    have hf1 : (Nat.factorial c.length : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf2 : (Nat.factorial (3 * n - c.length) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hfact_ne, hf1, hf2]
    linear_combination (c.blocks.map a).prod * hchQ.symm
  -- Strong induction on n ≥ 1
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let c1 : Composition n :=
      { blocks := [n]
        blocks_pos := fun {i} hi => by
          rw [List.mem_singleton.mp hi]
          omega
        blocks_sum := by simp }
    have hc1_len : c1.length = 1 := rfl
    have hsplit_c :
        ∑ c : Composition n,
          (c.blocks.map a).prod /
            ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * n - c.length) : ℚ)) =
          a n / (Nat.factorial (3 * n - 1) : ℚ) +
            ∑ c : Composition n, if 2 ≤ c.length then
              (c.blocks.map a).prod /
                ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * n - c.length) : ℚ))
            else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1)]
      congr 1
      · simp [c1, hc1_len]
      · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c1)]
        have hc1_zero : (if 2 ≤ c1.length then
            (c1.blocks.map a).prod /
              ((Nat.factorial c1.length : ℚ) * (Nat.factorial (3 * n - c1.length) : ℚ))
          else 0) = 0 := by simp [hc1_len]
        rw [hc1_zero, add_zero]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hne : c ≠ c1 := (Finset.mem_erase.mp hc).1
        have hlen_ge2 : 2 ≤ c.length := by
          have hpos := q21 hn c
          by_contra hlt
          have hlen1 : c.blocks.length = 1 := by
            change c.length = 1
            omega
          rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
          have hsum := c.blocks_sum
          rw [hx, List.sum_singleton] at hsum
          apply hne
          ext1
          rw [hx, hsum]
        rw [if_pos hlen_ge2]
    have hid := ha_id n hn
    rw [hsplit_c] at hid
    by_cases hn1 : n = 1
    · subst hn1
      have hzero :
          (∑ c : Composition 1, if 2 ≤ c.length then
            (c.blocks.map a).prod /
              ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * 1 - c.length) : ℚ))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have hle := q10 c
        rw [if_neg (by omega)]
      rw [hzero, add_zero] at hid
      have hb1 : b 1 = 1 := by simp [q40 0, step]
      rw [hb1]
      norm_num [Nat.factorial] at hid ⊢
      linarith
    · have hn2 : 2 ≤ n := by omega
      have hb_eq : b n = step n (bs (n - 1)) := by
        have := q40 (n - 1)
        rwa [show n - 1 + 1 = n by omega] at this
      rw [hb_eq, step, if_neg hn1]
      have hsum_match :
          ∑ c : Composition n, (if 2 ≤ c.length then
            (c.blocks.map a).prod /
              ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * n - c.length) : ℚ))
          else 0) =
          ∑ c : Composition n, (if 2 ≤ c.length then
            (c.blocks.map fun m => ((3 * m - 1 : ℕ) : ℚ) * (bs (n - 1)).getD m 0).prod /
              ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * n - c.length) : ℚ))
          else 0) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with hlen
        · congr 1
          congr 1
          refine List.map_congr_left fun m hm => ?_
          have hm_pos : 1 ≤ m := c.blocks_pos hm
          have hm_lt : m < n := q12 hlen hm
          rw [q35 (by omega : m ≤ n - 1)]
          exact ih m hm_lt hm_pos
        · rfl
      rw [hsum_match] at hid
      have hfact_rel :
          (Nat.factorial (3 * n - 1) : ℚ) =
            ((3 * n - 1 : ℕ) : ℚ) * (Nat.factorial (3 * n - 2) : ℚ) := by
        have h1 : 3 * n - 1 = (3 * n - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ]
        rw [Nat.cast_mul, ← h1]
      have hfact_ne : (Nat.factorial (3 * n - 1) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero _
      have hsub_eq :
          a n / (Nat.factorial (3 * n - 1) : ℚ) =
            1 / (Nat.factorial n : ℚ) ^ 3 -
              ∑ c : Composition n, if 2 ≤ c.length then
                (c.blocks.map fun m => ((3 * m - 1 : ℕ) : ℚ) * (bs (n - 1)).getD m 0).prod /
                  ((Nat.factorial c.length : ℚ) * (Nat.factorial (3 * n - c.length) : ℚ))
              else 0 := by
        linarith
      have hmul := congrArg (· * (Nat.factorial (3 * n - 1) : ℚ)) hsub_eq
      rw [div_mul_cancel₀ _ hfact_ne, hfact_rel] at hmul
      change a n = _
      linarith
